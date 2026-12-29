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

Module Qaex.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr Qot.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSL Qyg Qo1 Qxp Qds QaB Qfo QnG QvU QaS QQ Qaa QaSM Qav QG6 QG Qo7 Qrd QaSd QaSv QaSr Qad QyM Qan.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaSe QaSk QaSl QaSi QPa Qad Qcb Qav QmB Qa8f Qot Qo7 QJ Qbi QQb QBC Qa8b QaSd Qan.
Import Parameters.
Import QaSw QaT3 QaSr QyM Qck QaT Qo1 Qot QaSv QaSm QaSL QnG QaTP QaSl QaSk QaSi Qjp QJ QG Qao Qel QaTR QaSu Qbi Qaef Qa85 QaeW Qaeg Qaeh Qaei.
Local Example first_checks:YCk gLT gTop/\YCk gTop gR3/\YCk gR3 gR2/\YCk gR2 gR1/\YCk gR1 gR0/\
YCk gR0 gFr/\YCk gFr gMk/\forallb(YqF mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeZ gLT QG.entry_call=[YLs] /\YeZ gTop QG.entry_call=[YdLS] /\
YeZ gR3 QG.entry_call=[rb3] /\YeZ gR2 QG.entry_call=[rb2] /\YeZ gR1 QG.entry_call=[rb1] /\
YeZ gR0 QG.entry_call=[YbGo] /\YeZ gFr QG.entry_call=[fr_dec] /\YeZ gMk QG.entry_call=[FB] /\
YeZ sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YCk mW mS/\YCk mS mF/\YCk mF mCh/\YCk mCh mK/\YCk mK mR/\YCk mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeZ mS QG.entry_call=[YdPZ] /\YeZ mF QG.entry_call=[YdPY] /\
YeZ mCh QG.entry_call=[YdPX] /\YeZ mK QG.entry_call=[k_dec] /\
YeZ mR QG.entry_call=[Ykp] /\YeZ mL QG.entry_call=[Y8C].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP QaTN QaT3 QaSr QaT2 QaSi QaTL Qj9 QmB QPa QyM Qcb Qav Qad QaSO Qo7 QaD Qpi Qa8a Qfw QfR Qa8f Qa8e.
Import Parameters.
Import QaT6 QaTB QaTD QaTG QaT3 QaTM QaTH QaTL QaT2 QaSr QPa QaSi QmB Qfw Qav Qna Qa85 QyM Qcb QaSO QaTJ Qqq Qpi QaN QfR.
Import alignment.
Import QaTH QaTL QaDY QaDX Qa8e QaSk Qp5 QaT9 QaTA QaT5 QaT3 Qav QaT8 Qim QaST QaSP QaS QiY QaTC QaT2 QaSO QfR.
Import QaSy QaSz QaT0 QaSo QBC QaDb QnG Qa3 ProtectedGlobal.
Import QaSx QaDR QaSj QfD QaSf QaKx QCz Q3g Q0X QSB QRm Qzv QVv QjO Qeg Qna QaTK QaTF Qpi QmB Qfw QaTI Qdl Qip Qbo QaTJ QaD QS5 QaTE Qj9 Qa85 QaN Qoc Qws Qo4 QaO Qa8a QjG QaSp QaSr QaSn QaT1 QaSi Qo7 QPa QyM Qad Qcb Qa8b Qcn.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbx QbE QIJ QHs QCz Qae Qa0 QsP Qbf QiQ QJT QDU QJS QKf QFI Qp4 Qqg Qds Qh1 QK6 QaM Qao QHd QqY QGh Qjr QLl QLt QLs Qcb QaO QfE Qex Qws QZ QEQ Qlv Qls QLk QLr Qo4 QLP Qlo Qav QfR QaD QaP QKM QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.

Import Qa8s Qa8o Qoc QaSO QlJ QmB Qa8f QaST QaSS QaDW Qay QaSn QaSo QaDY QaDX QPa QSB QaSx QaSf QfD QaSj QyM QaO Qo7 QaDR Qcb Qa8b Qad.
Import panSem.
Import asm.
Import QaVx QaTE QpJ Qbo QbJ QaSi Qo7 QaDX Qa8c QPa Qad Qav Qcb Qoc Qqz Qa9G QBC QaTO QaTN QaTM QaTH QaTA QaTB QaTC QaTD QaT1 QaSz QaSk QaTL QaTJ QaTI QaTK QaTF QaT2 QaST QaSn QaSS QaSp QaT0 Qaek QaSr Qaes QaWM QaWL QfD QyM QaO Qws QT Qak QgM Qej Qbf QgP Qn8 QaG QaK QgT Qae Qaw QN Qa6 Qec QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb0 QkH QFu Qa7m Qbc QdR Ql8 Qmo Qa2t Qa28 Qo0 QdI QPr Qa86 QaP Qa8B Qa88 Qa89 Qa8A Q6M Qa8E Qa8D Qa8F Qa8G Qa8H Qa7q Qa8I Qa8J Qa8L Qa8K Qa8M QnD Qn3 Qa8C QpX Qp6 Qa8O Qa8P Qa8Q QpY Qp0 Qp2 Qa8R Qa8S Qa8T Qa8U Qa8X Qa8c QfR Qa8a Qjr Qa8d Qa8f Qa85 QmB Qh1 Qfw Qpi Qa8N QpE Qot Qa8V Qqz Qa9G Qa9J Qa9H Qa9E Qa8x Qa95 Qa9D Qoj Qws QaDS QaDV Qa8j Qa8o Qa8p Qa8s QaDW QaDY QaDX QaS Qgh Qdo Qim Qiw QnG Qp5 Qa8e Qna QnF Qj9 QbJ QOm QUh Qoc QjG QaZ Qfo QaB QaSj QaDR QaSf QfD QyM QaO Qo7 QaDc QaSS QaDa Qex Qcb Qa8b Qad QSB.
Import Base.
Import QfD QyM QaO QpJ QcX QaT QaVH QaSj Qad QaDb QaKx QaSx QaSo QaVI Qaet Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import panProps.
Import QbL Qk7 QoE Qnb QaK Qdl.

Import Qa7q Qa84 Qa80 Qaf QaJv QaJu Qa83 QaN QaJw.

Import Qch Qbr Qy5 Qab Qa81.


Import Qcv QaTO QaTN QaT2 QaTM QaTH QaT6 Qh1 QfR Qa8a QcH Qc2 Qaea QlY Qax QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal Qfw Qa3.
Import Qp5 Qpi Qjr.

Import Qyg Qxp Qds QaB Qfo QvU QaS QQ QaSM QG6 Qrd.

Import QaSe QPa Qad Qcb Qav QmB Qa8f Qo7 QQb QBC Qa8b QaSd Qan QaSw QaT3 QaSr QyM Qck QaT Qo1 Qot QaSv QaSm QaSL QnG QaTP QaSl QaSk QaSi Qjp QG Qao Qel QaTR QaSu Qbi Qaef Qa85 QaeW QJ Qaa Qaeg Qaeh Qaei Qaet Qaeu.
Local Opaque evaluate Yi.
Import Qac Qaev QBy Qaew.
 
Definition YdRW {F}(s:state 64 F)live kinds:=mapped s/\Y8 s/\
Yb4 s Yc8 Yc7 YG/\
exists sp frames hp,YmR s sp frames/\YJW s hp live kinds/\Ycev s frames hp live kinds.
Definition YdRX {F}(x:state 64 F)hp live kinds node:=mapped x/\Y8 x/\
Ya x(strlit "node")node/\YJW x hp live kinds/\live node/\memory x node<>panSem.Word(n2w 0) /\
Yb4 x Yc8 Yc7 YG.
Theorem YdRY {F}(w u:state 64 F)live kinds vnd vk:YdRW w live kinds ->
eval(dec_clock w)YdQC=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(YwP,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,YmR u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YPi u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YEi]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YEi]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)YbJ=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbJ)
by exact(YeG YbJ(YwP,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbJ in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(Hp&_&Graph&_);unfold Yo in Hp.
pose proof Pk as(G&Low&Top&Links);cbn[YEi]in Top.
assert(Top0:Ya(dec_clock w)YbJ fr0)by exact Top.
pose proof(YFa _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YnW(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YnW(kinds n)))by(apply(YFa _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YnW(kinds n))))in Scan.
assert(K:Ya en YbJ fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YnW(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbJ,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:YmR en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YdRQ en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(YdRP en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su&Pu' &_).
destruct(Ycf0 en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YEi]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeG(strlit "nd")(YwP,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(YdRO u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)Ykp=true/\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)Ykp=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdRZ {F}(w u:state 64 F)live kinds:YdRW w live kinds ->
child_run Y8C w Y8C u ->YdRW u live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Frames)Edge.
destruct(YdPm w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdPm w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YEi]in Top.
unfold Ykk,Yx8 in Eg;cbn[eval]in Eg;unfold Ya,YbJ in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(YdRV(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)
as(frames' &ptr&next&Pk' &Pool' &Frames').
destruct dwalk_sponge as(Cs&Cp).
split;[exact(YQ _ _ _ _ Run Md)|split;[exact(YbGk(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb4 in*;
rewrite(YbG _ _(Ybx(strlit "keccak_st")8)Ykp Cs(dec_clock w)u _(proj1 Md)Run),
(YbG _ _(Ybx(strlit "keccak_pad")8)Ykp Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem YdRa {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start YLs s ->
exists x,reached QG.entry_call start FB x/\reached FB x Y8C s/\
(YdQM x ->exists h live kinds,loop_inv s h live kinds) /\
(forall hp live kinds node,YdRX x hp live kinds node ->YdRW s live kinds).
Proof.
intros C R.
destruct first_checks as(B1&B2&B3&B4&B5&B6&B7&_);destruct first_sites as(_&S2&S3&S4&S5&S6&S7&S8&_).
pose proof B6 as(Dc0&_);pose proof B7 as(DcF&_).
 
destruct(YdPd _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2&x2&R2&E2&M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
 
destruct(YdPd _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3&x3&R3&E3&M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
 
destruct(YdPd _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4&x4&R4&E4&M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(YdPd _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5&x5&R5&E5&M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(YdPd _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6&x6&R6&E6&M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
 
destruct(YdPd _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7&x7&R7&E7&M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YdQH in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(Yb2W gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qaf.YP _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
 
destruct(YdPd _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8&x8&R8&E8' &M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(Yb2W gFr(fun _=>false)DcF _ _ _ _ _ _(Qaf.YP _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 Y8C(set_var(strlit "top")vt x2)).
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
assert(Floor:w2n YG<=w2n h)by(unfold Ygs in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(YceN _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YnW(kinds node))in Tag;subst tg.
 
pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
 
pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YzF in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y8 za)by(exact(YaBk st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YyT(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp4(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y6F entry node hp).
{ apply(YbKP x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y8 entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(YnW(kinds node)))by(change(memory za node=Word(YnW(kinds node)));rewrite MemA;exact Mem0).
 
assert(Setup:evaluate(YbGf,entry)=(None,x2)).
{ rewrite YdQI;exact(Qjp.normal_sequence _ _ _ _ _ E0(Qjp.normal_sequence _ _ _ _ _ E8
(Qjp.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbGg entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycei entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(YceW entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycdp entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y8 head)by exact(YbGl entry x2 None Me Ae Setup Logic.I).
 
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdQJ.
eapply reached_child;[|apply seq_left_run].
change YLs with YLs.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(YceR x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next
(fun k K=>YceU x8 head _ k Cx At K)
(YbD _ _ _ _ At)(QQb.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Ycev head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YPp in*;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(YQ _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(YcfR x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M&Arena&Node&Pool&In&NonHash&Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(HpP&Blocks&Graph&Floor&_);unfold Yo in HpP.
rewrite HpP in Hp;injection Hp as<-.
assert(Floor':w2n YG<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(YdRL _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YnW(kinds node))in Tag;subst tg;clear NonHash.
 
pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
 
pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YzF in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y8 za)by(exact(YaBk st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YyT(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp4(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y6F entry node hp).
{ apply(YbKP x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y8 entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(YnW(kinds node)))by(change(memory za node=Word(YnW(kinds node)));rewrite MemA;exact Mem0).
 
assert(Setup:evaluate(YbGf,entry)=(None,x2)).
{ rewrite YdQI;exact(Qjp.normal_sequence _ _ _ _ _ E0(Qjp.normal_sequence _ _ _ _ _ E8
(Qjp.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbGg entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycei entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(YceW entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycdp entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y8 head)by exact(YbGl entry x2 None Me Ae Setup Logic.I).
 
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdQJ.
eapply reached_child;[|apply seq_left_run].
change YLs with YLs.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(YdRM x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Ycev head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YPp in*;destruct(kinds node);exact Data]]]]. }
split;[exact(YQ _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(YcfR x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem YdRb {F}(start:state 64 F):code start=Yi ->
forall w,reached QG.entry_call start Y8C w ->
exists x,reached QG.entry_call start FB x/\reached FB x Y8C w/\
(YdQM x ->exists h live kinds,loop_inv w h live kinds) /\
(forall hp live kinds node,YdRX x hp live kinds node ->YdRW w live kinds).
Proof.
intros C w R;remember Y8C as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold Y8C in L;discriminate L|subst q].
destruct(classical_dec(p=Y8C))as[->|Other].
- destruct(IH eq_refl)as(x&Rx&Lx&Ty&Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+intro T;destruct(Ty T)as(h&live&kinds&I);exists h,live,kinds;exact(YdQG s u h live kinds I Edge).
+intros hp live kinds node WR;exact(YdRZ s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(YdQL start s u p C Other Prev Edge)as(-> & ->);exact(YdRa start s C Prev).
Qed.
 
Definition YdRc {F}(x:state 64 F):=exists node hp live kinds,Ya x(strlit "node")node/\
memory x node<>panSem.Word(n2w 0) /\YJW x hp live kinds/\live node.
Theorem YdRd {F}(start:state 64 F):code start=Yi ->YdQP start ->
(forall x,reached QG.entry_call start FB x ->YdQQ x \/YdQN x \/YdRc x) ->
YdQA QG.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(YdQO start u C R)as(w&vnd&vk&Rw&En&Ek&Sc&Path).
destruct(YdRb start C w Rw)as(x&Rx&Lx&Ty&Wi).
destruct(Setup x Rx)as(M&Ar&Lay).
destruct(Cl x Rx)as[(h&node&Nd&T)|[Wt|(node&hp&live&kinds&Nd&Tag&P&In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' &live&kinds&I).
destruct(YdQF w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node&Nd&D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(YdRY w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
Qed.
 


Lemma YdRe {F}(a b:state 64 F)hp live kinds:Yl a=Yl b ->YJW a hp live kinds ->YJW b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold YJW,Yo,YdR3,Ynf in*;rewrite<-Mem,<-Gl;exact P.
Qed.
End Qaex.

Module Qaey.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QJ QQ QT QN Qaj Qde Qcn Qcz Qax Qiq QAQ QfM QbK QjX Qau QcT Qav QaeX Qaee Qaef Qn0 Qli QaF9 QcV QbS Qa6S Qvl Qj9.
Open Scope N_scope.
Theorem YdRf {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YgD start ->YdQ5 start.
Proof.
intros M B P u At.
destruct(YgW _ M B(YgY _(proj1 M)P))as[Prior Saved].
exact(Ymq start u(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
Qed.

Import QnC.
Local Opaque Yb0Q Yi panSem.evaluate YaX.
Local Lemma YdRg:YdPf<=YcA1.
Proof. vm_compute;discriminate. Qed.

Theorem YdRh {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
YdQA QG.entry_call start ->
Yb2 QG.entry_call start(Yh guestFn_mpt_root)Y8A.
Proof.
intros M B P Measured;set(root:=QG.entry_call).
pose proof(YdQ9 start M(YdRf start M B P)
(YdQB root start M Measured))as Walk.
pose proof(YdPh root start Walk)as Fill.
assert(Unit:Yb2 root start(Yh guestFn__node_rlp_fill)YcA1).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _(Fill s r t k At Map Run Fin Work)YdRg). }
pose proof(Y70 root start Yb0Q _ _ _ _ YcA1(Yb0W root start)Yb1a Unit)as Seed.
pose proof(Yoz YOW(fun m=>YiY root start(YaX m))
(YarU root start)Yb0V _ Seed)as Env.
exact(Env _ _ _ _ _ Yb1c YcA3).
Qed.
End Qaey.

Module Q9P.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaei Qaeq Qaer Qaef QG QJ Qao Qa2 QT QN QU Qac QQ Qau Qaj Qde Qcn Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qaem Qaeu Qaev QBy Qaex.
Definition YdRi {F}(start:state 64 F):=forall node h en site caller args,
reached QG.entry_call start(Yh guestFn_compute_state_root)en ->
lreach(Yh guestFn_compute_state_root)en site caller ->YN site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->
memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->
exists hp live kinds,YJW caller hp live kinds/\live node.




Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q2m QT QjC Qau Qaj QqN Qcn QQ QjJ QJ Qis Qof Qod QN QAR QYa QG Qnh Q19 Qn0.

Open Scope N_scope.

Import Qaey Qaeq.
End Q9P.

Module Qaez.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs QbL QaOV QaKt QcE.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qds QaOj QaOi Q5F QRm QaOk QaPB QaP9 Qai.

Import Qgz Qau Qaj Qad QaN QaTU QgJ QaTc QaTV QeU QfD QaSi QaRr QaKo QyM Qdl QaTT QaKn QQ.
Definition YdRj {F}(start:state 64 F):=forall row t h arr n i,
reached QG.entry_call start Yin row ->Ya row(strlit "m")h ->YE9 row h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoA row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(Yin,row)=(None,t) ->YE9 t h/\YoA t arr h n.
Theorem YdRk {F}(start head t:state 64 F)mark arr n:
mapped start ->base_addr start=n2w sourceBase ->YdRj start ->
reached QG.entry_call start YuW head ->Ya head(strlit "m")mark ->
YE9 head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->YoA head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
evaluate(YuW,head)=(None,t) ->YE9 t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached YuW head YuW s ->Ya s(strlit "m")mark ->
YE9 s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoA s arr mark n ->
evaluate(YuW,s)=(None,t) ->YE9 t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yin,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yin,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yin eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcHU start(dec_clock s)Yin M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybk(strlit "m")Yin eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybk(strlit "slice_arr")Yin eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybk(strlit "n")Yin eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End Qaez.

Module QPT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaeo QaRr QaUa QgJ Qgz Qad QaTU QaTT QaOk QRm QcE QaKp QaKo Qdy Qq3 Qfo Qam QG QJ Qel Qaf Qaa Qao Qa2 QU QT QN Qaj Qcn Qau Qai Qan QQ QaP QaKr QDg Qae QMn QaUZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,QJ.entry_call s name xs b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Import Qaez QaTe QdE QeU Qfo.
Definition Y1Y {F}(start:state 64 F)(arr:word 64):=
forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition YdRl {F}(start entry:state 64 F):=exists mark arr n,
Y9C entry mark arr n/\(0<n ->Y1Y start arr) /\w2n mark<=w2n Yz.
Theorem YdRm input ctxt s0 k entry site caller args mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->
YdRj start ->
Y9C entry mark arr n ->(0<n ->Y1Y start arr) ->
w2n mark<=w2n Yz ->
Ya caller(strlit "m")mark/\YE9 caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdQs entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcHY init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Yvb _ _ _ _ Mark)) (Yvb _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(YpX st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFK inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcHa start u M(Yae _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:YE9 head mark).
{ apply(Ycff head mark(YcJg u mark Owned));exact(Ycg5 head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(Ycfy entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=YdRk start head caller mark arr n M(Yae _ _ _ D)Rows
(Yn _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybk(strlit "m")YuW eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QPT.

Module QPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaej Qaem Qck Qaf Qao QG Qa2 QJ Qax QN QT QdZ.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f[] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(YqF builder_shape builder_named)(functions guestAst)=true/\
forallb(YaG(YhU builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qel Qaeq QgJ QeU Qad QcE Qgz Qae QU.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition YdRn:list(list(exp 64)):=
[[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition Y0V:list(list(exp 64)):=
[[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:
YdQS(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\
allcalls(strlit "build_mpt_indexed")(Yh guestFn_payload_header)=YdRn/\
allcalls(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Y0V.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:
FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)) /\
FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:
FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdRo {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
exists body en site caller args ls,
reached QG.entry_call start body en/\lreach body en site caller/\YN site(strlit "build_mpt_indexed")args/\
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One/\entry=set_locals ls(dec_clock caller) /\
((body=Yh guestFn_payload_header/\In args YdRn) \/
(body=Yh guestFn_execute_block/\In args Y0V)).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Yf8 builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)
as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YP _ _ C _ _ Path),builder_decl in L.
destruct(_&&_)%bool in L;[injection L as _<-|discriminate].
destruct(YM2 _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfB _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(YfB _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdQT(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(YdQS(strlit "build_mpt_indexed")))in M;rewrite(proj1 lists_checked)in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B&S);destruct lists_checked as(_&BA&SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite<-BA;exact A].
- rewrite S in Decl;assert(T:pc=Yh guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite<-SA;exact A].
Qed.

Definition YdRp {F}(start caller:state 64 F)args:=exists hdr mark arr n out,
extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\
Yo caller mark/\ n<=2^32/\w2n arr+16*n<=w2n mark/\YoA caller arr mark n/\
(0<n ->YxG start hdr arr) /\w2n hdr<=w2n mark/\w2n mark<=w2n Yz/\Ycz caller hdr.
Theorem YdRq {F}(start caller:state 64 F)args ls:
code caller=Yi ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
YdRp start caller args ->YdQu start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr&mark&arr&n&out&Args&Hp&Bound&Room&Values&Order&Low&Cap&Tab).
destruct(YpX caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_& ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold Y9C;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End QPt.

Module Qaf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 QJ Qao Qaa Qel QdZ QaNk QaNn QaHK QQ QdR QaP QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdRr {F} p tail(s caller:state 64 F)site name args:
lreach(Seq p tail)s site caller ->YN site name args ->allcalls name p=[] ->
exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Inside|Right]];[contradiction| |exact Right].
pose proof(YfB _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition YdRs(p:prog 64):=forall F(s caller:state 64 F)q args hdr,
mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->
exists u,reached p s YcTq u/\lreach YcTq u q caller/\mapped u/\
locals u=locals s/\globals u=globals s/\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).

Local Lemma YdRt:YdRs YcTq.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma YdRu x p:
allcalls(strlit "build_mpt_indexed")x=[] ->YcTr x ->YdRs p ->YdRs(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(YdRr _ _ _ _ _ _ _ Path Call Empty)as(u&Run&Sub).
destruct(Frame F s u hdr(n2w 0)M H Fit Low Run)as(L&G&_).
assert(Hu:Ya u(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F u caller q args hdr(YQ _ _ _ _ Run M)Hu Low Fit Sub Call)
as(v&Re&Lex&Mv&Lv&Gv&Words).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem YdRv:YdRs YcTp.
Proof.
unfold YcTp;cbn[Yf0 Yh guestFn_payload_header body].
repeat first[exact YdRt|apply YdRu;[reflexivity|first[exact YcTs|eapply YcTt;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qaf0.

Module Qaf1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QaP Qao QJ Qa2 Qel Qaa Qae Qad Qaw Qaf0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdRw {F}(s caller:state 64 F)key tail n hp q args:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->
let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in
lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->
exists b,reached p s tail b/\lreach tail b q caller/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w n))) /\
w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(r&b&Step&Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply Yvb,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt|- _=>
destruct(YpX s _ _ pc ls rt _ _ _[ValWord(n2w n)] (proj1 M)Yew E eq_refl)as(-> & ->)end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _=>
destruct(YdT en z(n2w n)val(proj1 M)eq_refl R)as(ptr&Ptr&Room&Limit& -> &Mem&G);
pose proof(YQ _ _ _ _ R M)as Map end.
change(Yo s ptr)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End Qaf1.

Module Qaf2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QaP Qao QJ Qa2 Qel Qaa Qae Qad Qaw Qaf0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaf1 QaNp QaNk QdR Qoo QcX QZ Qak QdZ QQ7 QY.
Theorem YdRx {F}(s caller:state 64 F)si pl hp site args:
mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->
Yo s hp ->8<=w2n hp ->w2n hp<=w2n Yz ->
lreach Yf0 s site caller ->YN site(strlit "build_mpt_indexed")args ->
exists u,reached Yf0 s YcTq u/\lreach YcTq u site caller/\mapped u/\Ya u(strlit "h")hp/\Ya u(strlit "pl")pl/\
globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 248))) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(Yab hp(n2w 248)) /\w2n(Yab hp(n2w 248))<=w2n Yz.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(Ykn(strlit "si")0)YcU2)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Sub)];[contradiction|].
destruct(Yg0 _ _ _ Read)as(w& ->);destruct(YKK _ _ _ _ Read)as(x&X&W).
unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> &_)|(raw&ReadRaw&Tail)];[contradiction|].
destruct(YdRw(set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s))caller(strlit "h")YcTp 248 hp site args M Ptr Cap eq_refl Tail Here)
as(b&First&R&Mb&L&Mem&G&Room&Fit).
assert(H:Ya b(strlit "h")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:Ya b(strlit "pl")pl)by(unfold Ya;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdRv F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(Yab hp(n2w 248)));lia)R Here)
as(u&Stores&Lex&Mu&Lu&Gu&Words).
assert(V:exists w,raw=ValWord w)by(exact(Yg0 _ _ _ ReadRaw)).
destruct V as(w& ->).
exists u;split.
{ eapply Yn;[|exact Stores];eapply Yn;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold Ya in*;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End Qaf2.

Module Qaf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgc Qaf0 Qel QJ Qao Qa2 QT QN Qoo QdR QU QaP QaHK QaHH QaK QaN QaEo Qaa QQ Qbf Qow.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdRy(p:prog 64):=forall F(s caller:state 64 F)h pl q args,
mapped s ->Ya s(strlit "h")h ->Ya s(strlit "pl")pl ->w2n h+248<=dimword 64 ->
lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->
exists u,reached p s YOr u/\lreach YOr u q caller/\mapped u/\Ya u(strlit "h")h/\Ya u(strlit "pl")pl/\
forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma YdRz:YdRy YOr.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:Yyi(strlit "h")addr=Some off ->off<248 ->YdRy tail ->
YdRy(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(YdRr _ _ _ _ _ _ _ R C eq_refl)as(u&S&Rest).
pose proof(proj1(Ybj _ _ _ _ S))as L.
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite L;exact H).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
destruct(Tail F u caller h pl q args(YQ _ _ _ _ S M)Hu Pu Fit Rest C)
as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma YdS0 k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->YdRy tail ->
YdRy(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> &_)|(t&b&Step&Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached(DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply Yvb,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs&A&Look&_);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(Ybn2 _ _ _ _(dec_clock s)_ _ Look(proj1 M)Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in*end.
assert(Hb:Ya b(strlit "h")h)by(apply Yat;assumption).
assert(Pb:Ya b(strlit "pl")pl)by(apply Yat;assumption).
destruct(Tail F b caller h pl q args(YQ _ _ _ _ Call M)Hb Pb Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[exact(Yn _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem YdS1:YdRy YcTn.
Proof.
unfold YcTn,byte_tail,marked_tail;cbn[prefix_target Yb8v Yf0 Yh guestFn_payload_header body].
repeat first[exact YdRz|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply YdS0;[discriminate|discriminate|]].
Qed.
End Qaf3.

Module Qaf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf3 QaNl Qaf0 Qgc QdR Qc5 Q3F Qbc Qa1 Qcb QQ7 QaP QQ QT QN QU QJ Qao Qa2 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdS2 {F}(s caller:state 64 F)q args hdr pl tmp oh st pad frontier:
mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "pl")pl ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->
Yb4 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->
lreach(Seq Yb8w byte_tail)s q caller ->YN q(strlit "build_mpt_indexed")args ->
exists pre,reached(Seq Yb8w byte_tail)s YOr pre/\lreach YOr pre q caller/\mapped pre/\
Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of Path C.
destruct(YdRr _ _ _ _ _ _ _ Path C eq_refl)as(b&Byte&More).
destruct(YEE(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YdRr _ _ _ _ _ _ _ More C eq_refl)as(c&Hash&Rest).
pose proof(YQ _ _ _ _ Byte M)as Mb;pose proof(YQ _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(YhE _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
assert(Pc:Ya c(strlit "pl")pl)by(unfold Ya;rewrite LocC,LocB;exact P).
destruct(YdS1 F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre&At&Lex&Mp&Hp&Pp&Mem).
exists pre;split.
- eapply Yn;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(Ybmn b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)
ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End Qaf4.

Module Qaf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdS3 {F}(s caller:state 64 F)q args hdr si pl st pad:
mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hdr ->8<=w2n hdr ->
w2n hdr<=w2n Yz ->Ycz s hdr ->Yb4 s st pad YG ->
lreach Yf0 s q caller ->YN q(strlit "build_mpt_indexed")args ->
exists pre,reached Yf0 s YOr pre/\lreach YOr pre q caller/\mapped pre/\
Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\YaJ(w2n hdr)(globals pre) /\Ycz pre hdr/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdRx s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)
as(u&ToU&Rest&Mu&H&P&G&Old&Room&Fit).
set(oh:=Yab hdr(n2w 248))in*.
assert(Hu:Yo u oh)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YdRw u caller(strlit "oh")YcU3 32 oh q args Mu Hu Fit eq_refl Rest C)
as(d&ToD&Rd&Md&Ld&Memd&Gd&Second&Cap2).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YdRw d caller(strlit "tmp") (Seq Yb8w byte_tail)8 tmp q args Md Hd Cap2 eq_refl Rd C)
as(e&ToE&Re&Me&Le&Meme&Ge&Third&Cap3).
assert(He:Ya e(strlit "h")hdr)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:Ya e(strlit "pl")pl)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb4 e st pad YG)by(unfold Yb4;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(YdS2 e caller q args hdr pl tmp oh st pad YG Me He Pe Te Oe Ke
ltac:(pose proof(w2n_lt oh);lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Re C)
as(pre&ToPre&Lex&Mp&Hp&Pp&Same).
assert(At:reached Yf0 s YOr pre)
by(eapply Yn;[exact ToU|];eapply Yn;[exact ToD|];eapply Yn;[exact ToE|exact ToPre]).
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)
by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _(conj _ W))))))).
- eapply YcU6;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact At].
- apply(Yp6 s pre hdr hdr Table(N.le_refl _));[| |exact W].
+assert(Key:keeps_key(strlit "bs")Ydj Yf0=true)by(vm_compute;reflexivity).
exact(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
+rewrite(proj2 M),(proj2 Mp);reflexivity.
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
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qm2 QaNq QaN QaK Qow Qc5 Qbf Qaf0 Qel.
Definition YdS4 p:=forall F(s t:state 64 F)site args hdr,
mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaJ(w2n hdr)(globals s) ->
lreach p s site t ->YN site(strlit "build_mpt_indexed")args ->
exists u,reached p s YcUB u/\lreach YcUB u site t/\
Ya u(strlit "h")hdr/\YaJ(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YdS5:YdS4 YcUB.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma YdS6 a v q off:Yyi(strlit "h")a=Some off ->off<248 ->YdS4 q ->YdS4(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(YdRr _ _ _ _ _ _ _ E C eq_refl)as(z&W&Run).
destruct(Ybj _ _ _ _ W)as(L&G).
destruct(More F z t site args hdr(YQ _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run C)as(u&At&End&Hu&Credit&Keep).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcTt a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YdS7 k sh e q:k<>strlit "h" ->YdS4 q ->YdS4(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> &_)|(r&u&Edge&Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply Yvb,Edge]).
inversion Edge;subst.
destruct(More F(set_var k val s)t site args hdr M(Yat s k val _ hdr Ne H)Fit Floor Run C)as(z&Site&End&Hz&Credit&Keep).
exists z;split;[eapply Yn;[exact At|exact Site]|auto 8].
Qed.
Lemma YdS8 k n q:k<>strlit "h" ->n<dimword 64 ->YdS4 q ->
YdS4(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdRw s t k q n hp site args M Hp Hi Small E C)
as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaJ(w2n hdr)(globals b))by(exists(Yab hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z&Site&End&Hz&Cz&Keep).
exists z;split;[eapply Yn;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma YdS9 name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YdS4 q ->
YdS4(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YFg(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdRw s t(strlit name)_ n hp site args M Hp Hi ltac:(lia)E C)
as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YdRr _ _ _ _ _ _ _ Run C eq_refl)as(z&Clear&Tail).
destruct(YPd b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yab hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaJ(w2n hdr)(globals z))by(exists(Yab hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr(YQ _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail C)as(u&Site&End&Hz&Cz&Keep).
exists u;split;[eapply Yn;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YdSA:YdS4 YOr.
Proof.
unfold YOr,QdR.copy_tail;cbn[marked_tail prefix_target Yf0 Yh guestFn_payload_header body].
repeat first[exact YdS5|eapply YdS6;[reflexivity|vm_compute;reflexivity|]|apply YdS7;[discriminate|]|
apply YdS9;[discriminate|vm_compute;reflexivity|]|apply YdS8;[discriminate|vm_compute;reflexivity|]].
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
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab.
Lemma YdSB {F} k sh name xs tail(s caller:state 64 F)site args:
name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->
exists b ls rt val fin,entry_call s name xs b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\
shape_of val=sh/\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u/\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> &_)|(p&u&E&Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply Yvb,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem YdSC {F}(s caller:state 64 F)q args hdr si pl st pad:
mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hdr ->8<=w2n hdr ->
w2n hdr<=w2n Yz ->Ycz s hdr ->Yb4 s st pad YG ->
lreach Yf0 s q caller ->YN q(strlit "build_mpt_indexed")args ->
exists pre,reached Yf0 s indexed_transactions pre/\lreach indexed_transactions pre q caller/\mapped pre/\
Ya pre(strlit "pl")pl/\YaJ(w2n hdr)(globals pre) /\Ycz pre hdr/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdS3 s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)
as(m&ToM&Rest&Mm&H&P&Floor&Tm&Old).
destruct(YdSA F m caller q args hdr Mm H
ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia)Floor Rest C)
as(en&ToEn&Ren&Hen& (base&Hb&Below&Fit) &Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(YdSB _ _(strlit "block_rlp_length")_ _ _ _ _ _ ltac:(discriminate)Ren C)
as(body0&ls&rt&val&fin& (vs&A&Look&_) &Run&Shape&ToGuard&Guard).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(YcUY st0 fin base _ Me Hb Fit Run)as(Hf&Same)end.
destruct(YdRr _ _ _ _ _ _ _ Guard C eq_refl)as(pre&Pass&Sub).
apply YdON in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in*end.
assert(Step:reached(Seq reject_size indexed_transactions)pre indexed_transactions pre).
{ destruct(YdRr _ _ _ _ _ _ _ Guard C eq_refl)as(z&Passed&_).
pose proof(YdON _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached Yf0 s indexed_transactions pre).
{ eapply Yn;[exact ToM|];eapply Yn;[exact ToEn|];rewrite header_size_call.
eapply Yn;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj(YceG s pre si pl M Si Obj At)(conj _(conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(Yp6 s pre hdr hdr Table(N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")Ydj Yf0=true)by(vm_compute;reflexivity).
exact(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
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
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qaf7 Qgo QdZ QPt QeU Qgz QgJ QZ QfS QY.
Import extra.
Local Example transaction_args_unique:
allcalls(strlit "build_mpt_indexed")YwE=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma YdSD {F}(pre caller:state 64 F)site:
lreach indexed_transactions pre site caller ->YN site(strlit "build_mpt_indexed")YcUc ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcUc)YwE)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Left|(u&_&Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_&E)|(p&s&Edge&_)];[exact E|inversion Edge].
- pose proof(YfB _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem YdSE {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:
mapped en ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->Yo en hdr ->
w2n hdr<=w2n Yz ->Ycz en hdr ->Yb4 en st pad YG ->
w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoA en arr hdr n ->
lreach Yf0 en site caller ->YN site(strlit "build_mpt_indexed")YcUc ->
entry_call caller(strlit "build_mpt_indexed")YcUc(Yh guestFn_build_mpt_indexed)ls One ->
YdRp start caller YcUc.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site(vs&Args&Look&Tick).
destruct(YdSC en caller site YcUc hdr si pl st pad M Si Obj Ptr ltac:(lia)Cap Table Layout Lex Site)
as(pre&To&Sub&Mp&Pl& (mark&Hp&Grow&Limit) &T&Keep).
pose proof(YdSD pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:YoA pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Yqj in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycfv hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[Ykn(strlit "pl")32;Ykn(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Ykn(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Ykn(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yg0 _ _ _ X)as(wx& ->);destruct(Yg0 _ _ _ Y)as(wy& ->).
destruct(YKK _ _ _ _ X)as(px&Px&Ax);destruct(YKK _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold YcUc;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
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
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:
follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->
exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:
follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->
exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:
code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->follows_route YcyJ Yem s YxJ h ->
Ycpw h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycq1,YcyJ in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg0 _ _ _ ReadN)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycpz entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(Yf5 _(@Yg5 F)Y3h eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybk(strlit "si")Y3h eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import SourceSemantics.
Import QaX2 Qdm QcE Qan Qad Qae QeU Qgz QgJ QaX4 Qaj Qha.
Theorem YdSF input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->
exists hdr si pl arr n,
Yo h hdr/\w2n hdr<=w2n Yz/\Ycz h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoA h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcTC input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycps input ctxt s0 k st D Reach)
as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) &Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
unfold Yo in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yp6 st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|apply(Ycq0 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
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
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qaf7 Qgo QdZ QPt QeU Qgz QgJ QZ QfS QY.
Import extra.
Import SourceSemantics.
Import Qaf8 Qaf9 Qg2 Qck Qax Qfz QaT Qaf QG Qaj Qau Qac.
Local Definition YdSG(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition YdSH(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YdSG f|_=>false end.
Local Example header_origins:
forallb(YqF YcU7 YdSG)(functions guestAst)=true/\
forallb(YaG(YhU YcU7(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU YcU7(fun _=>false))(fun _=>true)QG.entry_call=true/\
YeZ YdSH QG.entry_call=[YxJ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdSI {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start Yf0 en ->
exists h ls rt,reached QG.entry_call start YxJ h/\
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Yf0 ls rt/\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D&Ps&X&Sites).
destruct(Yf8 YcU7(fun _=>false)YdSG D Ps _ start en _ C X eq_refl At eq_refl)
as(p&h&R&Edge& [Bad|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate|].
unfold YdSG in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YdSH p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc5 YdSH _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_<-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem YdSJ input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf0 en ->
lreach Yf0 en site caller ->YN site(strlit "build_mpt_indexed")YcUc ->
QJ.entry_call caller(strlit "build_mpt_indexed")YcUc(Yh guestFn_build_mpt_indexed)ls One ->
YdRp start caller YcUc.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YcU9 start en M(Yae _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSI start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSF input ctxt s0 k h D To)
as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpX h _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
eapply(YdSE start _ caller site hdr si pl Yc8 Yc7 arr n ls);
first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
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
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qaf7 Qgo QdZ QPt QeU Qgz QgJ QZ QfS QY.
Import extra.
Import SourceSemantics.
Import Qaf8 Qaf9 Qg2 Qck Qax Qfz QaT Qaf QG Qaj Qau Qac.
Import lemmas.
Import QaRv QaTb QaS6 QaSW QaTc QgX QaP Qds Qaf Qay QaTW QaRu Qoo.
Local Opaque evaluate Yi guestAst.
Definition Y8H:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem YdSK {F}(start s caller:state 64 F)site hdr n ls:
mapped s ->YaJ(w2n hdr)(globals s) ->Ycz s hdr ->
eval s(Ykn(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
lreach YwE s site caller ->YN site(strlit "build_mpt_indexed")Y8H ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y8H(Yh guestFn_build_mpt_indexed)ls One ->
YdRp start caller Y8H.
Proof.
intros M(base&Hb&Before&Cap)Table Count Bound Path Here(vs&Args&Look&Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval s(Ykn(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as<-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in*.
destruct(YdRr _ _ _ _ _ _ _ Rest Here eq_refl)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")(n2w n))by reflexivity.
destruct(YccK en u base(n2w n) (proj1 M)Hb N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(hp:=Yab base((n2w n*n2w 16)+n2w 16)%w)in*.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by
(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(i& [= <-] &Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
change(lreach(Seq YccM YLd)head site caller)in Phase.
destruct(YdRr _ _ _ _ _ _ _ Phase Here eq_refl)as(b&Loop&B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:Yo head hp)by(unfold head,Yo;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya head(strlit "nwd")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(YQ _ _ _ _ Alloc M).
assert(Prefix:Yccf head base n 0(w2n hp))by(intros j J;lia).
destruct(Yce9 head b base hp 0 n Mh Hp Limit ltac:(lia)Array eq_refl Nn ltac:(lia)Bound Prefix Loop)
as(top&Ht&TRange&Filled&Keys&Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")Y8H)YJP)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> &_)|[At|(z&_&Suffix)]];[contradiction| |exact(False_rect _(YfB _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&st&Edge&_)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:Ya b(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybk(strlit "nwd")YccM eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:Ycz b hdr).
{ apply(Yp6 s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(YQ _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold Y8H in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold Y8H;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(Ycfx b base top n Filled);[destruct Table as(bs&tab&_&_&Bot&Gap&Fit&_);lia|lia].
Qed.
End QafB.

Module QafC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Import SourceSemantics.
Import QaX2 Qdm QcE Qan Qad Qae QeU Qgz QgJ QaX4 Qaj Qha Qaf9 QaYk QaYi QZ QaYm QhQ.
Theorem YdSL input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->Yo h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->
YhA start si/\ w2n si+96<=w2n pl/\ exists rows count,YJx h(pl+n2w 48)%w rows count/\w2n count<=2^32/\
w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\YxG start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycps input ctxt s0 k st D Reach)
as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycxq input ctxt s0 k st D Reach)
as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
unfold Yo in Ptr;rewrite G,Hp in Ptr;injection Ptr as<-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold YJx;rewrite Mem;split;[exact R|rewrite<-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as<-;rewrite F;lia]].
Qed.

Theorem YdSM input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->Yo h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->
exists rows count,YJx h(pl+n2w 48)%w rows count/\w2n count<=2^32/\
w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\YxG start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(YdSL input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End QafC.

Module QTx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qhe Qhg QgW QfX QaN QaSF Qaw Qoo QfO QcY QbN Ql3 Qax Qgi.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma YdSN sh args:literal32 sh args=true ->sh=One/\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32(mark:prog 64->bool)key(p:prog 64):bool:=
if mark p then false else match p with
|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q
|DecCall k sh f args q=>if(bool_decide(k=key/\f=strlit "alloc") &&literal32 sh args)%bool
then byte_spine_slot mark key q else reaches_alloc32 mark key q
|_=>false end.
Lemma YdSO {F} mark target(pre:state 64 F)p s root(start:state 64 F)key low:
caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->
reached root start p s ->mapped start ->
(forall q t,reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->YaJ low(globals t)) ->
exists dst,Ya pre key dst/\low<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_&&_)%bool eqn:B in Test.
+apply andb_true_iff in B as(Name&Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply YdSN in Lit as(-> & ->).
destruct(Floor q s At)as(dst&Hp&Low&Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YpX s _ _ pc ls rt _ _ _[ValWord(n2w 32)] (proj1 Ms)Yew H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(YdT en mid(n2w 32)v(proj1 Ms)eq_refl H1)
as(ptr&Ptr&Room&Limit& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists dst;split;[unfold Ya;rewrite(Ycdd _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(Yab dst(n2w 32)))in Room;lia.
+eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma YdSP {F}(en pre:state 64 F)hdr:
mapped en ->Yo en hdr ->w2n hdr<=w2n Yz ->reached Yf0 en Qhb.indexed_transactions pre ->
exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YTQ YccD YccG Closed Yf0 Spine en pre _(proj1 M)Site eq_refl)as Path.
assert(Test:reaches_alloc32 YccD(strlit "txr")Yf0=true)by(vm_compute;reflexivity).
apply(YdSO _ _ _ _ _ _ en _ _ Path Test(reached_root _ _)M).
intros q t At;destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ym9 Yf0 en(w2n hdr) (proj1 M)_ YccB(proj2(proj2 tx_root_steps))Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End QTx.

Module QafD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qaf7 Qgo QdZ QPt QeU Qgz QgJ QZ QfS QY.
Import extra.
Import SourceSemantics.
Import Qaf8 Qaf9 Qg2 Qck Qax Qfz QaT Qaf QG Qaj Qau Qac QaYu QaYt QaYm QaUa QaTV QaRt Qgo Qdy QfW Qa1 QaOQ QaRs Qaeq QaTc QTx Qai Qag Qdb Qay.
Local Opaque evaluate Yi guestAst.
Theorem YdSQ input ctxt s0 k pre b hdr dst arr(n:N)mark lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")YcUc,pre)=(None,b) ->
YaJ(w2n hdr)(globals pre) ->Ycz pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yz ->
Yo pre mark ->eval pre(Ykn(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykn(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->YxG start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoA pre arr mark n ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YxG start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJx pre slot first second ->lower<=clock b ->
YaJ(w2n hdr)(globals b) /\locals b=locals pre/\Ycz b hdr/\YJx b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
split;[exact(Ycc9 pre b YcUc(w2n hdr)C Floor Call)|].
split;[exact(YhE _ _ _ _ Call)|].
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcUc)YwE pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykn(strlit "pl")32;Ykn(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y9C entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Ycfi input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(Yci4 input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YcyD input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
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
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qaf7 Qgo QdZ QPt QeU Qgz QgJ QZ QfS QY.
Import extra.
Import SourceSemantics.
Import Qaf8 Qaf9 Qg2 Qck Qax Qfz QaT Qaf QG Qaj Qau Qac.
Import lemmas.
Import QafB QafC QafD QTx QafA QaYm Qde Qcn Qai Qay Qdb Qoo.
Local Opaque evaluate Yi guestAst.
Import QdZ.
Theorem YdSR input ctxt s0 k en caller site hdr si pl arr n rows count ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
Yo en hdr ->w2n hdr<=w2n Yz ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->
w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoA en arr hdr n ->
YJx en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n YG<=w2n(pl+n2w 48)%w ->
w2n(pl+n2w 48)%w+16<=w2n hdr ->YxG start hdr(pl+n2w 48)%w ->
lreach Yf0 en site caller ->YN site(strlit "build_mpt_indexed")Y8H ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y8H(Yh guestFn_build_mpt_indexed)ls One ->
Ya caller(strlit "nwd")count/\ YdRp start caller Y8H.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(Yae _ _ _ D)as Base.
destruct(YgW start M Base(YgY _(proj1 M)Sites))as[Prior Saved].
destruct(YdSC en caller site Y8H hdr si pl _ _ Me Si Obj Hp ltac:(lia)Cap Tbl
(YcU9 start en M Base ToEn)R Here)
as(pre&To&Sub&Mp&Pl& (mark&Hm&Grow&Limit) &T&Keep).
destruct(YdSP en pre hdr Me Hp Cap To)as(dst&Dest&Low&End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcUc)YwE)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> &_)|[Left|(post&Call&Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> &_)|(p&st&Edge&_)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:YoA pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Yqj in*.
destruct(Ord ltac:(lia))as(L&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycfv hdr mark ptr len Grow Range)Nz))). }
assert(P:YJx pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]]. }
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&bindings&rt&val&mid&Args&_).
change(extra.OPT_MMAP(eval pre)[Ykn(strlit "pl")32;Ykn(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Ykn(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Ykn(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yg0 _ _ _ X)as(wx& ->);destruct(Yg0 _ _ _ Y)as(wy& ->).
destruct(YKK _ _ _ _ X)as(px&Px&Ax);destruct(YKK _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(YdSQ input ctxt s0 k pre post hdr dst arr n mark 0(pl+n2w 48)%w rows count D
(Yn _ _ _ _ _ _ ToEn To)Call ltac:(exists mark;auto)T Dest Low End Hm X Y(fun J=>proj2(Ord J))Bound ltac:(lia)Vpre Prior Saved Order Front Fit P(N.le_0_l _))
as(Floor&Loc&Tp& [_ Cnt]).
assert(Seen:eval post(Ykn(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(w&Read&_)];[contradiction|].
change(eval post(Ykn(strlit "pl")56)=Some w)in Read.
destruct(Yg0 _ _ _ Read)as(sw& ->);destruct(YKK _ _ _ _ Read)as(p&Pp&Cell).
unfold Ya in Pp;rewrite Loc,Pl in Pp;injection Pp as<-.
unfold Yj in Cell;rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as<-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval post(Ykn(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YiH(strlit "nwd")body st site caller eq_refl Rest)end;reflexivity. }
apply(YdSK start post caller site hdr(w2n count)ls(YQ _ _ _ _ Call Mp)Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End QafE.

Module QafF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf2 Qaf4 Qaf1 Qgc QaNk QaNp QdR Qcb QQ7 Qan QaP QQ QT QN QU QJ Qao Qa2 Qaa Qad Qae Qgi QcE QaS Qah Qc8 Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qaf5 Qhb Qaf6 QaNq QaNv Qam Qaf0 Qel QcX QgY Qab Qaf7 Qgo QdZ QPt QeU Qgz QgJ QZ QfS QY.
Import extra.
Import SourceSemantics.
Import Qaf8 Qaf9 Qg2 Qck Qax Qfz QaT Qaf QG Qaj Qau Qac QafA QafB QafE QafC Qcn Qaeq.
Local Opaque guestAst.
Import QaYm Qcq QhQ QaYy Qde Qai Qay.
Import lemmas.
Theorem YdSS input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
lreach Yf0 en site caller ->YN site(strlit "build_mpt_indexed")Y8H ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y8H(Yh guestFn_build_mpt_indexed)ls One ->
(exists si pl count(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word count/\
Ya caller(strlit "nwd")count/\w2n count<=2^32/\w2n YG<=w2n(pl+n2w 56)%w/\
w2n(pl+n2w 56)%w+8<=w2n hdr/\YhA start(pl+n2w 56)%w/\
(forall rv fin,evaluate(Yf0,en)=(Some(panSem.Return rv),fin) ->YaJ(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\YdRp start caller Y8H.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YcU9 start en M(Yae _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSI start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSF input ctxt s0 k h D To)
as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdSL input ctxt s0 k h hdr si pl D To Ptr Si Obj)
as(Digit&Gap&rows&count&Pair&CountBound&Front&Fit&Order).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpX h _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
destruct(YdSR input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At
Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num&Bounds).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[Prior Saved].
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
*eapply YcqO;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
*rewrite<-Eq56.
exact(proj2(YcyI input ctxt s0 k _ fin hdr si pl arr n rv 0(pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole(N.le_0_l _))).
Qed.
Theorem YdST input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
lreach Yf0 en site caller ->YN site(strlit "build_mpt_indexed")Y8H ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y8H(Yh guestFn_build_mpt_indexed)ls One ->
YdRp start caller Y8H.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(YdSS input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End QafF.

Module QafG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaem Qaen Qaep QaTT QaTR QgJ Qgz Qad Qae QcE QG Qa2 QJ Qao Qaf QT QN QU Qau Qaj Qai Qac Qaej Qel.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:
code s=Yi ->
QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->
Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(YpX s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import QPT Qaez QPt QafF QafA QafB Qaeq QdR Qde Qcn QQ.
Definition YdSU {F}(start:state 64 F):=forall en site caller args ls,
reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->
YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
In args Y0V ->YdRl start(set_locals ls(dec_clock caller)).
Theorem YdSV input ctxt s0 k entry site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->YdRj start ->YdSU start ->
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->
exists mark,Ya caller(strlit "m")mark/\YE9 caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdRo start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdRp start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdSJ input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdST input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdRq start c xs ls(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(YdQt input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(YdRm input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem YdSW input ctxt s0 k fill:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->YdRj start ->YdSU start ->
reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->
exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\
(YcfV fill h node \/exists en site caller args,
reached QG.entry_call start(Yh guestFn_compute_state_root)en/\
lreach(Yh guestFn_compute_state_root)en site caller/\YN site(strlit "mpt_root")args/\
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\
Yl caller=Yl fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdQo start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdQq start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(YdSV input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Yc2 _ _ _ _(YP _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Yc2 _ _ _ _(YP _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QafG.

Module QafH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaei Qaeq Qaer Qaef QG QJ Qao Qa2 QT QN QU Qac QQ Qau Qaj Qde Qcn Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qaem Qaeu Qaev QBy Qaex Q9P QafG Qaez.
Theorem YdSX input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->
YdRj start ->YdSU start ->
YdRi start ->YdQA QG.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgW start M Base(YgY _(proj1 M)Pairs))as[Prior Saved].
apply(YdRd start(proj1 M)).
{ intros fill At;destruct(YdQv start fill M Base Prior Saved At)as(Map&Arenas&_&Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(YdSW input ctxt s0 k fill D Pairs Row Entries At)
as(h&node&Node&Non& [Typed|(en&site&caller&args&En&Path&Call&Args&Eq&Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(YdQl start fill(proj1 M)At)as(root&handle&n&_&_&_&_&_&N&_&_&Tag&_&Miss&_&Digest).
unfold Ya in N;rewrite Node in N;injection N as<-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)
ltac:(now rewrite Same)ltac:(now rewrite Same))as(hp&live&kinds&Pool&In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(YdRe caller fill hp live kinds Eq Pool)In))).
Qed.

Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q2m QT QjC Qau Qaj QqN Qcn QQ QjJ QJ Qis Qof Qod QN QAR QYa QG Qnh Q19 Qn0.

Open Scope N_scope.

Import Qaey Qaeq.
End QafH.

Module QafI.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTf QaTk QaTU QaTT Q5F QPa QUh QU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdSY `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:
Ya s(strlit "m")h ->Ya s(strlit "root")root ->YcgG s h root ->
YmU s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->
YE9 t h/\YmU t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(YcgH s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply Ycff;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y5M s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End QafI.

Module QafJ.
Import QaTf Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QdE QMn QaKp QaKo QDg QFu QaKr QaOW Qgo QaOV QcE Qab Qaj QG QaS Qau QGh QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOd Qdb Qay Qa6S Qam QaOi QaOg QaOU QRm Q5F QaKt Qa0 QbL.
Local Opaque guestAst Yi evaluate.
Import QaPA QaP9 Qai QaOj.

Import QaTe QaTg QaTi QaTU QfD QaTT QeU QaOf QaKn QaTV QaOV Qaez QaUZ.
Local Opaque guestAst.
Definition YdSZ `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YE9 s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YtK h ptr len/\len<>n2w 0) ->
YmU s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
YE9 t h/\YmU t arr h n.
Theorem YdSa input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@YdSZ Ycg7 _ start ->YdRj start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHi _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya4 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yin row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHG _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVn start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbC _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHc setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkC;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgC row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst&Vst&Gl).
destruct(YcW4 start row Yin M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgA st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVp st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcX _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(Ycff st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End QafJ.

Module QafK.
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
Import QN QaB QU QqC QaTf Qan QaKw QaLo Q0c QfD QaTU Qbx QaN QQ QaUZ QafI QaTk Qaf Qrh QJ QaZ QafJ QyM QaTm QaTn QEQ QBC QG QaTz QaTT QaUV QfR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YdSb `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxX s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXf s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
YE9 s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YtK h vp vl ->YmU s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YxX,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\YcgG t h r/\YmU t arr h count.
Theorem YdSc `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YHo s ->
Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YXf s h ->YE9 s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YtK h ptr len ->len<>n2w 0 ->
YmU s arr h n ->w2n arr+16*n<=w2n h ->YdSb start ->
evaluate(YHo,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\YcgG t h r/\YmU t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(Ycgu start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBn YxX,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(YnV _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(Ychu start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YnW]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem YdSd `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YdSb start ->YdSZ start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcHt _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJm start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgM start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Ygs out<=w2n arr)by(unfold Ygs;apply N.max_lub;lia).
destruct(YcgK start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDe _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFO en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaD p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YXf(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(YdSc start row before h arr n old ptr len M B Site HH RR Cell Data' (Ycff row h(YcJl row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(YdSY before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End QafK.

Module QafL.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafK QafJ Qaez QaUX QaUU QaTf QQ QG QN QU Qaj Qau Qao QaO7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YdSe `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):
YdSb start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(Ychz false start s t h node vp vl arr count(n2w 0)
M B At H Old Own Cell Nz Tags Typed P L Range Values Room(N.le_0_l _)I
(Ychs false start h(n2w 0)arr count M B)Run).
Qed.

Theorem YdSf input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YdRj(set_clock k s0).
Proof.
intros D;apply(YdSa input ctxt s0 k D).
apply YdSd.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
- exact(Yae _ _ _ D).
- apply YdSe.
Qed.
End QafL.

Module QafM.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qah QJ QN Qa9 Qfz QmP QaRv.
Definition YWu:=strlit "wd_rlp_slices".
Local Definition YdSg f:=Ydj f&&negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:
forallb(entry_ok YWu YdSg)(functions guestAst)=true/\
keeps_key YWu YdSg YLd=true/\
keeps_key YWu YdSg(YbCy YxJ)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YdSh {F}(header last resumed caller:state 64 F)r site:
code header=Yi ->code resumed=Yi ->
evaluate(YLd,header)=(r,last) ->
FLOOKUP(globals resumed)YWu=FLOOKUP(globals last)YWu ->
reached(YbCy YxJ)resumed site caller ->
FLOOKUP(globals caller)YWu=FLOOKUP(globals header)YWu.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed&Tail&Cont).
rewrite(proj2(Yak _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(Yap _ _ Closed(_,header)C Tail _ _ Run).
Qed.
End QafM.

Module QafN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbk QaYz QaT Qfz QN QG QaB Qax QafM QaXG Qab Qam QeD QdR Qaf Qf6 Qbl.
Local Definition YdSi(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:
YeZ YcyK QG.entry_call=[YxJ] /\
forallb(cut_entry YcyK YdSi(fun _=>true))(functions guestAst)=true/\
Ye7 YcyK YdSi(fun _=>true)QG.entry_call=true/\
Ye7 YcyK YdSi(fun _=>true)Yn5=false/\
forallb(YaG YdSi YUQ)(functions guestAst)=true/\
excludes_site YdSi YUQ Yf0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.





Import Qe6 QfX QaRv QgW Qag.
Local Definition YdSj(p:prog 64):=match p with
|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition YdSk f:=YccG f&&negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:
forallb(YaG YdSj YdSk)(functions guestAst)=true/\
checked_spine YdSj YdSk Yf0=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YdSl {F}(en rows caller h fin:state 64 F)ret site:
code en=Yi ->reached Yf0 en YLd rows ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->
FLOOKUP(globals caller)YWu=FLOOKUP(globals rows)YWu.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed&Spine).
pose proof(YTQ YdSj YdSk Closed Yf0 Spine en rows YLd C At eq_refl)as P.
destruct(evaluate(YLd,rows))as[result last]eqn:E.
destruct(Yrs _ _ _ _ _ P _ _ E)as(t&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
unfold Yy in Same;injection Same as Mem G.
eapply(YdSh rows last(set_var(strlit "hdr")ret(set_locals(locals h)fin))caller _ site);[exact(YP _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact E| |exact Path].
change(FLOOKUP(globals fin)YWu=FLOOKUP(globals last)YWu);rewrite G;reflexivity.
Qed.
Import Qyg Qds Qay.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q
|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None
|_=>None end.
Lemma YdSm {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as<-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E&_).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qay.Ydq p1 p2 st fin ret(fun x y v E=>YfQ p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E&_).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:
returned_tail YdSj Yf0=Some YLd.
Proof. vm_compute;reflexivity. Qed.



Import Qb0 Qah QQ.
End QafN.

Module QafO.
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
Import QafM QafN QaRv QafB QafF QPt Qb0 QQ Qaj Qau Qaf QJ QG Qa2 QaN QfX Qcn Qay QaB Qdb QgX Qam QdR Qaa QT QN Qan Qad Qae QeU Qgz QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YdSn {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End QafO.

Module QafP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey.

Import Qgc Qow QgQ QaNm QaN Qgo Qgi QdR Qab QfX Qhe QgW Qhg QaSY QafN QcU Qeq QcG QeS QaRv QafB Qaj QU.
Local Definition YdSo(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:
prefix_target YdSo[strlit "wr"]YcdU=Some YwE/\
YCI YcdU=true/\
forallb(YaG YdSo QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YdSp {F}(s t rows:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->
evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->
reached Yf0 s YLd rows ->
exists dst arr,Ya rows(strlit "wr")dst/\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yz.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf0 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ym9 Yf0 s(w2n hdr) (proj1 M)_ YcdT Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcTv s entry z Yf0(strlit "wr")YcdU 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).

destruct withdrawal_count_path as(WP&Flow&Obs).
destruct(checked_prefix _ _ _ _ WP YcdU bound bound fin ret(reached_root _ _)Tail)
as(post&last&Path&Slots&E).
assert(W:Ya post(strlit "wr")dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=Yab dst(n2w 32)).
assert(Hp:Yo bound next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yo9 YdSo YcdU bound post YwE(w2n next)Obs(proj1 Mb)Flow
(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct(YceB post last next dst ret(path_mapped _ _ _ _ Mb Path)HpPost W E)
as(arr&top&count&u&end_&Pub&Phase&Count&Arr&Nwd&Wr&_&Fits&CapTop&_).
assert(U:u=rows).
{ destruct QafN.withdrawals_spine as(Cl&Sp).
apply(YccF _ _ Cl Yf0 s u rows YLd Sp(proj1 M)eq_refl);
[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in*;lia]].
Qed.
End QafP.

Module QafQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QU Qcn QY.
Import Ast.
Import SourceSemantics.
Import QaYt QgJ QT QJ QG Qai Qgz Qad QcE QaS Qan QeU QfS QaYm QZ QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdSq input ctxt s0 k s t hdr dst lower ret mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9C s mark arr n ->(0<n ->YxG start hdr arr) ->
(0<n ->w2n YG<=w2n arr) ->YaJ(w2n hdr)(globals s) ->
Ycz s hdr ->Ya s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->YoA t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_&_&_&_&Room&Values).
destruct(Values j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=Yqj arr j).
{ unfold Yqj,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:YxG start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(YcyC input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia)ltac:(lia)
(conj P(eq_ind_r(fun a=>memory s a=Word len)L Len))Alloc Tab Out ltac:(lia)Fit Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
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
Import QafM QafN QaRv QafB QafF QPt Qb0 QQ Qaj Qau Qaf QJ QG Qa2 QaN QfX Qcn Qay QaB Qdb QgX Qam QdR Qaa QT QN Qan Qad Qae QeU Qgz QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QafO QafP QafQ Qaf9 QafA Qde Qe6 QgJ Qel Qab QdZ QY Qaj Qau QU.
Theorem YdSr input ctxt s0 k en rows ret last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
reached Yf0 en YLd rows ->evaluate(YLd,rows)=(Some(panSem.Return ret),last) ->
exists after hdr mark arr n,reached QG.entry_call start YLd rows/\
FLOOKUP(globals rows)YWu=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y8H,rows)=(None,after) /\
reached QG.entry_call start YJP after/\Yo rows mark/\ Ya rows(strlit "nwd")(n2w n) /\ w2n YG<=w2n arr/\ n<=2^32/\w2n arr+16*n<=w2n mark/\YoA after arr mark n/\
(0<n ->YxG start hdr arr) /\Ycz rows hdr/\w2n mark<=w2n Yz.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ En)as Ce.
destruct QafN.withdrawals_spine as(Closed&Spine).
pose proof(YTQ _ _ Closed _ Spine en rows YLd Ce Hit eq_refl)as P.

destruct(Yrs _ _ _ _ _ P _ _ Run)as(fin&Whole&Same).
destruct(YdSI start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdSF input ctxt s0 k h D To)
as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yo en base)by(rewrite Eq;exact Base).
destruct(YdSp en fin rows base ret(path_mapped _ _ _ _ M En)BaseEn Cap0 Whole Hit)
as(dst&array&Dest&Array&Dlow&Apart&End).
pose proof(YdSn _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y8H).
change(evaluate(Seq call YJP,rows)=(Some(panSem.Return ret),last))in Run.
destruct(YaD call _ rows last ret eq_refl Run)as(mid&Called&_).
destruct(YbC _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yi)by exact(YP _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")Y8H(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkC _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YJP rows))as CallSite.
destruct(YdST input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)
as(hdr&mark&arr&n&out&A&Hp&Bound&Room&Values&Order&Low&Cap&Table).

assert(ArgVals:arr=array/\out=ValWord dst/\ Ya rows(strlit "nwd")(n2w n)).
{ unfold Y8H in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold Ya;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [->Nwd]].
pose proof(Yn _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached QG.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=Yh guestFn_build_mpt_indexed/\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_&&_)%bool;split;congruence. }
destruct B as[-> ->].
destruct(YpX rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_&EqLs);subst ls.
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[Pr Sv].
assert(Front:w2n YG<=w2n array)by(destruct Tab0 as(bs&tab&_&_&Bot&Gap&Fit&_);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold YoA;cbn[set_locals memory].
eapply(YdSq input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold Y9C;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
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
End QafR.

Module QafS.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import list.
Import QaSJ Qad QaZ QaS7 QaS6 QaSD QzL QzV Qan QY QcX Qhm Qa1 Qa0 Qae QaSE QaIk Qds QaP.
Import QcE Qcb QaN ProtectedGlobal Qa3 QQ7 Qay.
Import QaX9 QaSK Q3F QaO Qex QfE.
Theorem YdSs {F}(s t:state 64 F)base hp n dst hdr:
mapped s ->YJC s YOO YQ6 ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->
Ycci s base n(w2n hp) ->w2n YG<=w2n base ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\forall a,YcdK hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycdl entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)
Small Before Room ltac:(lia)Fit Prefix Run)as(G&W).
exact(conj G W).
Qed.
Theorem YdSt {F}(s t:state 64 F)dst ret:
mapped s ->Yb4 s Yc8 Yc7 YG ->
Ya s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret/\forall a,w2n YG<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Fit E.
destruct(YaD(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(YhE _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Ykn(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbC _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Ykn(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Ykn(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yg0 s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(Ybmm s u(Ykn(strlit "pl")64)(Ykn(strlit "pl")72)(loc "bh")_ _ dst n(proj1 M)St Pad Dst Len As Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)Fit Hash(YiB a(memory s a))).
- unfold YxW,Yij,Yny;cbn[YiB cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QafS.

Module QafT.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR Qai QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy QaRs QgQ QaRt QgW Qgo QfW Qgc Qfz QdR QeD QaSV QgX QaSZ QaV QaSb QaS7.
Definition after_request_encoding:=match YJP with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QafS QaSK QaX9 QaX6 QaX7 QaSD QzL QzV Qcb QeU QfS QgJ QZ Qay QaP.
Theorem YdSu {F}(start s t:state 64 F)mark arr nwd rh bh ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YJP s ->
YaJ(w2n mark)(globals s) ->w2n YG<=w2n arr ->w2n arr+16*nwd<=w2n mark ->
Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->
YoA s arr mark nwd ->evaluate(YJP,s)=(Some(panSem.Return ret),t) ->
YoA t arr mark nwd.
Proof.
intros M0 Base At(base&Hp&Low&Limit)Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YrX _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceE en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.

pose proof(Yn _ _ _ _ _ _ At Site)as Pub.
pose proof(Ycq9 start u M0 Base Pub)as SG.
pose proof(YcqA start u M0 Base Pub)as Layout.
assert(R:Ya u(strlit "rh")rh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:Ya u(strlit "bh")bh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(YaD(discard "compute_requests_hash" header_request_args)header_final_keccak u fin ret eq_refl Tail)as(y&SHA&Kec).
destruct(YdSs u y base top n rh mark(path_mapped _ _ _ _ M0 Pub)SG Hz(proj2 Range)
eq_refl R Bound Low(proj1 Range)ltac:(pose proof(w2n_lt arr);lia)Pref ltac:(lia)SHA)as(G&Wsha).
assert(By:Ya y(strlit "bh")bh)by(unfold Ya;rewrite(YhE _ _ _ _ SHA);exact B).
assert(Ly:Yb4 y Yc8 Yc7 YG)by(unfold Yb4;rewrite G;exact Layout).
destruct(YdSt y fin bh ret(YQ _ _ _ _ SHA(path_mapped _ _ _ _ M0 Pub))
Ly By ltac:(pose proof(w2n_lt arr);lia)Kec)as(_&Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by(try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(YoA fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr&len&P&L&Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];
unfold Yqj;rewrite Yq by(pose proof(w2n_lt mark);lia);lia.
Qed.
End QafT.

Module QafU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey.

Import Qgc Qow QgQ QaNm QaN Qgo Qgi QdR Qab QfX Qhe QgW Qhg QaSY QafN QcU Qeq QcG QeS QaRv QafB Qaj QU QafP QaXB QcH QdZ QafO Qa2.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:
prefix_target at_count[YcqG which] (YcqI which)=Some YwE/\
YCI(YcqI which)=true/\
forallb(YaG at_count QcG.writer_family)(functions guestAst)=true/\
returned_tail QafN.YdSj YwE=Some YLd/\
checked_spine QafN.YdSj QafN.YdSk YwE=true/\
keeps_local(YcqG which)YwE&&nobind(YcqG which)YwE=true/\
keeps_local(strlit "wr")YwE&&nobind(strlit "wr")YwE=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.

Theorem YdSv {F} which(s t rows:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->
evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->
reached Yf0 s YLd rows ->
exists dst arr,Ya rows(YcqG which)dst/\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yz.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which)as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf0 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ym9 Yf0 s(w2n hdr) (proj1 M)_(YcqH which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcTv s entry z Yf0(YcqG which) (YcqI which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).

destruct(digest_count_path which)as(WP&Flow&Obs&RP&Sp0&Keep&KeepWr).
destruct(checked_prefix _ _ _ _ WP(YcqI which)bound bound fin ret(reached_root _ _)Tail)
as(post&last&Path&Slots&E).
assert(W:Ya post(YcqG which)dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=Yab dst(n2w 32)).
assert(Hp:Yo bound next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yo9 at_count(YcqI which)bound post YwE(w2n next)Obs(proj1 Mb)Flow
(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct QafN.withdrawals_spine as(Cl&Sp).
assert(Unique:forall u,reached YwE post YLd u ->u=rows).
{ intros u Pub;apply(YccF _ _ Cl Yf0 s u rows YLd Sp(proj1 M)eq_refl);
[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(YdSm _ _ _ RP _ post post last ret(reached_root _ _)E)as(again&fin2&Pub&_).
pose proof(YTQ _ _ Cl YwE Sp0 post again YLd(proj1(path_mapped _ _ _ _ Mb Path))Pub eq_refl)as P.
pose proof(YdSn _ _ _ _ _ P _ _(lr0 _ _))as Lex.
pose proof(YiH _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(YiH _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(YdSp s t rows hdr ret M H Cap Run Hit)as(wd&arr&Wr&Arr&Dlow&Apart&End).
assert(Wpost:Ya post(strlit "wr")wd)by(unfold Ya in*;rewrite<-WrEq;exact Wr).
destruct(YceB post last next wd ret(path_mapped _ _ _ _ Mb Path)HpPost Wpost E)
as(arr2&top&count&u&end_&Pub2&_&_&Arr2&_&_&_&Fits&_).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as<-.
exists dst,arr;split;[unfold Ya;rewrite KeyEq;exact W|split;[exact Arr|unfold next in*;lia]].
Qed.
End QafU.

Module QafV.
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
Import QafM QafN QaRv QafB QafF QPt Qb0 QQ Qaj Qau Qaf QJ QG Qa2 QaN QfX Qcn Qay QaB Qdb QgX Qam QdR Qaa QT QN Qan Qad Qae QeU Qgz QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QafO Qe6 Qab QdZ Qel QY QU QaS QhQ.
Definition YdSw {F}(start en fin:state 64 F)(n:N):=
exists si pl(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n YG<=w2n(pl+n2w 56)%w/\w2n(pl+n2w 56)%w+8<=w2n hdr/\YhA start(pl+n2w 56)%w/\
YaJ(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem YdSx input ctxt s0 k en fin ret rows after n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
reached Yf0 en YLd rows ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y8H,rows)=(None,after) ->
Ya rows(strlit "nwd")(n2w n) ->YdSw start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ En)as Ce.
destruct QafN.withdrawals_spine as(Closed&Spine).
pose proof(YTQ _ _ Closed _ Spine en rows YLd Ce Hit eq_refl)as P.
pose proof(YdSn _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y8H).
destruct(YbC _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yi)by exact(YP _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")Y8H(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkC _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YJP rows))as CallSite.
destruct(YdSS input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)
as[(si&pl&count&hdr&Si&Obj&Original&Nwd&_&Front&Room&Digit&Kept)_].
unfold Ya in Num,Nwd;rewrite Num in Nwd;injection Nwd as<-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End QafV.

Module QafW.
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
Import QafM QafN QaRv QafB QafF QPt Qb0 QQ Qaj Qau Qaf QJ QG Qa2 QaN QfX Qcn Qay QaB Qdb QgX Qam QdR Qaa QT QN Qan Qad Qae QeU Qgz QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QafO QafP QafQ QafA Qde Qe6 QgJ Qel Qab QdZ QY Qaj Qau QU QafR QafT QafU QaXB QcU QcG QcY QaS Qa1 Qcq QbN Qfg Qa9 Qah Qeq Qag Qax Qaf9 QaP.
Local Definition YdSy(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:
forallb(YaG YdSy QcG.writer_family)(functions guestAst)=true/\
YCI YLd=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QafV.
Theorem YdSz input ctxt s0 k en fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->
exists rows arr n hdr mark,reached Yf0 en YLd rows/\
FLOOKUP(globals rows)YWu=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\
w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yz/\
(0<n ->YxG start hdr arr) /\Ycz rows hdr/\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaJ(w2n mark)(globals fin) /\(YoA fin arr mark n/\ YdSw start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YdSm _ _ _ QafN.withdrawals_on_return _ en en fin ret(reached_root _ _)Run)
as(rows&last&Hit&E).
destruct(YdSr input ctxt s0 k en rows ret last D Sites En Hit E)
as(after&hdr&mark&arr&n&Rows&Addr&Called&After&Hp&Num&Front&Bound&Room&Values&Order&Table&Cap).
destruct QafN.withdrawals_spine as(Closed&Spine).
pose proof(YTQ _ _ Closed _ Spine en rows YLd(proj1 Me)Hit eq_refl)as P.
destruct(Yrs _ _ _ _ _ P _ _ E)as(z&Whole&Same);rewrite Run in Whole;injection Whole as<-.
unfold Yy in Same;injection Same as Mem G.
destruct(YdSI start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdSF input ctxt s0 k h D To)
as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yo en base)by(rewrite Eq;exact Base).
destruct(YdSv true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh&arr1&R&A1&RhBase&Rlow&_).
destruct(YdSv false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh&arr2&B&A2&_&Blow&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as<-;injection A2 as<-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y8H)in*.
assert(FinHeap:YaJ(w2n mark)(globals fin)).
{ rewrite G;eapply(Yho YLd rows last(w2n mark)ret(YP _ _(proj1 Me)_ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call YJP,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached YLd rows YJP after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs&Flow).
pose proof(Yo9 YdSy YLd rows after YJP(w2n mark)Obs
(YP _ _(proj1 Me)_ _ Hit)Flow(ex_intro _ mark(conj Hp(conj(N.le_refl _)Cap)))Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(YhE _ _ _ _ Called).
assert(Rh:Ya after(strlit "rh")rh)by(unfold Ya;rewrite Local;exact R).
assert(Bh:Ya after(strlit "bh")bh)by(unfold Ya;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs&tab&B0&_&_&Gap&Fit&_).
exists bs;split;[|lia].
rewrite(Yap _ _(proj1 block_pointer_after_init)(Yf0,en)(proj1 Me)eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(YdSx input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold YoA;rewrite Mem;exact(YdSu start after last mark arr n rh bh ret M
(Yae _ _ _ D)After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End QafW.

Module QafX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I.
Local Definition YdT0(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(YaG YdT0 YUQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdT1(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=Yi ->reached from s Yn5 sys ->
exists t,follows_route ds from s target t/\reached target t Yn5 sys.
Lemma YdT2 ds a b target:YdT0(Seq a b)=false ->excludes_site YdT0 YUQ a=true ->
YdT1 ds b target ->YdT1(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(q&t&Edge&Tail)].
{ assert(M:YdT0 Yn5=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaT _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(Yfb _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdT3 ds key sh f args q target:YUQ f=true ->
YdT1 ds q target ->YdT1(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(cmd&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaT _ _ outside_constructor _ _ _ _(Yfb _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(Yfb _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdT4 p:YdT1[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YdT5:YdT1 Ycru YpT Ys7.
Proof. unfold Ycru;repeat first[apply YdT4|apply YdT2;[reflexivity|vm_compute;reflexivity|]|apply YdT3;[reflexivity|]]. Qed.
Theorem YdT6:YdT1 Ycrr Ys7 Ym4.
Proof. unfold Ycrr;repeat first[apply YdT4|apply YdT2;[reflexivity|vm_compute;reflexivity|]|apply YdT3;[reflexivity|]]. Qed.
End QafX.

Module QafY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qan Qge QaXV Qg3 QcE Qai Qyu QaM QaXb.
Import QafX QaB.
Theorem YdT7 {F}(start s sys:state 64 F)(hdr:word 64)lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YpT s ->
reached YpT s Yn5 sys ->
YaJ(w2n hdr)(globals s) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start Ys7 t/\reached YpT s Ys7 t/\reached Ys7 t Yn5 sys/\
Y8 t/\YaJ(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys(floor&Ptr&Low&Cap)Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YdT5 F s sys(proj1 Ms)Sys)as(t&Path&End).
assert(To:reached YpT s Ys7 t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Ycs1 start s lower M Base Prior Saved At ltac:(pose proof(YaE _ _ _ _ Sys);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycs0 start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(Yl6 _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl4[seq_second;binding_tail;seq_second;seq_second]Ycrw _ _ _ _ _ Ys7 s b U(proj1 Ms)Al)
as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAw _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YQ _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb4 b Yc8 Yc7 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa3.Ybx(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa3.Ybx(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycrt b u(loc "hdr")(loc "bh")next fp sp Yc8 Yc7 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycrw Ycrv Ys7)by(exact(proj2(proj2 U))).
pose proof(YQ _ _ _ _ Hash Mb)as Mu.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yy t=Yy u)by(rewrite<-Mg;exact(Yf5 _ Ycrn _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(Yn _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om].
- split.
+exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+exact(conj Si Keep).
Qed.
End QafY.

Module QafZ.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import QafX Qge Qbl QafY QaB Qf6.
Theorem YdT8 {F}(start b sys:state 64 F)(hdr:word 64):
mapped start ->reached QG.entry_call start Ys7 b ->reached Ys7 b Yn5 sys ->
Y8 b ->YaJ(w2n hdr)(globals b) ->
exists s,reached QG.entry_call start Ym4 s/\reached Ys7 b Ym4 s/\reached Ym4 s Yn5 sys/\
Y8 s/\YaJ(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys(hp&fp&sp&Ptr&Order) (floor&Hp&Low&High);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YdT6 F b sys(proj1 Mb)Sys)as(s&Steps&End).
assert(To:reached Ys7 b Ym4 s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_&U&Slot&Spine&Pure).
pose proof(Yl6 _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl4[seq_second;seq_second;seq_second] (Ykz "validate_header")_ _ _ _ _ Ym4 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:Ycrg entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycro entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ykz "validate_header")Ycrs Ym4)by(exact(proj2 U)).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf5 no_reads Yg5 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(Yn _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import Qde Qcn Qau QafA.

Import Qai.
Theorem YdT9 {F}(start resumed before:state 64 F)(floor:word 64)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock before ->
reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yn5 before ->
YaJ(w2n floor)(globals resumed) ->
exists v,reached QG.entry_call start Ym4 v/\reached constructor_tail resumed Ym4 v/\reached Ym4 v Yn5 before/\
Y8 v/\YaJ(w2n floor)(globals v) /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip YpT)resumed Yn5 before)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(S:reached QG.entry_call start YpT resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(YdT7 start resumed before floor lower M Base S Tail Heap Pr Sv Cut)
as(b&V&ToB&Next&A&H&_&W).
destruct(YdT8 start b before floor M V Next A H)
as(v&Valid&ToV&Path' &Av&Hv&_&W').
assert(From:reached constructor_tail resumed YpT resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.

Theorem YdTA {F}(start resumed before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yn5 before ->
YaJ(w2n floor)(globals resumed) ->
exists v,reached QG.entry_call start Ym4 v/\reached constructor_tail resumed Ym4 v/\reached Ym4 v Yn5 before/\
Y8 v/\YaJ(w2n floor)(globals v) /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(YgW start M Base(YgY _(proj1 M)Sites))as[Prior Saved].
exact(YdT9 start resumed before floor 0 M Base Prior Saved(N.le_0_l _)At Path Heap).
Qed.
End QafZ.

Module Qafa.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QhD Qht QcQ Qg4 Qay QafX QafZ QaB Qf6 QaXw Qfg QdJ.
Theorem YdTB input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ym4 v ->reached Ym4 v Yn5 before ->
Y8 v ->YaJ(w2n(floor:word 64))(globals v) ->
(exists ws,FLOOKUP(globals v)Yhq=Some(ValWord ws) /\w2n ws+640<=low) ->
exists env,reached QG.entry_call start Yoo env/\reached Yoo env Yn5 before/\
YaJ(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next(hp&fp&sp&P&O) (top&Hp&Low&High) (ws&W&Region).
rewrite(proj1 P)in Hp;injection Hp as<-.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsj start v M(Yae _ _ _ D)Visit)as Sc.
change(reached(Seq YJK Yoo)v Yn5 before)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ QafX.outside_constructor YJK _ _ before(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJK,v)=(None,_) |- _=>pose proof E as Normal;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in*.
assert(At:reached QG.entry_call start Yxh en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Normal)]]. }
destruct(Ycsf en mid floor ws hp fp sp rv Ms P O Low Sc(Ycug start en ws M At W)Body)as(H&Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.

Theorem YdTC input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ym4 v ->reached Ym4 v Yn5 before ->
Y8 v ->YaJ(w2n(floor:word 64))(globals v) ->
(exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->
exists env,reached QG.entry_call start Yoo env/\reached Yoo env Yn5 before/\
YaJ(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor(bs&B&Low).
destruct(Ycsc input ctxt s0 k v D Visit)as(bb&ws&Bs&W&Room).
rewrite B in Bs;injection Bs as<-.
eapply(YdTB input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qafa.

Module Qafb.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QhD Qht QcQ Qg4 Qay QhG Qho QgU Qbr Qch Qea QbC Qfg Qav Qah Qdo QnF Qgh QafX Qa9 QeD QgR QaB Qg3 QafZ Qde Qcn QdJ.
Local Example outside_execute_call:forallb(YaG QafX.YdT0 Ydj)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YdTD {F}(s t:state 64 F):
code s=Yi ->reached Yy6 s Yn5 t ->s=t.
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(_&Eq)|(child&child_state&E&Rest)];[congruence|].
inversion E;subst.
match goal with A:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(YaT _ _ outside_execute_call _ _ _ _(Yfb _ _ _ _ C E)No Rest)as Bad;discriminate Bad.
- pose proof(YaT _ _ outside_execute_call Yauo u Yn5 t(Yfb _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma YdTE:YdT1 Ycr6 Yoo Yy6.
Proof. unfold Ycr6;repeat first[apply YdT4|apply YdT2;[reflexivity|vm_compute;reflexivity|]]. Qed.

Import Qai.
Theorem YdTF {F}(start s before:state 64 F)(floor:word 64)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock before ->
reached QG.entry_call start Yoo s ->reached Yoo s Yn5 before ->
YaJ(w2n floor)(globals s) ->
YaJ(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next(ptr&Ptr&Low&High).
pose proof(YaE _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuk start s lower M Base Prior Saved Site ltac:(lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YdTE _ s before(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdO _ _ _ _ _ Path)as At.
pose proof(YdTD t before(YP _ _(proj1 Ms)_ _ At)Rest)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
split.
- rewrite<-(f_equal snd Mg:globals last=globals before);refine(YpB _(YsE _)_(YbJD _) (before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
- intros a Bound;rewrite<-(f_equal fst Mg:memory last=memory before);apply(Ycr0 s last hp fp sp Ms P O Run);lia.
Qed.

Theorem YdTG {F}(start s before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start Yoo s ->reached Yoo s Yn5 before ->
YaJ(w2n floor)(globals s) ->
YaJ(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(YgW start M Base(YgY _(proj1 M)Sites))as[Prior Saved].
exact(YdTF start s before floor 0 M Base Prior Saved(N.le_0_l _)Site Next H).
Qed.
End Qafb.

Module Qafc.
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
Import QaB QafZ Qafa Qafb QQ QG QJ Qcn Qfz Qf6 Qan QaS Qaj Qau Qaa QhQ QaZ2 Qjp QN QT Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdTH input ctxt s0 k resumed before(floor slot:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start constructor_tail resumed ->
reached constructor_tail resumed Yn5 before ->YhA start slot ->
w2n YG<=w2n slot ->w2n slot+8<=w2n floor ->YaJ(w2n floor)(globals resumed) ->
memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTA start resumed before floor M Base Sites At Path Heap)
as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcyR start v Ym4 M Base(YGx _ _ D)eq_refl Root)as(ws&HpW&W).
destruct(YdTB input ctxt s0 k v before floor(w2n slot)D Root Next Arenas Floor(ex_intro _ ws(conj W(Digit ws HpW))))
as(env&E&Rest&Ae&Words).
destruct(YdTG start env before floor M Base Sites E Rest Ae)as(_&End).
rewrite(End slot Fit),(Words slot(N.le_refl _)Front Fit);apply Earlier;assumption.
Qed.
End Qafc.

Module Qafd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Import SourceSemantics.
Import QaX2 Qdm QcE Qan Qad Qae QeU Qgz QgJ QaX4 Qaj Qha Qaf9 QaYk QaYi QZ QaYm QhQ QdE.
Lemma YdTI input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->Ya h(strlit "si")si ->memory h si=Word pl ->
w2n YG<=w2n si/\ w2n si+96<=w2n pl/\YhA start si/\
(forall x,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycps input ctxt s0 k st D Reach)
as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycxq input ctxt s0 k st D Reach)
as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as<-;lia.
Qed.
Import QaYy QdR QaS QQ Qab Qau Qam Qaf9 QafA Qel Qcq Qcn Qde Qai Qay QU.
Import extra.
Theorem YdTJ input ctxt s0 k en fin ret si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yf0 en ->
Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->
exists(hdr:word 64),YhA start si0/\w2n YG<=w2n si0/\w2n si0+16<=w2n hdr/\
YaJ(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSI start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSF input ctxt s0 k h D To)
as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpX h _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdTI input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&Digit&Keys).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply YcqO;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YcyI input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values(conj Obj Other)Front ltac:(lia) (or_intror Keys)Prior Saved Run(N.le_0_l _))).
Qed.
Import QafP QaRv QafC QafM.
Theorem YdTK input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf0 en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->reached Yf0 en YLd rows ->
FLOOKUP(globals rows)YWu=Some(ValWord arr0) ->
w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSI start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSF input ctxt s0 k h D To)
as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
destruct(YdSM input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr&count&_&_&_&Fit&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpX h _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdSp _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&a&_&Published&Before&Apart&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as<-.
rewrite Yq in Fit by(pose proof(w2n_lt hdr);lia).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End Qafd.

Module Qafe.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbk QaYz QaT Qfz QN QG QaB Qax QafM QaXG Qab Qam QeD QdR Qaf Qf6 Qbl.
Import extra.
Import QafN Qel.
Theorem YdTL {F}(start caller:state 64 F):
code start=Yi ->reached QG.entry_call start Yn5 caller ->
exists h en ret fin,reached QG.entry_call start YxJ h/\
reached QG.entry_call start Yf0 en/\
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) /\
reached QG.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))Yn5 caller/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct QafN.header_before_execute as(Unique&Closed&Good&Bad&Outside&Safe).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good Bad At)as(q&h&Mark&H&Path).
pose proof(Yc5 YcyK _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h Yn5 caller)in Path.
destruct(Ya2 _ _ _ _ Path)as[(BadEq&_)|(q&b&Edge&Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
pose proof(YaT _ _ Outside Yf0(set_locals ls(dec_clock h))Yn5 caller Ch Safe Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as<-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpX h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_& ->);reflexivity.
Qed.
Import Qc5 QU Qb0.
Lemma YdTM {F}(s block:state 64 F)si:
code s=Yi ->child_run Yn5 s YiK block ->Ya s(strlit "si")si ->Ya block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Look&Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(YpX _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_& ->);reflexivity.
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
Import Ast.
Import QgR QafX Qbx Qbl Qel Qafb QeD QJ Qaf Qax Qfz QaB QcH QaP Qao Qf6 Qam QN QT Qb0 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Definition YdTN(p:prog 64):=forall F(s caller:state 64 F),
code s=Yi ->reached p s Yn5 caller ->
FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma YdTO p q:excludes_site QafX.YdT0 YUQ p=true ->
keeps_local(strlit "si")p=true ->YdTN q ->YdTN(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaT _ _ QafX.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(Yfb _ _ _ _ C E)Tail);exact(YeG _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma YdTP key sh f args q:YUQ f=true ->key<>strlit "si" ->
YdTN q ->YdTN(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ QafX.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaT _ _ QafX.outside_constructor _ _ _ _(Yfb _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(Yfb _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->YdTN q ->YdTN(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(Yfb _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YdTQ:YdTN constructor_tail.
Proof.
assert(Stop:YdTN Yy6)by(intros F s caller C Path;rewrite(YdTD s caller C Path);reflexivity).
repeat first[exact Stop|apply YdTO;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply YdTP;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End Qaff.

Module Qafg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qck Qax Qb0 QaXD QcP Qc5 QaB QLU QaY QmY QaXG QafN QafW QafR QafP QG Qcn Qgz QeU QcE QaS Qan Qad Qaf Qfz Qf6 Qaa Qaj Qau QdR QaRv QafM QmP QafB.
Import SourceSemantics.
Import QafV Qafc Qafd Qafe Qaff.
Lemma YdTR {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start YiK en ->
exists u,reached QG.entry_call start Yn5 u/\child_run Yn5 u YiK en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Yf8 Ycr1 Ymj Ycr2 Decl Parents QG.entry_call start en YiK
(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT Ycr3(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycr4 p args Actual Good)as(-> & ->).
exists u;exact(conj At Edge).
Qed.

Theorem YdTS input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start YiK block ->
reached YiK block site caller ->
exists resumed before rows arr n hdr mark,
reached QG.entry_call start constructor_tail resumed/\ reached constructor_tail resumed Yn5 before/\ reached Yn5 before site caller/\
FLOOKUP(globals caller)YWu=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\
w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yz/\
reached QG.entry_call start YLd rows/\(0<n ->YxG start hdr arr) /\
Ycz rows hdr/\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaJ(w2n mark)(globals resumed) /\YoA resumed arr mark n/\ child_run Yn5 before YiK block/\
(exists en si pl,reached QG.entry_call start Yf0 en/\Ya en(strlit "si")si/\
memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdTR start block M At)as(before&A&Edge).
destruct(YdTL start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdSz input ctxt s0 k en fin ret D Sites En Whole)
as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)YWu=FLOOKUP(globals rows)YWu)
by(exact(YdSl en rows caller h fin ret site(YP _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdTH input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdTJ input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdTH input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdTQ _ resumed before(YP _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdTM before block si(YP _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdTK input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(Yn _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End Qafg.

Module Qafh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qck Qax Qb0 QaXD QcP Qc5 QaB QLU QaY QmY QaXG QafN QafW QafR QafP QG Qcn Qgz QeU QcE QaS Qan Qad Qaf Qfz Qf6 Qaa Qaj Qau QdR QaRv QafM QmP QafB.
Import SourceSemantics.
Import QafZ Qafa Qafb QcQ QfC Qey QZ Qwl Qah Qc8 QfS QIL Qbk QbE Qa9 QaT Qdb QE3 QdE.
Theorem YdTT input ctxt s0 k resumed before arr(mark:word 64)n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start constructor_tail resumed ->
reached constructor_tail resumed Yn5 before ->w2n YG<=w2n arr ->
w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->
YaJ(w2n mark)(globals resumed) ->YoA resumed arr mark n ->
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaJ(w2n mark)(globals before) /\ YoA before arr mark n.
Proof.
intros D start Sites At Path Front Room(bs&B&Low)Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTA start resumed before mark M Base Sites At Path Alloc)
as(v&V&From&Next&Arenas&Av&Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)constructor_tail resumed _ v(YP _ _(proj1 M)_ _ At)eq_refl From));exact B. }
destruct(YdTC input ctxt s0 k v before mark(w2n arr)D V Next Arenas Av(ex_intro _ bs(conj Bv Low)))
as(env&E&Rest&Ae&We).
destruct(YdTG start env before mark M Base Sites E Rest Ae)as(A&W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad V)as(q&st&Q&R&T).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcV5 input ctxt s0 k st _ v D R T)as(kk&bb&KR&BR&Order).
fold start in KR;rewrite K in KR;injection KR as<-;rewrite Bv in BR;injection BR as<-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr&len&P&L&R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yq;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(Yqj arr j)=w2n arr+(16*j+8))by(unfold Yqj;apply Yq;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import Qafg.
Theorem YdTU input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start YiK block ->
reached YiK block site caller ->
exists rows arr n hdr mark,
reached QG.entry_call start YLd rows/\
FLOOKUP(globals caller)YWu=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\
w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yz/\(0<n ->YxG start hdr arr) /\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaJ(w2n mark)(globals block) /\YoA block arr mark n/\
(exists en si pl,reached QG.entry_call start Yf0 en/\Ya en(strlit "si")si/\
memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(YdTS input ctxt s0 k block site caller D Sites At Path)
as(resumed&before&rows&arr&n&hdr&mark&A&To&_&Ptr&Count&Bound&Front&Room&Cap&Hit&Order&_&Bs&Alloc&Values&Edge&Source).
destruct(YdTT input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key&Heap&Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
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
Import QbV Qhk QaXx Qgt QaO QaS QQ Qak QJ Qaf Qa2 Qel Qdd QZ Qad QT QN QU Qaa Qae Qam Qao QdZ Qaem QcY ProtectedGlobal QaG QaK QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YdTV(p:prog 64):=forall F(s caller:state 64 F)target args bo frame,
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
lreach p s target caller ->YN target(strlit "build_mpt_indexed")args ->
exists t,reached p s Ywl t/\lreach Ywl t target caller/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).

Lemma YdTW off val q:off<88 ->YdTV q ->
YdTV(Seq(Store(Yfn(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&W&Right)]];[contradiction| |].
{ exact(False_rect _(YfB _ _ _ _ _ _ Left Here)). }
destruct(Ybj _ _ _ _ W)as(_&G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h&_&Hi&_);apply Yq;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(YbBp frame bo(memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(YrW s u(Yfn(strlit "bo")off)val(bo+n2w off)%w(w2n bo)M(Ydx s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame(YQ _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below Keep Right Here)as(t&R&Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.

Lemma YdTX kind key sh args q:YN8 kind<>strlit "build_mpt_indexed" ->
YdTV q ->YdTV(DecCall key sh(YN8 kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(a&u&Edge&Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(Yvb _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:QJ.entry_call _ _ _ _ _ _|- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(Ycuo kind _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor Fits Held Run)as(Floor' &Held').
pose proof(Ycuq kind _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
pose proof(YQ _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in*end.
destruct(Next F resume caller target xs bo frame Map(eq_trans B Bo)Floor' Below Held' Tail Here)as(t&R&Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.

Theorem YdTY:YdTV Yr4.
Proof.
assert(Stop:YdTV Ywl).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply YdTW;[vm_compute;reflexivity|]|apply(YdTX BlockAllocate);[discriminate|]|apply(YdTX BlockList);[discriminate|]].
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
Import Ast.
Import QbV Qhk QaXx Qgt QaO QaS QQ Qak QJ Qaf Qa2 Qel Qdd QZ Qad QT QN QU Qaa Qae Qam Qao QdZ Qaem QcY ProtectedGlobal QaG QaK QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafi Qab Qb0 Qaa QG QLU Qcz Qde Qcn Qai QaXF QaZ6 QhM Qav Qay QcX QaZ QaB Qau Qoo Qmo.
Import SourceSemantics Parameters.

Lemma YdTZ {F}(en caller:state 64 F)target args:
lreach YiK en target caller ->YN target(strlit "build_mpt_indexed")args ->
exists s,reached YiK en Yas s/\lreach Yas s target caller/\
memory s=memory en/\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&t&E&Rest)];[contradiction|].
pose proof(Yvb _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> &_)|(q&s&E2&More)];[contradiction|].
pose proof(Yvb _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.

Theorem YdTa {F}(start en caller:state 64 F)target args(mark:word 64)frame:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start YiK en ->lreach YiK en target caller ->
YN target(strlit "build_mpt_indexed")args ->
YaJ(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->
exists t bo,reached YiK en Ywl t/\lreach Ywl t target caller/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo/\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(YdTZ _ _ _ _ Path Here)as(s&Out&Rest&Mem&G).
pose proof(Yn _ _ _ _ _ _ At Out)as Begin.
destruct(YgW _ M Base(YgY _(proj1 M)Sites))as(Stand&Pair).
assert(Arenas:Y8 s).
{ refine(YkR YhT start s Yas 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(a&Alloc&R1)]];[contradiction|exact(False_rect _(YfB _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(u&Clear&R2)]];[contradiction|exact(False_rect _(YfB _ _ _ _ _ _ Left Here))|].
destruct Floor as(h&H&Lo&Cap);rewrite<-G in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycyd s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_&_&Keep).
assert(Fu:holds frame(memory u))by(eapply(YbBp frame mark(memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YQ _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(Ycqq a u bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Clear)).
assert(Au:YaJ(w2n bo+88)(globals u))by(rewrite Gu;exists(Yab bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(YdTY F u caller target args bo frame(YQ _ _ _ _ Clear Ma)ltac:(rewrite Gu;exact Bo)Au ltac:(intros x X;specialize(Below x X);lia)Fu R2 Here)as(t&R&T&B&Fl&Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply Yn;[exact Out|];eapply Yn;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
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
Import Ast.
Import QbV Qhk QaXx Qgt QaO QaS QQ Qak QJ Qaf Qa2 Qel Qdd QZ Qad QT QN QU Qaa Qae Qam Qao QdZ Qaem QcY ProtectedGlobal QaG QaK QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb5 QeR Qav Qay Qah QfV Qab QG Qcn Qde Qai QY QaB Qmo.
Import SourceSemantics Parameters.
Theorem YdTb {F}(start s caller:state 64 F)target args bo frame:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start Ywl s ->lreach Ywl s target caller ->
YN target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
exists t,reached Ywl s YaV t/\lreach YaV t target caller/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(YgW _ M Base(YgY _(proj1 M)Sites))as(Prior&Saved).
destruct(Ycv7 start s 0 M Base Prior Saved At(N.le_0_l _))as(hp&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h&H&Low&High);rewrite(proj1 P)in H;injection H as<-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&R1)]];[contradiction|exact(False_rect _(YfB _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(t&Skip&R2)]];[contradiction|exact(False_rect _(YfB _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Visit:reached Ywl s YaV u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ycv6 entry mid hp rv Ms(proj1 P)(proj1 O)High(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)
as(buf&stop&Stop&_&Lo&_&Space&_&_&Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(Yap _ YRG _(Yh guestFn_bal_init,entry) (proj1 Ms)_ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(YbBp frame bo(memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qafk.

Module QSc.
Import Base Classical.
Import words.
Import panSem.
Import QaO QfD QeU QfS QZ QgJ Qwl.
Open Scope N_scope.

Definition Y6X(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count/\(a=(arr+n2w(16*j))%w \/a=Yqj arr j);
holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr/\
m(Yqj arr j)=Word len/\YtK h ptr len/\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr&len&P&L&R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.




Theorem YdTc {F}(s t:state 64 F)arr h i ptr len:
w2n arr+16*(i+1)<=w2n h ->YoA s arr h i ->
YtK h ptr len ->len<>n2w 0 ->
memory t(arr+n2w(16*i))%w=Word ptr ->memory t(Yqj arr i)=Word len ->
(forall a,a<>(arr+n2w(16*i))%w ->a<>Yqj arr i ->memory t a=memory s a) ->
YoA t arr h(i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=Yqj arr i).
assert(W:YvJ written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:Yij(cells(Y6X arr h i))written).
{ intros a(j&J& [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold Yqj in Eq;
rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(Y2Y(Y6X arr h i)written(memory s)(memory t)W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End QSc.

Module Qafl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafh Qafj Qafk Qb5 QSc QaO Qgz Qad QZ QfS QeU Qhk QafM QaRv Qan QdE Qaa QJ Qao Qa2 Qb0 Qcn QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Qak QdZ QcX QdR Qoo QY Qc5 Qaa Qaf.
Import lemmas.
Lemma YdTd {F}(en caller:state 64 F)site args si pl:
Ya en(strlit "si")si ->memory en si=Word pl ->lreach YiK en site caller ->
YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Rest)];[contradiction|].
destruct(Yg0 _ _ _ Read)as(w& ->);destruct(YKK _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Si in X;injection X as<-.
unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YiH(strlit "pl")body st site caller eq_refl Rest)end;reflexivity.
Qed.

Definition YdTe pl arr mark n:=
YbBn(YiB(pl+n2w 56)%w(Word(n2w n))) (Y6X arr mark n).
Theorem YdTf input ctxt s0 k block site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start YiK block ->
lreach YiK block site caller ->YN site(strlit "build_mpt_indexed")args ->
exists t bo pl arr n mark,reached YiK block YaV t/\lreach YaV t site caller/\
Ya caller(strlit "pl")pl/\FLOOKUP(globals caller)YWu=Some(ValWord arr) /\
n<=2^32/\w2n(pl+n2w 56)%w+8<=w2n arr/\w2n arr+16*n<=w2n mark/\ w2n mark<=w2n bo/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\
owned_below(YdTe pl arr mark n)mark/\ holds(YdTe pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(YdTU input ctxt s0 k block site caller D Sites At(Yac _ _ _ _ Path))
as(rows&arr&n&hdr&mark&Hit&Ptr&Count&Bound&Front&Room&Cap&Order&Key&Alloc&Values&en&si&pl&_&_&_&_&Cnt&Si&Obj&Fits).
pose proof(YdTd block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
set(frame:=YdTe pl arr mark n).
assert(Geometry:forall a,cells(Y6X arr mark n)a ->w2n arr<=w2n a/\w2n a+8<=w2n mark).
{ intros a(j&J& [->| ->]);unfold Yqj;rewrite Yq by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YdTa start block caller site args mark frame M(Yae _ _ _ D)Sites At Path Here Alloc Below Held)
as(mid&bo&Reach&Tail&Bo&Before&Fl&F).
destruct(YdTb start mid caller site args bo frame M(Yae _ _ _ D)Sites(Yn _ _ _ _ _ _ At Reach)Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t&Next&To&Bt&Ft&V).
exists t,bo,pl,arr,n,mark;split;[exact(Yn _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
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
Import SourceSemantics Parameters.
Import Qafh Qafj Qafk Qb5 QSc QaO Qgz Qad QZ QfS QeU Qhk QafM QaRv Qan QdE Qaa QJ Qao Qa2 Qb0 Qcn QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcU QcG QcY Qeq Qax QQ7 QPt QgJ QfD Qaf Qaa Qel Qa7 QT Qau Qam.
Local Definition YdTg(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:
forallb(YaG YdTg writer_family)(functions guestAst)=true/\
YCI YaV=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YdTh {A B}(f:A->option B)x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End Qafm.

Module QSC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2 Qel Qaem QJ Qao Qaf QN QT QmY QPt QdZ Qaa.

Fixpoint prefix_before_calls(depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=
match depth with
|O=>Some p
|S n=>match p with
|Dec _ _ _ q=>prefix_before_calls n name q
|DecCall _ _ f _ q=>if bool_decide(f=name)then None else prefix_before_calls n name q
|Seq a b=>match allcalls name a with[]=>prefix_before_calls n name b|_=>None end
|_=>None end end.

Lemma YdTi {F} depth name p q(s u:state 64 F)target args:
prefix_before_calls depth name p=Some q ->lreach p s target u ->YN target name args ->
exists mid,reached p s q mid/\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)];[contradiction|].
pose proof(Yvb _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
*pose proof(YfB _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
*destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
*destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
*pose proof(Yvb _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.

Example receipt_binding_before_builders:
prefix_before_calls 6(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Some YtC.
Proof. reflexivity. Qed.
End QSC.

Module Qafn.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QmY Qb5 Qb0 QcS QSC Qao Qel Qc5 Qa1 Qak QN Qa2 QJ QU QPt.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)YiK with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition YdTj:=binding "rroot".
Definition YA0:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition YdTk key size next:=DecCall(strlit key)One(strlit "alloc")[Const(n2w size)]next:prog 64.
Definition YdTl args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:
tx_root_allocation=YdTk "txroot" 32(Seq(YdTl[loc "txs";loc "ntx";loc "txroot"])YdTj) /\
YdTj=YdTk "rroot" 32(Seq(YdTl[loc "rcs";loc "ntx";loc "rroot"])YA0) /\
YA0=YdTk "bloom" 256(Seq(discard "logs_bloom"[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth(p:prog 64):nat:=
match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot")then O else S(tx_allocation_depth q)
|Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.




Import finite_map.
Import extra.
Import Qae QaO Qad Qaf QT Qaw QdZ.
Lemma YdTm {F}(s caller:state 64 F)key size tail site args hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
lreach(YdTk key size tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->
exists u,lreach(YdTk key size tail)s tail u/\lreach tail u site caller/\
Ya u(strlit key)hp/\memory u=memory s/\Yo u(Yab hp(n2w size)) /\
w2n hp+w2n(n2w size:word 64)<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yz.
Proof.
intros C Hp Cap Path Here.
destruct(YmY _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs&Ar&L&_);rewrite A in Ar;injection Ar as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(YpX s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yo s ptr)in P;unfold Yo in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdTn {F}(s caller:state 64 F)call tail site args:
~In args(allcalls(strlit "build_mpt_indexed")call) ->
lreach(Seq call tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->
exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u/\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&Rest)]].
- contradiction.
- exact(False_rect _(Ex(YfB _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma YdTo {F} p(s:state 64 F)q u r v:
lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End Qafn.

Module Qafo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafn QmY Qa1 Qc5 QaO Qad Qaf QN QT QJ Qa2 Qao Qae QU QdZ Qel.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdTp {F}(s caller:state 64 F)key actual site args next hp frame:
let call:=YdTl actual in let tail:=Seq call next in let root:=YdTk key 32 tail in
code s=Yi ->lreach root s site caller ->YN site(strlit "build_mpt_indexed")args ->
~In args(allcalls(strlit "build_mpt_indexed")call) ->Yo s hp ->w2n hp<=w2n Yz ->
holds frame(memory s) ->
(forall u z,lreach root s call u ->Ya u(strlit key)hp ->Yo u(Yab hp(n2w 32)) ->
w2n hp+32<=w2n(Yab hp(n2w 32)) ->w2n(Yab hp(n2w 32))<=w2n Yz ->
holds frame(memory u) ->evaluate(call,u)=(None,z) ->
holds frame(memory z) /\Yo z(Yab hp(n2w 32))) ->
exists z,lreach root s next z/\lreach next z site caller/\holds frame(memory z) /\
Yo z(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32)) /\w2n(Yab hp(n2w 32))<=w2n Yz.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(YdTm s caller key 32 tail site args hp C Hp Cap Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
destruct(YdTn u caller call next site args Apart Rest Here)as(z&Run&Edge&Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept&Hafter).
exists z;split;[exact(YdTo _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End Qafo.

Module Qafp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafn Qafo QmY Qb0 Qa1 Qc5 QaO Qad Qaf QN QT QJ Qa2 Qao Qae QU QdZ Qel QPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdTq {F}(block s caller:state 64 F)site args hp frame:
code block=Yi ->lreach YiK block tx_root_allocation s ->lreach tx_root_allocation s site caller ->
YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y0V 2 ->
Yo s hp ->w2n hp<=w2n Yz ->holds frame(memory s) ->
(forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)]in
(Some actual=List.nth_error Y0V 0 \/Some actual=List.nth_error Y0V 1) ->
lreach YiK block(YdTl actual)u ->Ya u(strlit key)dest ->Yo u mark ->
w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n Yz ->
holds frame(memory u) ->evaluate(YdTl actual,u)=(None,z) ->
holds frame(memory z) /\Yo z mark) ->
exists b top,lreach YiK block YA0 b/\lreach YA0 b site caller/\
Yo b top/\w2n hp+64<=w2n top/\w2n top<=w2n Yz/\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx&Rc&_).
assert(C0:=Yc2 _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(YdTp s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdTj hp frame C0 Trail Here
ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hp Bound Held
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(YdTo _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(r&Step&Rest&Fr&Hr&Grow&Cap).
pose proof(YdTo _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=Yc2 _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(YdTp r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"]site args YA0 _ frame Cr Rest Here
ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hr Cap Fr
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(YdTo _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(b&StepB&RestB&Fb&Hb&GrowB&CapB).
exists b,(Yab(Yab hp(n2w 32))(n2w 32));split;[exact(YdTo _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End Qafp.

Module Qafq.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR QRm.
Import QaOS QaDb QnG QiY Qdo Qam ProtectedGlobal Qa3.
Import QaSR QaTS.
Definition YdTr {F}(s:state 64 F)(hdr:word 64):=
exists hp,Yo s hp/\ w2n hdr<=w2n hp/\ w2n hp<=w2n Yz/\
Yb4 s Yc8 Yc7 YG.
Lemma YdTs {F}(s t:state 64 F)hdr:
globals t=globals s ->YdTr s hdr ->YdTr t hdr.
Proof. unfold YdTr,Yo,Yb4;intros ->;auto. Qed.
Lemma YdTt {F}(s t:state 64 F)hdr ret:
mapped s ->YdTr s hdr ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YdTr t hdr.
Proof.
intros M(hp&Hp&Low&Fit&St&Pad&A&P&H&H2)E.
assert(Floor:YaJ(w2n hdr)(globals s))by(exists hp;auto).
destruct(YpB _(YsE _)_(Ycdz _)_ Ycdy s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(YbG _ _(Ybx(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbG _ _(Ybx(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.

Theorem YdTu {F} root(start s t:state 64 F)hp hdr node ret:
mapped start ->YcfW root start ->reached root start(Yh guestFn_node_rlp)s ->
Yo s hp ->w2n hdr<=w2n hp ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YdTr t hdr.
Proof.
intros M(Runtime&_)At Hp Low Nd E.
destruct(YcVW root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
destruct(Runtime s hp At Hp)as(Cap&Layout).
assert(Initial:YdTr s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_&G&_)|(en&z&rv&Ent&_&Same&_&Run&_&G&_)].
- exact(YdTs s t hdr G Initial).
- apply(YdTs z t hdr G).
eapply YdTt;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(YdTs s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End Qafq.

Module Qafr.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QRm QPa Qyg QaOP QaOQ Qdb QlJ Qay QaOM Qam QaKr QDg.

Import QG6 QaTS QaOG QaOI QaSi Qo4 QaOL QaYo QaTT Qafq QaYs QaYr.
Theorem YdTv {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start YcVQ s ->
Yd2 s h hp live kinds ->YmE s h live kinds ->live node ->Ya s(strlit "node")node ->
evaluate(YcVQ,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycxz root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_&_&_&Hp0&_&_&Floor&_).
destruct(YdTu root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia)N Run)
as(ptr&len& -> &next&Hp&Base&Cap&Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(Ycy5 after last hdr node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
Theorem YdTw {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start(Yh guestFn_node_hash)s ->Yd2 s h hp live kinds ->
YmE s h live kinds ->live node ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycxx s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzc s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVQ en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycxx en last hdr);apply(YdTv root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Theorem YdTx {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->YcfW root start ->reached root start nonempty_root_hash s ->
Yd2 s h hp live kinds ->YmE s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycy8 s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycxx en z hdr).
{ exact(YdTw root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaD copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(YlZ u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
pose proof(Qex.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YdTy {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->YcfW origin start ->reached origin start(Yh guestFn_mpt_root)s ->
YE9 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycy8 s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFO s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(YnV _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YdTx origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem YdTz {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->YcfW origin start ->reached origin start index_root_tail s ->
YE9 s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycy8 s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YbC _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkC _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YdTy origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVK(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YlZ released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End Qafr.

Module Qafs.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs QbL QaOV QaKt QcE.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qds QaOj QaOi Q5F QRm QaOk QaPB QaP9 Qai.

Import Qgz Qau Qaj Qad QaN QaTU QgJ QaTc QaTV QeU QfD QaSi QaRr QaKo QyM Qdl QaTT QaKn QQ Qaez QaO.
Theorem YdU0 {F}(start head t:state 64 F)mark arr n frame:
mapped start ->base_addr start=n2w sourceBase ->YdRj start ->
reached QG.entry_call start YuW head ->Ya head(strlit "m")mark ->
YE9 head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->YoA head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
holds frame(memory head) ->
(forall s u i,reached QG.entry_call start Yin s ->Ya s(strlit "m")mark ->
YE9 s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "i")(n2w i) ->i<n ->YoA s arr mark n ->
holds frame(memory s) ->evaluate(Yin,s)=(None,u) ->holds frame(memory u)) ->
evaluate(YuW,head)=(None,t) ->YE9 t mark/\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached YuW head YuW s ->Ya s(strlit "m")mark ->
YE9 s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoA s arr mark n ->
holds frame(memory s) ->evaluate(YuW,s)=(None,t) ->YE9 t mark/\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yin,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yin,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yin eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcHU start(dec_clock s)Yin M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
pose proof(RowFrame(dec_clock s)u(w2n ix)Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybk(strlit "m")Yin eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybk(strlit "slice_arr")Yin eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybk(strlit "n")Yin eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Held Loop).
Qed.
End Qafs.

Module Qaft.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QdE QMn QaKp QaKo QDg QFu QaKr QaOW Qgo QaOV QcE Qab Qaj QG QaS Qau QGh QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOd Qdb Qay Qa6S Qam QaOi QaOg QaOU QRm Q5F QaKt Qa0 QbL.
Local Opaque guestAst Yi evaluate.
Import QaPA QaP9 Qai QaOj.

Import QaTe QaTg QaTi QfD QaTT QeU QaOf QaKn QaTV QaOV QaOk QaTU Qfo QaTf QaUZ QaTj QaYm QafK QafJ QafL.
Theorem YdU1 input ctxt s0 k row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yin row ->YE9 row h ->Ya row(strlit "m")h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoA row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YJx row slot first second ->
evaluate(Yin,row)=(None,t) ->YJx t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHi _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya4 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yin row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHG _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVn start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbC _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHc setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkC;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgC row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst&Vst&Gl).
destruct(YcW4 start row Yin M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YJx st slot first second)by(apply(Ycxu row st key(n2w i)slot first second(YP _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YcgA st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVp st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcX _ _ _ _ Inc)as(val&_& ->).
pose proof(YdSd(pair_check:=Ycxs first second)start M Base(YdSe start))as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h slot 1 ptr len v Visit Hin(Ycff st h Owned Fst)Ptr Len Good
(proj1(Ycxt st slot h first second)Wst)ltac:(lia)Ord Call)as(_&After).
exact(proj2(Ycxt mid slot h first second)After).
Qed.
End Qaft.

Module Qafu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafs Qaft QafL QaO QaYm Qaez QaKn QdE QT QU QaKr QDg QaOk QfD QeU QaTT QG QQ QN QJ Qaj Qau Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdU2 input ctxt s0 k head t mark arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YuW head ->Ya head(strlit "m")mark ->
YE9 head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->YoA head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
(forall a,cells frame a ->w2n a+16<=w2n mark/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->
holds frame(memory head) ->evaluate(YuW,head)=(None,t) ->YE9 t mark/\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
apply(YdU0 start head t mark arr n frame M Base(YdSf input ctxt s0 k D)Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(YcHU start row Yin M Base eq_refl Row)as(key&K&Kr&_).
apply(holds_local frame(memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit&Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(YdU1 input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr
(Order ltac:(lia)key K) (Low key K)Fit(conj P S)Run)).
Qed.
End Qafu.

Module Qafv.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qaw QaOH QgB QaNl QaK QaOI QaOJ Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaOO QaOP QaOR QG6 Qam QaOS QaRr QaOk QRm QaKn QaKp Qad Qq3 Qdy.


Import QaTU QaTT QaTS Qcz QaON Qai QfW QaYm QaYq QaYs QaYo QaTV QgJ Qgz QaTe QaUa Qha QaUZ Qafr Qafu QPT QaO.
Theorem YdU3 input ctxt s0 k s t mark dst lower ret arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9C s mark arr n ->(0<n ->Y1Y start arr) ->
w2n mark<=w2n Yz ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n YG<=w2n a/\ w2n a+16<=w2n mark/\
Y1Y start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YrX _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YrX _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFK inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHa start u M B(Yn _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq YuW index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YuW,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfQ YuW eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s YuW head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_&Arr0&N0&Bound&Size&V0).
destruct(Ycfy s head mark arr n(conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0)))))Keys Old)as(Ah&Nh&Vh).
assert(Hm:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:YE9 head mark)by(apply Ycff;[exact(YcJg u mark Owned)|exact(Ycg5 head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame(memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_&Small&_);lia. }
destruct(YdU2 input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order
ltac:(intros a Cell;destruct(Cells a Cell)as(_&Small&KeyBefore&_);exact(conj Small KeyBefore))HeldHead Loop)as(Tree&HeldPost).
assert(Handle:Ya post(strlit "m")mark)by(unfold Ya;rewrite(Ybk(strlit "m")YuW eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:Ycy8 post final mark dst).
{ apply(YdTz index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Ycfg start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _)Tree Handle);try assumption.
- unfold Ya;rewrite(Ybk(strlit "out")YuW eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybk(strlit "mark")YuW eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame(memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base&Small&_&Apart);apply EndFrame;try assumption;lia.
Qed.
End Qafv.

Module Qafw.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import QN.
Lemma YdU4 {F}(s:state 64 F)f(vs:list(panSem.v 64))ps fn sh b ls rt:
code s=Yi ->FLOOKUP Yi f=Some(ps,(fn,sh)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->
b=fn/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate L].
Qed.
End Qafw.

Module Qafx.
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
Import Qafv QPT QgJ Qaf QN QT QJ QU Qel Qay Qdb QaRs Qad QaO QG QQ Qcn Qde Qau Qam Qa1 Qan Qaj Qai QPt Qao Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafw.
Local Lemma YdU5 {A B}(f:A->option B)x y z c vs:
f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.

Theorem YdU6 input ctxt s0 k s t x y out dst hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->let args:=[x;y;Var Local out]in
reached QG.entry_call start(discard "build_mpt_indexed" args)s ->
(forall ls,QJ.entry_call s(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
YdRl start(set_locals ls(dec_clock s))) ->
Ya s out dst ->Yo s hp ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n YG<=w2n a/\w2n a+16<=w2n hp/\
Y1Y start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->
holds frame(memory t) /\Yo t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(YgW _ M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as(Prior&Saved).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
destruct(YdU5(eval s)x y(Var Local out)_ _ Out A)as(v&w& ->).
assert(E:QJ.entry_call s(strlit "build_mpt_indexed")args body ls rt)
by(exists[v;w;ValWord dst];exact(conj A(conj Look(YkC _ _ _ _ Run)))).
destruct(YdU4 s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Inputs _ E)as(mark&arr&n&Call&Order&Cap).
pose proof(proj1 Call)as H;change(Yo s mark)in H;unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(At:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(Ycc8 entry z hp val C Hp Body)].
exact(YdU3 input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body(N.le_0_l _)).
Qed.
End Qafx.

Module Qafy.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo.
Definition finish_list_tail:=
match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import QaRy Qa88 Qa8A QaZ.
Theorem YdU7 {F}(s t:state 64 F)dst h n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w h) ->
Ya s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(h+n)) /\globals t=globals s/\YdH s t(w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaD header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w))by
(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yq;lia).
destruct(Qgv.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P
ltac:(lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YAF copy eq_refl s u _(proj1 M)Copy)).
pose proof(YQ _ _ _ _ Copy M)as Mu.
destruct(YbC _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>
destruct(Ybfq entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(YlZ _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.

Theorem YdU8 {F}(s t:state 64 F)dst n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->
w2n dst+9+n+32<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Ykr(n2w n)+n)) /\globals t=globals s/\YdH s t(w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YccT st z(n2w n)finish_list_tail ret M Pay E)
as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w(Ykr(n2w n))))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YdU7 entry fin dst _ n ret Me Ds H Pn(YbH5 _)Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qafy.

Module Qafz.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.
Import QaD3 Qa8A Qafy Qa88 Qa0 QPr Q6M.
Definition older_words {F}(s t:state 64 F)floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma YdU9 {F}(s u:state 64 F)a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(YMX(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,Ya u(strlit "w")(n2w size) /\1<=size/\w2n dst+size<=w2n endp/\
globals u=globals s/\older_words s u(w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU8 entry z dst n val M D E ltac:(lia)Run)as(-> &G&Mem).
pose proof(YbH5(n2w n))as Size.
exists(Ykr(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qafz.

Module Qag0.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.
Import Qafz QaD3.
Lemma YdUA {F} (s u:state 64 F)dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(YMX(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes/\w2n p+bytes<=YbHD p/\
globals u=globals s/\older_words s u(w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMj,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHG entry z p n val M Base Nn Fit Run)as(k&Lo&Bound& -> &G&Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.
Import QaD3.
Lemma YdUB {F} (s u:state 64 F)dest src width p:
mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(YMX(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->
Ya u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31/\
globals u=globals s/\YdH s u(w2n p)(1+width) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMj,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(Ybfj entry z p _ val M Base Nn ltac:(rewrite Id;exact Width)Fit Run)as(R&Bound&G&Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) ;congruence.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.
Import QaD3 Qa0 Qag1 Qeg Qxd.
Definition YdUC:=match first_loop(Yh guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition YdUD:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition YdUE:=YMX(strlit "rlp_encode_bytes")[loc "t";YdUD;Const(n2w 32)].
Definition topic_step:=Seq YdUE(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition YdUF:=Cmp asm.Less(loc "j")(loc "nt").


Definition YdUG {F}(start s:state 64 F)base limit:=
mapped s/\ exists ptr,Ya s(strlit "t")ptr/\ base<=w2n ptr<=limit/\
globals s=globals start/\(forall a,w2n a+8<=base ->memory s a=memory start a) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YdUH {F}(start s u:state 64 F)base limit:
heapEnd+31<=limit ->limit+128<dimword 64 ->YdUG start s base limit ->
evaluate(topic_step,s)=(None,u) ->YdUG start u base limit.
Proof.
intros Max Fit(M&p&P&Bound&G&Mem&Local)Run.
destruct(Ya4 _ _ _ _ Run)as(x&Call&Tail);destruct(Ya4 _ _ _ _ Tail)as(y&Advance&Inc).
destruct(YdUB s x(loc "t")YdUD 32 p M P ltac:(lia)ltac:(lia)Call)as(W&End&Gx&Writes&Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(YcX _ _ _ _ Advance)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
destruct(YcX _ _ _ _ Inc)as(z&_& ->).
split;[exact(YQ _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem YdUI {F}(s t:state 64 F)p limit:
mapped s ->Ya s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->
evaluate(While YdUF topic_step,s)=(None,t) ->YdUG s t(w2n p)limit.
Proof.
intros M P Bound Max Fit;apply(Ybn0(fun u=>YdUG s u(w2n p)limit)YdUF topic_step).
- reflexivity.
- intros;assumption.
- intros;eapply YdUH;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.
Import QaD3 Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg Qag2.
Definition YdUJ k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma YdUK {F} k src(s t:state 64 F)p n:Ya s(strlit src)p ->
Ya s(strlit "w")(n2w n) ->evaluate(YdUJ k src,s)=(None,t) ->
t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(YcX _ _ _ _ E)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-;reflexivity.
Qed.
Definition Y9K n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition YdUL a b:=YMX(strlit "rlp_finish_list")[loc a;loc b].
Definition YdUM:=YMX(strlit "rlp_encode_bytes")[loc "r";Y9K 24;Y9K 32].
Definition YdUN:=Seq(YdUL "tstart" "t")(Seq(YdUJ "r" "tstart")
(Seq YdUM(Seq(YdUJ "r" "r")(Seq(YdUL "q" "r")(Seq(YdUJ "q" "q")
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint YaPa(p:prog 64):option(prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>YaPa q
|Seq(While _ _)q=>Some q
|Seq _ q=>YaPa q|_=>None end.


Theorem YdUO {F}(s t:state 64 F)row topics endp:
mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->
evaluate(YdUN,s)=(None,t) ->
exists q,Ya t(strlit "q")q/\w2n row<=w2n q<=heapEnd+49/\globals t=globals s/\older_words s t(w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya4 _ _ _ _ Run)as(a&Finish&Tail);destruct(Ya4 _ _ _ _ Tail)as(b&Inc&Tail2).
destruct(YdU9 s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n&Wa&N&End&Ga&A&La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YdUK "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in*.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yq;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya4 _ _ _ _ Tail2)as(c&Data&Tail3);destruct(Ya4 _ _ _ _ Tail3)as(d&Inc2&Tail4).
assert(Ma:mapped a)by exact(YQ _ _ _ _ Finish M).
destruct(YdUA b c(loc "r")(Y9K 24)(Y9K 32)pa Ma B ltac:(lia)Data)as(k&Wc&K&Bound&Gc&C&Lc).
unfold YbHD in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdUK "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in*.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yq;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya4 _ _ _ _ Tail4)as(e&Compact&Tail5);destruct(Ya4 _ _ _ _ Tail5)as(f&Inc3&Inc4).
destruct(YdU9 d e(loc "q")(loc "r")row pc(YQ _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YdUK "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(YcX _ _ _ _ Inc4)as(z&_& ->).
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Theorem YdUP {F}(s t:state 64 F)q:
mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdUC,s)=(None,t) ->
exists next,Ya t(strlit "q")next/\w2n q<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t(w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdU _ _ _ _ _ _ Run)as(logval&z&_&Run1& ->).
destruct(YdU _ _ _ _ _ _ Run1)as(r&z1&Read&Run2& ->).
set(u:=set_var(strlit "log")logval s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybd _ _ _ _ Qu)in Read;injection Read as<-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in*.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yq;lia).
destruct(Yhk _ _ _ _ _ _ _ Run2)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&Tail& ->).
change(OPT_MMAP(eval b)[loc "r";Y9K 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(Y9K 0))as[src|]in Args;[|discriminate Args];injection Args as<-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMj,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfj entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val&Fit&G&W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in*.
destruct(Ya4 _ _ _ _ Tail)as(d&Advance&Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YdUK "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in*.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yq;lia).
destruct(YdU _ _ _ _ _ _ Decl)as(v&z2&V&Decl2& ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as<-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in*.
destruct(YdU _ _ _ _ _ _ Decl2)as(v&z3&V&Decl3& ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybd _ _ _ _ Re)in V;injection V as<-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in*.
destruct(YdU _ _ _ _ _ _ Decl3)as(nt&z4&_&Decl4& ->).
destruct(YdU _ _ _ _ _ _ Decl4)as(j&z5&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq(While YdUF topic_step)YdUN,head)=(None,z5))in Both.
destruct(Ya4 _ _ _ _ Both)as(v&Loop&Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yq;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YQ _ _ _ _ Call M).
destruct(YdUI head v ptr(heapEnd+40)Mh Hp ltac:(lia)ltac:(lia)ltac:(lia)Loop)
as(Mv&endp&End&Interval&Gv&Mem&Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
destruct(YdUO v z5 q ts endp Mv Qv Tv End ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next&Result&Bound&Gz&Old).
exists next;split;[repeat(apply YcJ;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Definition YdUQ:=match first_loop(Yh guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition YdUR:=Cmp asm.Less(loc "idx")(Const(n2w 6)).


Lemma YdUS {F}(s t:state 64 F)bloom:
Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(YdUQ,s)=(None,t) ->Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom).
Proof.
intros B Fit Run.
destruct(YdU _ _ _ _ _ _ Run)as(bit&z&_&Run1& ->).
destruct(YdU _ _ _ _ _ _ Run1)as(index&z1&_&Run2& ->).
destruct(YdU _ _ _ _ _ _ Run2)as(byte&z2&Shift&Run3& ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in*end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as<-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(YdU _ _ _ _ _ _ Run3)as(bv&z3&_&Stage& ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ya4 _ _ _ _ Stage)as(a&Store&Advance);destruct(YcX _ _ _ _ Advance)as(v&_& ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yq;lia).
destruct(YEE _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L&_&W).
split;[repeat(apply YcJ;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem YdUT {F}(s t:state 64 F)bloom:
Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While YdUR YdUQ,s)=(None,t) ->older_words s t(w2n bloom).
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom)).
{ refine(Ybn0(fun u=>Ya u(strlit "bloom")bloom/\older_words s u(w2n bloom))YdUR YdUQ eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U&Old)E;destruct(YdUS u v bloom U Fit E)as(V&W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY.
Definition YdUU:=discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma YdUV {F}(s t:state 64 F)st pad front dst n:
mapped s ->Yb4 s st pad front ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(YdUU,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M(St&Pad&Al&Ap&Sp&Pf)Nn Out Fit Room Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybml entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(YiB a(memory entry a)))end.
- unfold YxW,Yij,Yny;cbn[YiB cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YdUW {F}(s t:state 64 F)hp bloom st pad front n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(Yc52 _ _ _ hp ret M Heap Run)as(b&fin&Mb&Lb&Data&Alloc&End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact Heap).
destruct(YccZ b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&last&Mc&Lc&Mem&Hc&Room&Top&Body&Last&_&Gc).
destruct(YaD YdUU _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:Yb4 c st pad front)by(unfold Yb4 in*;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YdUV c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in*;pose proof(w2n_lt Yz);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybk(strlit "bloom")YdUU eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->).
set(head:=set_var(strlit "idx")idx u)in*;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(Ydq(While YdUR YdUQ)_ head z ret(fun a b w E=>YfQ(While YdUR YdUQ)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaD Yc4t _ _ _ _ eq_refl Tail2)as(e&Release&R).
pose proof(YQ _ _ _ _ Hash Mc)as Mu;pose proof(YQ _ head _ _ Loop Mu)as Mv.
pose proof(Yc4v v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YdUT head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2.
Lemma YdUX {F}(s t:state 64 F)hp:Ya s(strlit "mark")hp ->
evaluate(While YdUR YdUQ,s)=(None,t) ->Ya t(strlit "mark")hp.
Proof.
intros H;apply(Ybn0(fun u=>Ya u(strlit "mark")hp)YdUR YdUQ eq_refl(fun _ I=>I));[|exact H].
intros u v U E;pose proof(YoX(strlit "mark")YdUQ 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn[YuV]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem YdUY {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yo t hp.
Proof.
intros M H Fit Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Mark&Alloc& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold Yo in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mk:Ya b(strlit "mark")hp)by(unfold b;at_words).
destruct(YccZ b last(strlit "h")(Const(n2w 32))_ 32 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&fin&Mc&Lc&_&_&_&_&Body&_&G&_).
assert(Kc:Ya c(strlit "mark")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(YaD YdUU _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Ku:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Ybk(strlit "mark")YdUU eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->);set(head:=set_var(strlit "idx")idx u)in*.
assert(Kh:Ya head(strlit "mark")hp)by(unfold head;at_words).
destruct(Ydq(While YdUR YdUQ)_ head z ret(fun a b w E=>YfQ(While YdUR YdUQ)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaD Yc4t _ _ _ _ eq_refl Tail2)as(e&Rel&R).
pose proof(YQ _ _ _ _ Hash Mc)as Mu;pose proof(YQ _ head _ _ Loop Mu)as Mv.
destruct(YbVK v e hp(proj1 Mv)(YdUX head v hp Kh Loop)Rel)as(_&_&Store).
pose proof(return_state _ _ _ _ R)as ->;unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdUZ {F}(s t:state 64 F)st pad front ret:code s=Yi ->
Yb4 s st pad front ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
Yb4 t st pad front.
Proof.
intros C(St&Pad&Bounds)Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A&B).
pose proof(Yap _ _ A(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as S.
pose proof(Yap _ _ B(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as P.
unfold Yb4;rewrite S,P;auto.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yz.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv(s:state 64 F):=mapped s/\Ya s(strlit "out")out/\Yo s hp/\
Yb4 s st pad front/\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcQ s t k).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[apply YcJ;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(YdU _ _ _ _ _ _ Run)as(v&u&_&Tail& ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya4 _ _ _ _ Run)as(u&A&B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(Ybn0 bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(YcX _ _ _ _ Run)as(v&_& ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M&O&H&S&W)Call;pose proof(YQ _ _ _ _ Call M)as Mt.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yh guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YdUY entry z hp val M H Hi Run)|split;[exact(YdUZ entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(YdUW entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yh guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YdUa {F}(s t:state 64 F)hp out st pad front ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(Yh guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaD(YFg(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u&Clear&Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i&z2&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ydq bloom_rows _ head z2 ret(fun a b w E=>YfQ bloom_rows eq_refl a b _ E)Both)as(v&Loop&Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yo head hp)by(change(Yo u hp);unfold Yo;rewrite G;exact H).
assert(Sh:Yb4 head st pad front)by(change(Yb4 u st pad front);unfold Yb4;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qag8.

Module Qag9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO QiY QaO Qay Qdb Qc5 Qa1.
Definition YdUb(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma YdUc:forallb(YaG YdUb YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdUd {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YdUb YJe a=true ->YdUb p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ YdUc _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YdUe {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YdUb p=true ->reached QG.entry_call s p u ->Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdUd YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdUd Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdUd YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End Qag9.

Module QagA.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO QiY Qag8 QaO Qay Qdb Qc5 Qa1 Qag9 Qab Qafw.
Theorem YdUf {F}(start s t:state 64 F)expr out hp frame:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->
Ya s(strlit "bloom")out ->Yo s hp ->w2n hp<=w2n Yz ->w2n out<=heapEnd ->
(forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp/\w2n a+8<=w2n out) ->
holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->
holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YdUe start s(discard "logs_bloom"[expr;loc "bloom"])M Base eq_refl At)as Scratch.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(YdU4 s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High&Low&Before);exact(YdUa entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End QagA.

Module QagB.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QmY Qb5 Qb0 QcS QSC Qao Qel Qc5 Qa1 Qak QN Qa2 QJ QU QPt.
Open Scope N_scope.
Import extra.
Import Qafn Qae Qaf QT Qaw QdZ.
Local Definition YdUg:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition YdUh:=match YdUg with Seq _ q=>q|_=>Skip end.
Local Definition YdUi:=List.nth 2 Y0V[].
Local Example actual_withdrawal_output:
withdrawal_root_allocation=YdTk "wroot" 32(Seq(YdTl YdUi)YdUh) /\
allcalls(strlit "build_mpt_indexed")YdUh=[].
Proof. split;reflexivity. Qed.

Theorem YdUj {F}(s caller:state 64 F)site args:
code s=Yi ->lreach withdrawal_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->
memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(YmY _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(YpX s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(YfB _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End QagB.

Module QagC.
Import Qaa.
Import Base Classical.
Import words.

Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QagA Qafn QagB Qa1 Qc5 QaO Qad Qaf QN QT QJ Qa2 Qao Qae QQ QG Qan Qaj QU Qab QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdUk {F}(start s caller:state 64 F)site args hp frame:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YA0 s ->
lreach YA0 s site caller ->YN site(strlit "build_mpt_indexed")args ->
Yo s hp ->w2n hp<=w2n Yz ->
(forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in Path,At.
destruct(YdTm s caller "bloom" 256 _ site args hp C Hp Bound Path Here)
as(u&Step&Rest&Out&Mem&H&Room&Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(YdTn u caller call withdrawal_root_allocation site args
ltac:(change(~In args[]);auto)Rest Here)as(z&Bloom&Next&To).
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Step))as A.
assert(B:reached QG.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(YdUf start u z expr hp(Yab hp(n2w 256))frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front&Old);repeat split;try assumption;lia. }
rewrite(YdUj z caller site args(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ A)Next)To Here);exact HeldZ.
Qed.
End QagC.

Module QagD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import QaNw QDP Qex Qbo QlJ QaP Qak Qdy QaXW QaXY Qfo Qam Qaw Qad QaNu QaM Qeu QfF Qaf Qac QlH QaXZ Q9b QaXa Qge.
Import ProtectedGlobal Qa3.
Import Qaa QaXb QaXc QJo.
 
Definition YdUl {F}(s:state 64 F)si pl frontier:=exists hp fp sp st pad,
YaL s hp fp sp/\YbI hp fp sp/\Yb4 s st pad frontier/\
w2n frontier<=w2n si/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\
w2n frontier<=w2n(pl+n2w 40)%w/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc8Z(memory s)pl 40.
Lemma YdUm {F}(s:state 64 F)si pl fr:YdUl s si pl fr ->Ycrx s si.
Proof. intros(hp&fp&sp&st&pad&H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F)si pl fr:Yy t=Yy s ->YdUl s si pl fr ->YdUl t si pl fr.
Proof.
intros Same(hp&fp&sp&st&pad&H).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory t=memory s)in Mem;change(globals t=globals s)in Gr.
exists hp,fp,sp,st,pad;unfold YaL,Yb4,Yc8Z in*;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition YdUn {F}(s:state 64 F)si:=exists pl fr,YdUl s si pl fr/\Q si pl.


Theorem YdUo {F}(s t:state 64 F)si pl fr ret:mapped s ->YdUl s si pl fr ->
evaluate(Yh guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->YdUl t si pl fr.
Proof.
intros M(hp&fp&sp&st&pad&P&O&Sc&Lo&Sr&Obj&PlLo&Pr&k&Bound&Count)Run.
assert(Init:Ycrg s s hp fp sp)by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(Ycro s s t hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&G&Cells).
assert(Keys:forall key,List.In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)
by(intros key K;exact(YbG key _(@Qa3.Ybx F key 14)_(YcsR key K)s t _(proj1 M)Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold Yb4;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.


End Explicit.
End QagD.

Module QagE.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhQ QaYy QaYi QaYz Qfx Qaz Qc1 QcB QaP QcD QaN9 Qac Qla QdY QaX3 Qp4 QcX QaX2 QaV4 QaX4 QdE QaYk QaXV Qbk Qfg QaYl Qge Qcq QaYm QagD.
Example allocation_after_state_init:
forallb(cut_entry Yd3 Y9y YMJ)(functions guestAst)=true/\
Ye7 Yd3 Y9y YMJ QG.entry_call=true/\
Ye7 Yd3 Y9y YMJ YpT=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(YaG Y9y YUQ)(functions guestAst)=true/\
excludes_site Y9y YUQ Yf0=true/\Y9y YpT=true/\
Y9y constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdUp f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition YdUq:=match YpT with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(YaG Y9y YdUp)(functions guestAst)=true/\
excludes_site Y9y YdUp YdUq=true/\YdUp(strlit "alloc")=true/\
YpT=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]YdUq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdUr:Y9y YpT=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
 
Lemma YdUs {F}(s u:state 64 F):code s=Yi ->reached YpT s YpT u ->u=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(a&t&Edge&Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table&Cont&Alloc&Shape).
pose proof YdUr as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(YaT _ _ Table _ _ _ _(Yfb _ _ _ _ C Edge)No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(YaT _ _ Table _ _ _ _(Yfb _ _ _ _ C Edge)Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma YdUt {F} p q(s u:state 64 F):
Y9y(Seq p q)=false ->excludes_site Y9y(fun _=>false)p=true ->
code s=Yi ->reached(Seq p q)s YpT u ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t YpT u.
Proof.
intros Off Ex C Visit;destruct(Ya2 _ _ _ _ Visit)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdUr as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(YaT Y9y(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub)as No;pose proof YdUr;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma YdUu {F} k e p(s u:state 64 F):
Y9y(Dec k One e p)=false ->reached(Dec k One e p)s YpT u ->
exists v,eval s e=Some v/\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)YpT u.
Proof.
intros Off Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdUr as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem YdUv {F}(s sys:state 64 F)pl arr n:
code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached Yem s YpT sys ->
exists h,reached Yem s YxJ h/\reached YxJ h YpT sys/\Ycpw h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycq1 in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(YdUt a b st sys eq_refl eq_refl C Path)as(s1&Skip&R1&P1)end;rewrite evaluate_eqn in Skip;injection Skip as<-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdUu k e b st sys eq_refl P1)as(v&Read&R2&P2)end.
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdUu k e b st sys eq_refl P2)as(v&ReadN&R3&P3)end.
destruct(Yg0 _ _ _ ReadN)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdUu k e b st sys eq_refl P3)as(v& [= <-] &R4&P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in*end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(YdUt a b st sys eq_refl eq_refl C P4)as(mid&Scan&R5&Suffix)end.
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycpz entry mid arr n Cap T Nn I Scan)as(Pos&Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(YdUt a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h&Final&R6&End)end;rewrite evaluate_eqn in Final;injection Final as<-.
exists mid;split;[rewrite checked_header_scan_shape;unfold Ycq1;eapply Yn;[exact R1|];eapply Yn;[exact R2|];eapply Yn;[exact R3|];eapply Yn;[exact R4|];eapply Yn;[exact R5|exact R6]|].
pose proof(Yf5 _(@Yg5 F)Y3h eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybk(strlit "si")Y3h eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YdUw input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YpT sys ->
exists h hdr si pl key bs arr n,YhA start si/\reached QG.entry_call start YxJ h/\
reached YxJ h YpT sys/\
Yo h hdr/\w2n hdr<=w2n Yz/\Ycz h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\
w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycxj(memory h)pl/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoA h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTC input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycps input ctxt s0 k st D Reach)
as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycxq input ctxt s0 k st D Reach)
as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(YdUv st sys pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)
as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yp6 st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yo in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycq0 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
 
Theorem YdUx input ctxt s0 k s si lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YpT s ->Ya s(strlit "si")si ->
lower<=clock s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists pl(hdr:word 64),YdUl s si pl YG/\YhA start si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YdUw input ctxt s0 k s D At)
as(h&hdr&si0&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof YdUr as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h YpT s)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)].
{ exfalso;pose proof(f_equal Y9y Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaT _ _(proj1 allocation_excluded)Yf0(set_locals ls(dec_clock h))YpT s(proj1 Mh) (proj1(proj2 allocation_excluded))Tail)as No;congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Yf0,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(AtE:reached QG.entry_call start Yf0 entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si0)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YxG start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(YcyI input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
 
change(reached(Seq panLang.Skip YpT)out YpT s)in Tail.
destruct(YdUt panLang.Skip YpT out s eq_refl eq_refl(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Tail)as(t&Skip&_&Self).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(YdUs out s(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Self)as ->.
assert(SiEq:si=si0)by(unfold Ya in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold Ya in Si;rewrite Si in SiS;injection SiS as<-;reflexivity).
subst si.
destruct(Ycs1 start out lower M(Yae _ _ _ D)Prior Saved At Cut)as(hp&fp&sp&P&O).
assert(Floor:YaJ(w2n hdr)(globals out))by(exact(YcqO entry fin(w2n hdr)ret(proj1 Mh)ltac:(exists hdr;split;[exact H|lia])Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z&Z&Lo&_);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as<-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,Yc8,Yc7;split;[exact P|split;[exact O|split;[exact(Ycs0 start out M(Yae _ _ _ D)At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End QagE.

Module QagF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import QaNw QDP Qex Qbo QlJ QaP Qak Qdy QaXW QaXY Qfo Qam Qaw Qad QaNu QaM Qeu QfF Qaf Qac QlH QaXZ Q9b QaXa Qge.
Import ProtectedGlobal Qa3.
Import Qaa QaXb QaXc QJo QagD Qht QdJ QaXw QaZ2.
 
Theorem YdUy {F} root(start s t:state 64 F)si pl fr ret(I:state 64 F ->Prop):
mapped start ->reached root start Yxh s ->I(Yl s) ->
(forall u,I(Yl u) ->YdUl u si pl fr) ->
Yxc root start I YcsN ->
evaluate(Yxh,s)=(Some(panSem.Return ret),t) ->YdUl t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route&Check).
destruct(YgF _ _ _ _ Route _ _ _ _ _ Site Run)as(u&last&Path&Reach&_&End).
pose proof(YcsQ root start I(proj1 M)Writers _ _ _ _ Path Site Check Count)as Inv.
destruct(Layout u Inv)as(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell).
destruct(YcsM u last hp fp sp st pad fr ret(path_mapped _ _ _ _ M Reach)P O Sc End)as(Ptr&Scratch&W).
destruct(Yrs _ _ _ _ _ Path _ _ End)as(z&Body&Mg);rewrite Run in Body;injection Body as<-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem YdUz {F}(start en t:state 64 F)ws si pl fr ret:
mapped start ->reached QG.entry_call start Yxh en ->FLOOKUP(globals en)Yhq=Some(ValWord ws) ->
YdUl en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->
evaluate(Yxh,en)=(Some(panSem.Return ret),t) ->YdUl t si pl fr.
Proof.
intros M Root Ws(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell)Above AbovePl Run.
pose proof(Ycug start en ws M Root Ws)as Words.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>YaL u hp fp sp/\Yb4 u st pad fr/\memory u si=panSem.Word pl/\ memory u(pl+n2w 40)%w=panSem.Word(n2w k)).
apply(YdUy Yxh en en t si pl fr ret I Men(reached_root _ _)ltac:(unfold I;auto 6));[| |exact Run].
- intros u(Ptr&Scratch&A&B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E(Ptr&Scratch&A&B).
assert(Keys:forall key,List.In key YcsJ ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qa3.Ybx key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YP _ _(proj1 Men)_ _ Reach)E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above)as W.
pose proof(Words f vs pc ls sh H L u v val Reach E(pl+n2w 40)%w AbovePl)as V.
unfold I,YaL,Yb4;change(globals(Yl v))with(globals v);change(memory(Yl v))with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import Qaj Qan QJ QagE QhQ QdE Qjp Qau Qde Qcn Qai Qah.
Definition YdV0 {F}(start:state 64 F)(si pl:word 64):=forall ws,Yo(YcC start)ws ->
w2n ws+640<=w2n si/\w2n ws+640<=w2n(pl+n2w 40)%w.


 




 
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
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import QaNw QDP Qex Qbo QlJ QaP Qak Qdy QaXW QaXY Qfo Qam Qaw Qad QaNu QaM Qeu QfF Qaf Qac QlH QaXZ Q9b QaXa Qge.
Import ProtectedGlobal Qa3.
Import Qaa QaXb QaXc QJo Qao Qax QaXD QcP QagD QagF QagE QaZ2 QdJ Qjp Qaj Qau Qan QJ Qah Qai Qck.
Lemma YdV1 {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b&u&_&Edge&Tail);pose proof(YAD _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
 
Definition YdV2 {F}(start:state 64 F)lower:=forall s si,
reached QG.entry_call start Yoo s ->lower<=clock s ->Ya s(strlit "si")si ->
exists hp fp sp pl,YaL s hp fp sp/\YbI hp fp sp/\w2n si+8<=w2n hp/\
memory s si=panSem.Word pl/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc8Z(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem YdV3 {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start YpT s ->lower<=clock s ->Ya s(strlit "si")si ->YdUn Q s si) ->
forall t si,reached QG.entry_call start Ys7 t ->lower<=clock t ->Ya t(strlit "si")si ->YdUn Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U&Slot&Check&Pure).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Site)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yl6 _ _ _ _ _ _ _ U Slot(proj1 Ms)Path)as Vars;pose proof(YdV1 _ _ _ _ _ Path)as Later.
destruct(Counts s si At ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Si))as(pl&front& (hp&fp&sp&st&pad&P&O&Scratch&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell) &Qp).
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl4[seq_second;binding_tail;seq_second;seq_second]Ycrw _ _ _ _ _ Ys7 s b U(proj1 Ms)Al)
as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAw _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YQ _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb4 b st pad front).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa3.Ybx(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa3.Ybx(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycrt b u(loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycrw Ycrv Ys7)by(exact(proj2(proj2 U))).
pose proof(YQ _ _ _ _ Hash Mb)as Mu.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yy t=Yy u)by(rewrite<-Mg;exact(Yf5 _ Ycrn _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold YaL,Yb4;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem YdV4 {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start YpT s ->lower<=clock s ->Ya s(strlit "si")si ->YdUn Q s si) ->
(forall si pl fr s en out ret,reached QG.entry_call start Ym4 s ->Ya s(strlit "si")si ->
reached YJK s Yxh en ->YdUl en si pl fr ->Q si pl ->
evaluate(Yxh,en)=(Some(panSem.Return ret),out) ->YdUl out si pl fr) ->
YdV2 start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry&U&Slot&Spine&Pure).
destruct(YeF _ _ _ _ start t Entry(proj1 M)At)as(s&Vs&q&z& [= <-] &Edge&_& ->).
assert(Check:evaluate(YJK,s)=(None,t))by(inversion Edge;subst;assumption);pose proof(YAD _ _ _ _ Edge)as Late1.
assert(Sis:Ya s(strlit "si")si)by(unfold Ya in*;rewrite(proj1(YxT _ _ _ _ Check))in Si;exact Si).
destruct(YeF _ _ _ _ start s U(proj1 M)Vs)as(b&V&Steps).
pose proof(path_mapped _ _ _ _ M V)as Mb.
pose proof(Yl6 _ _ _ _ _ _ _ U Slot(proj1 Mb)Steps)as Vars;pose proof(YdV1 _ _ _ _ _ Steps)as Late2.
destruct(YdV3 start M Counts b si V ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Sis))as(pl&fr&Pre&Qp).
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl4[seq_second;seq_second;seq_second] (Ykz "validate_header")_ _ _ _ _ Ym4 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdUo Q en mid si pl fr rv Mb Pre Run)as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ykz "validate_header")Ycrs Ym4)by(exact(proj2 U)).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf5 no_reads Yg5 _ Pure c last _(proj1 Mc)Prefix)).
assert(PreS:YdUl s si pl fr)by(exact(counted_same mid s si pl fr Same Post)).
destruct(YbC _ _ _ _ _ Check Logic.I)as(args&pc2&ps&sh&ret&out&Args2&L&Eval&_& ->).
assert(Clock:clock s<>0)by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn YJK)in Bad;cbn[evaluate_body YJK]in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs)as Ms.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn2 L)as ->.
assert(HeaderEntry:reached YJK s Yxh(set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with(rt:=sh);exists args;repeat split;eassumption]. }
apply Ycry;apply(YdUm _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.

Theorem YdV5 {F}(start pub:state 64 F)n:mapped start ->
reached QG.entry_call start YtC pub ->Ya pub(strlit "ntx")n ->
exists en si pl,reached QG.entry_call start YiK en/\clock pub<=clock en/\Ya en(strlit "si")si/\
memory en si=panSem.Word pl/\Yj en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(YeF _ _ _ _ _ _ block_array_path(proj1 M)Site)as(st&At&Tail).
pose proof(YdV1 _ _ _ _ _ Tail)as T0;destruct Tail as(q&after& [= <-] &Edge&Steps).
assert(Alloc:evaluate(Ytp,st)=(None,after))by(inversion Edge;subst;assumption).
pose proof(Yl6[seq_second;binding_tail;seq_second]Ycqr(Seq YpW Yr4)YtC(strlit "ntx")after pub(proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At)))Steps)as Slots.
rewrite(Yauj _ _ _ _ _ Alloc)in Slots.
destruct(YeF _ _ _ _ _ _(proj1 count_read_path) (proj1 M)At)as(en&Re&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
pose proof(YAD _ _ _ _ E1)as T1;pose proof(YAD _ _ _ _ E2)as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(pl& ->);destruct(YKK en(strlit "si")0 pl V)as(si&Si&Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(count& ->);destruct(YKK _(strlit "pl")40 count V)as(pl2&Pl&C)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as<-.
unfold Ya in N;rewrite Slots in N;cbn[locals set_var set_locals]in N;rewrite FLOOKUP_UPDATE in N;injection N as<-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold Yj in Object;rewrite(proj1 WORD_ADD_0)in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start YiK en ->
exists u,reached QG.entry_call start Yn5 u/\clock en<=clock u/\
globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Yf8 Ycr1 Ymj Ycr2 Decl Parents QG.entry_call start en YiK
(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
pose proof(YAD _ _ _ _ Edge)as T;apply bool_decide_spec in Name;subst f.
pose proof(YaT Ycr3(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycr4 p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem YdV6 {F}(start pub:state 64 F)n:mapped start ->
reached QG.entry_call start YtC pub ->Ya pub(strlit "ntx")n ->
exists s si,reached QG.entry_call start Yoo s/\clock pub<=clock s/\Ya s(strlit "si")si/\
forall hp fp sp previous,YaL s hp fp sp ->YbI hp fp sp ->
w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->Yj s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(YdV5 start pub n M Site N)as(en&si&pl&At&T0&Si&Obj&Count).
destruct(timed_execute_caller start en M At)as(c&Call&T1&_&Mc&_&SiC).
destruct execute_from_setup as(Q&U&Ch&Slot).
destruct(YeF _ _ _ _ start c Q(proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(YeF _ _ _ _ start c U(proj1 M)Z)as(s&Src&Steps).
pose proof(YdV1 _ _ _ _ _ Steps)as T2;pose proof(path_mapped _ _ _ _ M Src)as Ms.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 Ms)Steps))as(last&Run&Mg).
change(follows_route(seq_second::seq_second::Y2j)Yoo s Yy6 c)in Steps.
destruct Steps as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2j(Ykz "execute_block")Yaul Yy6)by(exact(proj2(proj2 U))).
pose proof(Yl6 _ _ _ _ _ _ _ U' Slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest)as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold Ya in*;rewrite SiC,Slots,(Yauj _ _ _ _ _ Alloc)in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(Ycr0 s last hp fp sp Ms P O Run)as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as<-;unfold Yj in*;rewrite<-(Rel _ Lp);exact Count.
Qed.

Lemma YdV7 {F}(start:state 64 F)lower:
mapped start ->YdV2 start lower ->forall u n,
reached QG.entry_call start YtC u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(YdV6 start u n M Site N)as(s&si&At&Late&Si&Transfer).
destruct(Count s si At ltac:(lia)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&k&Cap&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as<-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia).
change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia.
Qed.
Example validation_call_keeps_workspace':
keeps_key Yhq YJ7 YJK=true/\Ykz "validate_header" Ym4=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YdV8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YdV2 start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YdV4(YdV0 start)lower start M).
- intros s si At Cut Si.
destruct(YdUx input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl&hdr&Layout&Digit&Gap&PlHi).
exists pl,YG;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps&Mark).
destruct(YcyR start s Ym4 M(Yae _ _ _ D) (YGx _ _ D)Mark Vs)as(ws&Hw&Ws).
assert(Root:reached QG.entry_call start Yxh en)by(eapply Yn;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)Yhq=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _ workspace_table_checked YJK s Yxh en(proj1(path_mapped _ _ _ _ M Vs))Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove&PlAbove).
exact(YdUz start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
 
Theorem YdV9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall u n,reached QG.entry_call start YtC u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exact(YdV7 start lower M(YdV8 input ctxt s0 k lower D Prior Saved)).
Qed.
End QagG.

Module QagH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhu QaP.
Open Scope N_scope.

Import Classical.
Import string.
Import QaN QaP.
Definition bound_shape {F}(s:state 64 F)key sh:=
exists v,FLOOKUP(locals s)key=Some v/\ shape_of v=sh.
Definition YdVA key(accept:shape->bool)name actual known:=
if bool_decide(key=name:>mlstring)then accept actual else known.
Fixpoint shape_spine(mark:prog 64->bool)key(accept:shape->bool)known p:bool:=
if mark p then known else match p with
|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept(YdVA key accept k actual known)b
|Seq a b=>shape_spine mark key accept(known&&framed key a)b
|_=>false end.
Lemma YdVB {F} key sh accept k actual known(s t:state 64 F)v:
(forall sh',accept sh'=true ->sh'=sh) ->shape_of v=actual -> (known=true ->bound_shape s key sh) ->
YdVA key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold YdVA;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w&W&S);exists w;split;[|exact S].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem YdVC {F} mark target(u:state 64 F)p s key sh accept:
(forall sh',accept sh'=true ->sh'=sh) ->
caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true ->
(known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn[shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply YdVB;auto.
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K&Frame);destruct(Live K)as(v&V&S).
exists v;split;[rewrite(Ybk _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply YdVB;auto.
Qed.
End QagH.

Module QQD.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QUp QRJ Qgx Qbk QaT Qbl QbL Qbx QaM.
Definition YdVD(p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=Ynq f&&negb(bool_decide(f=strlit "process_transaction")).
Definition YdVE:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition YdVF(p:prog 64):=match p with
|Dec k sh e(Seq a(Seq b c))=>Some(k,sh,e,a,b,excludes_site YdVD outside_transaction c)
|_=>None end.
Definition YdVG:=Some(strlit "stable_lp",One,YdLA,YdVE,YdLG,true).
Example stable_element_paths:
forallb(cut_entry YdL7 YdVD(fun _=>true))(functions guestAst)=true/\
Ye7 YdL7 YdVD(fun _=>true)Yb0=true/\
Ye7 YdL7 YdVD(fun _=>true)YdLD=false/\
map YdVF(YeZ YdL7 Yb0)=[YdVG;YdVG] /\
forallb(YaG YdVD outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YdVH p:YdVF p=YdVG ->
exists rest,p=Dec(strlit "stable_lp")One YdLA(Seq YdVE(Seq YdLG rest)) /\
excludes_site YdVD outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold YdVG;intros E;injection E as -> -> -> -> ->Ex;eauto.
Qed.

Local Opaque Yb0 guestAst Yi.
End QQD.

Module QagI.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QQD QbD.
Inductive receipt_payload:=receipt_first|receipt_second|receipt_log_pointer.
Definition YdVI k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition YdVJ k:=match k with receipt_log_pointer=>One|_=>Comb[One;One]end.
Definition YdVK k(p:prog 64):=match k,p with
|receipt_first,Store _(RField 0(Var Local n))=>bool_decide(n=strlit "rc")
|receipt_second,Store _(RField 1(Var Local n))=>bool_decide(n=strlit "rc")
|receipt_log_pointer,Store(Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs")
|_,_=>false end.
Definition YdVL k(p:prog 64):=match p with Seq a b=>YdVK k a&&negb(YdVK k b)|_=>false end.
Definition YdVM k s:=match k,s with
|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma YdVN k sh:YdVM k sh=true ->sh=YdVJ k.
Proof. destruct k,sh;cbn[YdVM YdVJ];try discriminate;try reflexivity;
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,
YdL3(YdVK k)(YdVL k) /\
forallb(YaG(YdVL k)YxL)(functions guestAst)=true/\
checked_spine(YdVL k)YxL Yb0=true/\
shape_spine(YdVL k)(YdVI k)(YdVM k)false Yb0=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.

Theorem YdVO {F}(s u:state 64 F)k a e v:
code s=Yi ->reached Yb0 s(Store a e)u ->YdVK k(Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin&Closed&Check&Shape).
destruct(YdL4 _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YTQ _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdVC _ _ _ _ _ _ _ _(YdVN k)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdVL]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn[YdVK]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
all:cbn[YdVI]in Var;cbn[YdVJ]in Sh.
1,2:destruct(YH2 raw Sh)as(w&z& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
destruct(Ye9 raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End QagI.

Module QBL.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp.
Definition YPC high:exp 64:=Op asm.Add
([Yba(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++
(if high:bool then[Const(n2w 8)]else[])).
Definition YdVP:list(exp 64*exp 64):=
[(YPC false,RField 0(Var Local(strlit "rc")));
(YPC true,RField 1(Var Local(strlit "rc")));
(Var Local(strlit "slot"),panLang.Load One(YdLC(strlit "lp")));
(Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition YdVQ p:=YdKr p&&negb(YdLO p||YdL0 p||YdVD p).
Example remaining_stores_checked:
filter YdVQ(invariant_sites YJ9 Yb0) =
map(fun ae=>Store(fst ae)(snd ae))YdVP/\
filter YdVD(invariant_sites YJ9 Yb0)=[YdLD].
Proof. vm_compute;split;reflexivity. Qed.

Theorem YdVR {F}(s u:state 64 F)a e v:
code s=Yi ->reached Yb0 s(Store a e)u ->List.In(a,e)YdVP ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At[E|[E|[E|[E|[]]]]]V;injection E as<- <-.
- exact(YdVO s u receipt_first _ _ v C At eq_refl V).
- exact(YdVO s u receipt_second _ _ v C At eq_refl V).
- exact(Yg0 u _ v V).
- exact(YdVO s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End QBL.

Module QagJ.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QY6 QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAV QPs Qim QaAW Qad QaU Qaw.
Lemma YdVS {F}:@YRF(strlit "EvmErr")F(Yh guestFn_alloc).
Proof.
apply(YL5 _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite YMR in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbUb|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma YdVT {F}:@YRF(strlit "EvmErr")F(Yh guestFn_lst_push).
Proof.
apply(YL5 _(fun f=>(bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+rewrite Yew in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YdVS|discriminate L].
+rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t err _;exact(YbNb s t _ err).
- vm_compute;reflexivity.
Qed.

Lemma YdVU {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yh guestFn_lst_push,s)=(r,t) ->Yaf r ->
exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn[Yaf]in Flow;subst tag;exfalso;exact(YdVT s t err C E).
Qed.
End QagJ.

Module QQf.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp QaT QagJ QBL Qsx QaU.
Definition YHR(stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition YQE(stable:bool):N:=if stable then 72 else 40.
Definition YZO stable:list(exp 64):=[Yba(strlit "bo")(YQE stable);Const(n2w 8)].
Definition Y5O stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs")else panLang.Load One(YdLC(strlit "lp")).
Definition YdVV stable:=Store(Var Local(YHR stable))(Y5O stable).
Definition YdVW stable(p:prog 64):=if stable:bool then YdVK receipt_log_pointer p else
match p with Store(Var Local k)(panLang.Load One(Op asm.Add[Var Local name;_]))=>
bool_decide(k=strlit "slot") &&bool_decide(name=strlit "lp")|_=>false end.
Definition YdVX stable(p:prog 64):=match p with Seq a b=>YdVW stable a&&negb(YdVW stable b)|_=>false end.
Definition YdVY(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition YdVZ(p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition YdVa stable:=Some(YHR stable,One,strlit "lst_push",YZO stable).
Definition YdVb(p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings:
map YdVZ(filter YdVb(invariant_sites YJ9 Yb0))=
[YdVa false;YdVa true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,
YdL3(YdVW stable)(YdVX stable) /\
YdL3(YdVX stable)YdVY/\
map YdVZ(YeZ(YiZ(YdVX stable))Yb0)=
[YdVa stable;YdVa stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YdVc {F}(s:state 64 F)frame:=forall stable tail u l,
reached Yb0 s(DecCall(YHR stable)One(strlit "lst_push")(YZO stable)tail)u ->
eval u(Yba(strlit "bo")(YQE stable))=Some(ValWord l) ->YcMm u l(cells frame).

Lemma YdVd {F}stable(u:state 64 F)b ls rt:
code u=Yi ->QJ.entry_call u(strlit "lst_push")(YZO stable)b ls rt ->
exists l,eval u(Yba(strlit "bo")(YQE stable))=Some(ValWord l) /\ b=Yh guestFn_lst_push/\
set_locals ls(dec_clock u)=YLy u l.
Proof.
intros C(vs&A&L&_);cbn[YZO extra.OPT_MMAP]in A.
destruct(eval u(Yba(strlit "bo")(YQE stable)))as[val|]eqn:E;[|discriminate A].
destruct(Yg0 u _ _ E)as[l ->];injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exists l;repeat split.
Qed.

Lemma YdVe stable p:YdVZ p=YdVa stable ->
exists tail,p=DecCall(YHR stable)One(strlit "lst_push")(YZO stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.

Theorem YdVf {F}(s:state 64 F)frame p args:
code s=Yi ->YdVc s frame ->List.In p(invariant_sites YJ9 Yb0) ->
YN p(strlit "lst_push")args ->
YcE Yb0 s(fun st=>holds frame(memory st))p(strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:YdVb p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Member:List.In p(filter YdVb(invariant_sites YJ9 Yb0)))by(apply filter_In;auto).
pose proof(in_map YdVZ _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(YHR stable)One(strlit "lst_push")(YZO stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdVe;symmetry;exact E. }
destruct Site as(stable&tail& ->);destruct Here as(_& <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(YP _ _ C _ _ At)as Cu.
destruct(YdVd stable u b ls rt Cu Enter)as(l&Operand& -> &State).
destruct(YdVU(set_locals ls(dec_clock u))z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.

Theorem YdVg {F}stable(s u:state 64 F)frame dst:
code s=Yi ->YdVc s frame ->reached Yb0 s(YdVV stable)u ->
eval u(Var Local(YHR stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First&Second&Shapes).
assert(Mark:YdVW stable(YdVV stable)=true)by(destruct stable;reflexivity).
destruct(YdL4 _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdVX]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdVX stable(Seq(YdVV stable)q2)=true)by(cbn[YdVX];rewrite Mark,R;reflexivity).
destruct(YdL4 _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdVY]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YP _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct H as(vs&_&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(Yc5(YiZ(YdVX stable))_ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map YdVZ _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:YdVZ cmd=YdVa stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct(YdVd stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End QQf.

Module QagK.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbu Qah Qax QaAV QY6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition YdVh(p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false
|panLang.Break|panLang.Continue|Primitive _ _ _=>false
|_=>negb(avoids_exception tag(fun _=>false)p)end.
Hypothesis table_closed:forallb(YaG YdVh allowed)(functions guestAst)=true.
Local Lemma YdVi {F} (f:funname)(vs:list(panSem.v 64))b ls rt:
(fun _:funname=>false)f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YRF tag F b.
Proof. discriminate 1. Qed.
Lemma YdVj {F}(x:prog 64*state 64 F):
code(snd x)=Yi ->excludes_site YdVh allowed(fst x)=true ->
forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(YL9 _ _ _ _ Step)).
- exact(YP _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step)).
- exact(YC7 _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag(fun _=>false)p=true ->False).
{ intros Safe;exact(@YL5 tag(fun _=>false) (@YdVi)F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn[excludes_site YdVh]in Q;
rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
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
End QagK.

Module QR0.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp QBL QQf.
Definition YUX high:=RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End QR0.

Module QagL.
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
Import QaB QT QU Qbf QdI Qgv QQ Qaw QN QiZ Qad Qae Qbc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma YdVk {F}(s t:state 64 F)hp rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=Yab hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yz/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ YdH s t(w2n hp)56.
Proof.
intros M H Hi Run next;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&Args&Look&Alloc&Tail& ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 56)val(proj1 M)eq_refl Alloc)as(base&Ptr&Grow&Top& -> &Mem&G)end.
change(Yo s base)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in*.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(YaD copy(panLang.Return(Var Local(strlit "b")))b last rv eq_refl Tail)as(u&Write&Ret).
assert(Cb:code b=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:Ya b(strlit "b")hp)by(unfold b;apply YaS).
destruct(Qgv.copy_call_range b u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia)Write)as(Lu&Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YAF copy eq_refl b u _ Cb Write)).
assert(Ku:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold Ya in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as<- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s|+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End QagL.

Module QagM.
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
Import QaB QT QU Qbf QdI Qgv QQ Qaw QN QiZ Qad Qae Qbc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagL.
Definition YdVl {F}(s t:state 64 F)(floor next:word 64):=
globals t=globals s|+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma YdVm {F}(s t:state 64 F)hp rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=Yab hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yz/\YdVl s t hp next.
Proof.
intros M H Hi Run next;destruct(YdVk s t hp rv M H Hi Run)as(R&B&G&Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End QagM.

Module QagN.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YdVn {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YYx,s)=(None,t) ->
Ya t(strlit "a")hp/\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\YdVl s t hp(Yab hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(Yc1 s t(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc&ls&rt&rv&z& (vs&A&L&NZ) &Body&Frame&Bind).
assert(Fn:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdVm en z hp rv M H Hi Body)as(-> &Bound&G&W)end.
split;[unfold Ya;rewrite Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(Yl t)=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(Yl t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma YdVo {F} root(start b fin:state 64 F)hp rv:
mapped start ->reached root start Yd4W b ->Yo b hp ->w2n hp<=w2n Yz ->
evaluate(Yd4W,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start YwG mid/\
evaluate(YwG,mid)=(Some(panSem.Return rv),post) /\Yl fin=Yl post/\clock fin=clock post/\
YdVl b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\
memaddrs mid=memaddrs b/\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdVn b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached root start YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSh _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached root start YwG mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4Y st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVl b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End QagN.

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
Import QaB QT Qaag QagN QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Definition YdVp {F} root(start:state 64 F)body(P Q:state 64 F->Prop):=
forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition YdVq {F}(frame:heap_assertion)(s:state 64 F):=
holds frame(memory s) /\exists hp,Yo s hp/\owned_below frame hp/\w2n hp<=w2n Yz.
Lemma YdVr {F} root(start mid post:state 64 F)frame rv:
mapped start ->YdVp root start commit_body(YdVq frame) (fun s=>holds frame(memory s)) ->
reached root start YwG mid ->YdVq frame mid ->
evaluate(YwG,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Yc1 mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yai mid _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
change(holds frame(memory(Yl u)));rewrite Frame;exact Kept.
Qed.
Theorem YdVs {F} root(start:state 64 F)frame:
mapped start ->
YdVp root start lookup_body(fun s=>holds frame(memory s)) (YdVq frame) ->
YdVp root start commit_body(YdVq frame) (fun s=>holds frame(memory s)) ->
YdVp root start credit_body(fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YdVo _ start b fin hp rv M Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&_).
assert(Ready:YdVq frame mid).
{ split;[exact(YbBp frame hp(memory b)(memory mid)W Owned Live)|].
exists(Yab hp(n2w 56));split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(YdVr _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(Yl t)));rewrite End;change(holds frame(memory(Yl fin)));rewrite Finish;exact Kept.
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
Import QaB QT Qaag QU QagN QagO QZ QaK QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qdd Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Definition YdVt:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition YdVu:=match YdVt with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdVv:=match YdVu with Seq _ q=>q|_=>Skip end.
Definition YdVw:=match YdVv with Seq _ q=>q|_=>Skip end.

Lemma YdVx {F}(s t:state 64 F)hp off value frame:
mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->
holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
holds frame(memory t) /\globals t=globals s/\Ya t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(Ybj _ _ _ _ E)as(L&G).
split;[|split;[exact G|unfold Ya;rewrite L;exact A]].
apply(holds_local frame(memory s)(memory t));[|exact Live].
intros x Cell;refine(YrW s t _ _ _(w2n hp)M(Ybd _ _ _ _ A)_ E x _).
- rewrite Yq by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem YdVy {F} root(start:state 64 F)frame:
mapped start ->
YdVp root start(Yh guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->
YdVp root start(Yh guestFn_get_account) (fun s=>holds frame(memory s))(YdVq frame) ->
YdVp root start(Yh guestFn_modify_state_commit)(YdVq frame)(fun s=>holds frame(memory s)) ->
YdVp root start clear_body(fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "destroy_storage")args)YdVt s t rv eq_refl Run)as(u&Invoke&Tail).
destruct(Yc1 s u None(strlit "destroy_storage")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(Yl u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start YdVt u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&_).
assert(Fn2:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ AtU)Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YYx YdVv b fin rv eq_refl Rest)as(c&Copy&Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdVn b c hp Mb H Hi Copy)as(Ac&Range& (G&W)).
assert(Lc:holds frame(memory c))by(exact(YbBp frame hp(memory b)(memory c)W Owned Lz)).
assert(AtC:reached root start YdVv c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaD(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))YdVw c fin rv eq_refl Writes)as(d&Zero&More).
pose proof(w2n_lt(Yab hp(n2w 56)))as Limit.
destruct(YdVx c d hp 0 _ frame(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Owned Lc Zero)as(Ld&Gd&Ad).
assert(AtD:reached root start YdVw d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaD(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))YwG d fin rv eq_refl More)as(mid&Hash&After).
destruct(YdVx d mid hp 48 _ frame(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Owned Ld Hash)as(Lm&Gm&_).
assert(At:reached root start YwG mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:YdVq frame mid).
{ split;[exact Lm|];exists(Yab hp(n2w 56));split;[unfold Yo;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(Yl t)));rewrite End;exact(YdVr _ _ _ _ _ _ M Commit At Ready After).
Qed.
End QagP.

Module QOV.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp QBL QQf QagK QR0 QaU.
Definition YdVz:=map strlit["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition YdW0:=map strlit[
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
Definition YdW1(f:funname):=existsb(fun k=>bool_decide(f=k))YdW0.
Example checked_receipt_family:
forallb(YaG(YdVh(strlit "EvmErr"))YdW1)(functions guestAst)=true/\
forallb YdW1 YdVz=true.
Proof. vm_compute;split;reflexivity. Qed.
End QOV.

Module Qiz.
Import Base Classical.
Import panLang.
Import panSem.
Import QJ Qao QaN Qbr Q2N Qbl Qaa.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition YdW2(p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=
forall site u f args b ls rt,reached q t site u ->YN site f args ->
QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma YeU p(s:state 64 F)site u f args b ls rt:
reached p s site u ->YN site f args ->QJ.entry_call u f args b ls rt ->
reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma Y6E mark p(s:state 64 F):YdW2 p s(before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;
cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&_)];[contradiction|inversion Edge]].
all:try solve[eapply YeU;[exact At|exact Here|exact Enter]].
all:destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[YN]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all:first[
eapply Yn;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply Yn;[eapply reached_child;[constructor|apply seq_left_run]|eapply YeU;[exact Tail|exact Here|exact Enter]]
|eapply Yn;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply Yn;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply YeU;[exact Tail|exact Here|exact Enter]]
|eapply Yn;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End Qiz.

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
Import QbK QT QagO Qgh Qdo QaO QQ Qab Qaf Qac QaS Qfd Qeu QN Qxo Qam.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation get_body:=(Yh guestFn_get_account).
Definition after_optional:=match get_body with DecCall _ _ _ _ q=>q|_=>Skip end.
End QagQ.

Module QagR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCL QcU QcY Qdx Qeq.
Lemma scoped_sole_parent {F} root mark parent(wrapper u:state 64 F)q:
YpH mark parent ->excludes_site(YhU mark(YiZ mark))(fun _=>true)root=true ->
mark root=false ->collect_sites(YiZ mark)root=[] ->code wrapper=Yi ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf8 mark _ _ D P root wrapper u q C Good Off At Mark)
as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc5 _ _ _ _ _ C Visit Here)as I.
unfold YeZ in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN2(YiZ mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YdW3 {F} root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=YcwY name n seq in
YpH mark seq ->YpH seqmark bind ->
excludes_site(YhU mark(YiZ mark))(fun _=>true)root=true ->
excludes_site(YhU seqmark(YiZ seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->
collect_sites(YiZ mark)root=[] ->collect_sites(YiZ seqmark)root=[] ->YCI root=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->YjA(Yks floor)wrapper ->
reached root wrapper call caller ->
exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yo9 allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,YcwY in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdT st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Import Qko QaeK.
End QagR.

Module QEb.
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
Import QT QN QJ Qaf Qao Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ Qbv QU QaO QgV QaT QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC5 QagR Qko Qj2 Qah QdN Qdx QcY QcG.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition YdW4 f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(YaG YbpH YdW4)(functions guestAst)=true/\
excludes_site YbpH YdW4 query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdW5 {F}(s:state 64 F)(base:word 64):=w2n YG<=w2n base/\
Yb4 s Yc8 Yc7 YG.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->
keeps_key k YSE Ybf=true/\keeps_key k YSE Yb0=true/\YbKl k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem YdW6 {F}(start wrapper ret:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybf wrapper ->
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->YdW5 ret base.
Proof.
intros M B Enter Run;pose proof(YP _ _(proj1 M)_ _ Enter)as C.
destruct(YAJ _ _ _ C Run)as(out&V&Hp&_);unfold ValWord in V;injection V as<-.
destruct(YdKB start wrapper base M B Enter Hp)as(Floor&Layout).
destruct(Layout _ _(reached_root _ _))as(St&Pad&Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G&_&T);exact(Yap _ _ T(Ybf,wrapper)C G _ _ Run). }
split;[exact Floor|unfold Yb4;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.


Lemma YdW7 p:hash_site p=true ->p=YJN.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F&A) &N) &H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End QEb.

Module QagS.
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
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN Qbv QU Qbc QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QDs QOV QAV Qbv Qko Qjb Qah ProtectedGlobal QcY QcG Qdx Qe0 Qam.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).




Example lookup_nibble_arguments:
forallb(YaG YboQ YdW1)(functions guestAst)=true/\
excludes_site YboQ YdW1 query=true/\keeps_key YaH YsP Yb0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QagS.

Module Qwn.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN Qbr QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YAY {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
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
Import QfW.
End Qwn.

Module QPL.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD.
Definition YdW8:=match Yh guestFn_lst_push with
|Dec _ _ _(Dec _ _ _(Seq(If _ yes _)_))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.

Theorem YdW9 {F}(s t:state 64 F)l hp count:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*count<dimword 64 ->
Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w count) ->
Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->
evaluate(YdW8,s)=(None,t) ->
Yj t l 0=panSem.Word hp/\Yj t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdW8 Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>
assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);
destruct(YcUj s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u&Copy&Stores);destruct(split_normal _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w 8) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>
assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp(8*count) (proj1 Mb)Np Len ltac:(change(w2n(Yab hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Copy)as(Loc&Keep)
end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbH u v _(Var Local(strlit "np"))_ hp(Ybd u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybj _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(YbH _ _ _ _ _ _(Ybd v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yj;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yj;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcQ;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybj _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QPL.

Module QagT.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB.
Theorem YdWA {F}(s t:state 64 F)l hp count rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*count<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->
Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w/\Yj t l 0=panSem.Word hp/\Yj t l 8=panSem.Word(n2w(count+1)) /\Yj t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w 8:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsZ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsZ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YdW9 entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH _ _ _ _ _ _(Ybd g _ l(n2w 8)Lg) (Ybd g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybj _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yj u l 0=panSem.Word hp).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsZ u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.

Theorem YdWB {F}(s t:state 64 F)l hp count rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*count<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->
Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w/\w2n hp+16*count<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(YdWA s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr&_&_&_&Span&Keep);auto.
Qed.
End QagT.

Module QNL.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QagT QaO.
Definition YdWC(l hp:word 64)(count:N):footprint:=fun a=>
(exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/
(w2n hp<w2n a+8/\w2n a<w2n hp+8*(count+1)).
Definition YdWD(l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma YdWE {F}(s:state 64 F)l data hp count cap P:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*cap<dimword 64 ->count<=cap ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w cap) ->
(count<cap ->Yij P(YdWD l data(n2w count))) ->
(count=cap ->w2n hp+16*count<=w2n Yz ->Yij P(YdWC l hp count)) ->
YcMm s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=YLy s l)in*.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMk en z l data(n2w count) (n2w cap) (n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &_&Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(YdWB en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> &Span&Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yz);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End QNL.

Module Qf0.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QagT QNL QaO.
Definition Yfa {F}(s:state 64 F)l data count cap:=
Yj s l 0=panSem.Word data/\Yj s l 8=panSem.Word(n2w count) /\Yj s l 16=panSem.Word(n2w cap).
Theorem YdWF {F}(s t:state 64 F)l data hp count cap rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*cap<dimword 64 ->count<=cap ->
Yfa s l data count cap ->
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
rv=ValWord(base+n2w count*n2w 8)%w/\Yfa t l base(count+1)capacity/\
(spare=false ->w2n hp+16*cap<=w2n Yz).
Proof.
intros M Hp Limit Size Fit(Base&N&Cap)Run;cbn zeta;set(en:=YLy s l)in*.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMk en t l data(n2w count)(n2w cap)(n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &Count&Keep).
split;[reflexivity|split;[|discriminate]];unfold Yfa;rewrite<-word_add_n2w;split;[|split;[exact Count|]];
unfold Yj;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(YdWA en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> &B&C&K&Span&_).
unfold Yfa;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qf0.

Module Qtv.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp QBL QQf QR0 QNL Qf0 Qsx.
Definition YdWG(out base:word 64)bytes:=
(w2n base+bytes<=w2n out \/w2n out+96<=w2n base) /\w2n base+bytes<=w2n Yz.








Example push_excludes_heap_writers:forallb(YaG YdVY QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qtv.

Module QagU.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf.
Definition YdWH:=outside_names(map strlit
["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:
forallb(cut_entry Yd3 YbiK YdWH)(functions guestAst)=true/\
Ye7 Yd3 YbiK YdWH QG.entry_call=true/\
Ye7 Yd3 YbiK YdWH Ybf=false/\
keeps_key sk_key Ydj Ybf=true/\ keeps_key sk_key Ydj Yb0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y8J {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start Ybf en ->
exists st,reached QG.entry_call start Yem st/\reached Yem st Ybf en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed&Init&Bad&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End QagU.

Module QagV.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Definition YdWI(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "htab_set")
|DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get")
|_=>false end.
End QagV.

Module QagW.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import QU QdU QdR QqY Qa0 QcX QN QT Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdWJ:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition YdWK:=panLang.RStruct[YdWJ;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdWL:=panLang.RStruct[loc "start";loc "w"].
Lemma YdWM {F} g val(s t:state 64 F)buf w ret:
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "w")w ->
evaluate(Seq(If g(Seq(StoreByte YdWJ val)(panLang.Return YdWK))Skip)
(panLang.Return YdWL),s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/
ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(YtR _ _ _ _ Run)as R.
cbn[YdWL eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as<-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb90 _ _ _ _ _ _ Body)as(u&Put&R).
pose proof(YtR _ _ _ _ R)as E;pose proof(Yb91 _ _ _ _ Put)as L.
left;cbn[YdWK YdWJ eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
- destruct(Ya4 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;
destruct(eval u YdWK);[destruct(_<=?_)|];discriminate Bad.
Qed.

Import Parameters.
Definition YdWN(buf:word 64)(yes no:exp 64)ret:Prop:=
yes=YdWK ->no=YdWL ->64<=w2n buf ->
exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd/\
ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End QagW.

Module QagX.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Definition YdWO:=While(Cmp asm.Less(loc "i")(loc "n"))YdUC.
Definition YdWP {F}(s t:state 64 F)base:=mapped t/\exists next,Ya t(strlit "q")next/\
base<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t base.
Theorem YdWQ {F}(s t:state 64 F)q:
mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdWO,s)=(None,t) ->YdWP s t(w2n q).
Proof.
intros M Q Fit;apply(Ybn0(fun u=>YdWP s u(w2n q))_ YdUC).
- reflexivity.
- intros;assumption.
- intros u v(Mu&p&P&Bound&G&Old)Run.
destruct(YdUP u v p Mu P(proj2 Bound)Run)as(next&N&Range&Gv&Mem).
split;[exact(YQ _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition YdWR:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem YdWS {F}(s t:state 64 F)dst ret:
mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->
evaluate(Yh guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size/\w2n dst+size<=heapEnd+49/\ret=ValWord(n2w size) /\globals t=globals s/\older_words s t(w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q&z2&Read&Run3& ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybd _ _ _ _ Du)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&_&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YdWO YdWR,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(Ydq YdWO YdWR head z3 ret(fun a b w E=>YfQ YdWO eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yq;lia).
destruct(YdWQ head v base M Q ltac:(lia)Loop)as(Mv&endp&E&Bound&Gv&Mem).
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybk(strlit "dst")YdWO eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&R& ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU8 entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> &G&W).
set(size:=Ykr(n2w payload)+payload)in*.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlZ _ _ _ _ _ Result R)as(-> & ->).
pose proof(YbH5(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End QagX.

Module QagY.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak QagX QdR QqY.
Definition YdWT:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma YdWU {F} g val yes no(s t:state 64 F)buf ret:
Ya s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte YdWT val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\older_words s t(w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb90 _ _ _ _ _ _ Body)as(u&Put&R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YdWT=Some(ValWord buf))by(unfold YdWT;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YEE _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_&Gl&W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(Ya4 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition YdWV:=YMX(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition YdWW:=YMX(strlit "encode_logs")[loc "p";loc "logs"].
Lemma YdWX {F}(s t:state 64 F)p:
mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(YdWW,s)=(None,t) ->
exists size,Ya t(strlit "w")(n2w size) /\1<=size/\w2n p+size<=heapEnd+49/\globals t=globals s/\older_words s t(w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdWS entry z p val M D Fit Run)as(k&Lo&End& -> &G&W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QagY.

Module QagZ.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak QagX QdR QqY QagY.
Definition YdWY(g yes no:exp 64):prog 64:=
Seq YdWV(Seq(YdUJ "p" "p")(Seq YdWW(Seq(YdUJ "p" "p")
(Seq(YdUL "start" "p")(Seq(If g(Seq(StoreByte YdWT(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem YdWZ {F}(s t:state 64 F)buf p g yes no ret:
mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(YdWY g yes no,s)=(Some(panSem.Return ret),t) ->
YdWN buf yes no ret/\
(globals t=globals s/\older_words s t(w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaD YdWV _ _ _ _ eq_refl Run)as(a&Bloom&Rest).
destruct(YaD(YdUJ "p" "p")_ _ _ _ eq_refl Rest)as(b&Inc&Tail).
destruct(YdUA s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n&Wa&N&End&Ga&A&La).
unfold YbHD in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YdUK "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in*.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yq;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaD YdWW _ _ _ _ eq_refl Tail)as(c&Logs&Rest2).
destruct(YaD(YdUJ "p" "p")_ _ _ _ eq_refl Rest2)as(d&Inc2&Tail2).
assert(Ma:mapped a)by exact(YQ _ _ _ _ Bloom M).
destruct(YdWX b c pb Ma B ltac:(lia)Logs)as(k&Wc&K&Bound&Gc&C&Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdUK "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in*.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yq;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
destruct(YaD(YdUL "start" "p")_ _ _ _ eq_refl Tail2)as(e&Compact&Tag).
destruct(YdU9 d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YQ _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
split.
{ intros -> ->Floor.
destruct(YdWM g(loc "tx_type")e t buf(n2w h)ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists(buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(YdWU _ _ _ _ e t buf ret Se Tag)as(Gt&W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End QagZ.

Module Qaga.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.
Definition YdWa:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition YdWb g y no:=DecCall(strlit "bloom")One(strlit "alloc")[Const(n2w 256)]
(Seq YdWa(YdWY g y no)).
Lemma YdWc {F}(s t:state 64 F)hp buf p st pad front g y no ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(YdWb g y no,s)=(Some(panSem.Return ret),t) ->
YdWN buf y no ret/\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(YccZ s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b&fin&Mb&L&Mem&Hb&Room&Top&Body&Last&_&G).
destruct(YaD YdWa _ _ _ _ eq_refl Body)as(u&Call&Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:Yb4 b st pad front)by(unfold Yb4 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Call Mb).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Bloom&_& ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
destruct(YdWZ _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result&_&W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(YdUa entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End Qaga.

Module Qagb.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY.
Definition YdWd n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition YdWe g:=If g(YdWd 1)(YdWd 128).
Lemma YdWf {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->
evaluate(YdWe g,s)=(None,t) ->
locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdWd n,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p)).
{ intros n E;destruct(Ya4 _ _ _ _ E)as(u&Put&SetW);destruct(YcX _ _ _ _ SetW)as(v& [= <-] & ->).
destruct(YEE(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L&G&W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn[YdWe evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma YdWg {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(YdWe guard)(Seq(YdUJ "p" "p")
(Seq(YMX(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(YdUJ "p" "p")(YdWb g yes no)))).
Theorem YdWh {F}(s t:state 64 F)buf hp st pad front guard g yes no ret:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
YdWN buf yes no ret/\
(forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Ydq(YdWe guard)_ _ _ _(fun a b w E=>YfQ(YdWe guard)eq_refl a b _ E)Run)as(u&Status&Tail).
destruct(YaD(YdUJ "p" "p")_ _ _ _ eq_refl Tail)as(v&Advance&Tail2).
destruct(YdWf s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUK "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaD(YMX(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x&Word&Tail3).
destruct(YaD(YdUJ "p" "p")_ _ _ _ eq_refl Tail3)as(y&Inc&Scope).
assert(Both:evaluate(YYR(loc "cumulative_gas"),v)=(None,y))by(exact(YdWg _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEJ v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybk(strlit "start")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb4 y st pad front)by(unfold Yb4;rewrite Gy';exact S).
destruct(YdWc y t hp buf _ st pad front g yes no ret(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qagb.

Module QT6.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY Qagb Qbg QsP.
Definition YdWi:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition YdWj k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition YdWk:=panLang.RStruct[YdWT;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdWl:=panLang.RStruct[loc "start";loc "w"].
Theorem YdWm {F}(s t:state 64 F)hp st pad front ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
YdWN hp YdWk YdWl ret/\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&_&Look&Bound&Alloc& ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b YdWi=Some(ValWord w)).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Alloc)as(vs' &pc' &ls' &sh' &val' &mid' &last' &A&_).
change(OPT_MMAP(eval b)[YdWi]=Some vs')in A;cbn[OPT_MMAP]in A;destruct(eval b YdWi)as[x|]eqn:E;[|discriminate A].
destruct(YbCg b YdWi x eq_refl E)as(w& ->);exists w;reflexivity. }
destruct Size as(size&Sz).
destruct(YccZ b last(strlit "buf")YdWi _(w2n size)hp ret Mb Hb Fit(w2n_lt size)ltac:(rewrite n2w_w2n;exact Sz)Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&_&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb4 c st pad front)by(unfold Yb4 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start&z&Read&Run1& ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybd _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Read&Run2& ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybd _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w&z2&_&Fields& ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YdWj "succeeded")(YdWj "tx_type")YdWk YdWl,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(YdWh head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia)Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem YdWn {F}(s t:state 64 F)hp st pad front ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(YdWm s t hp st pad front ret M H Fit S Run)).
Qed.
End QT6.

Module Qagc.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.
Definition YdWo(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(YaG YdWo QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End Qagc.

Module Q2X.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf Qaa Qck Qiz Qko QaO Qax.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition YdWp(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global k;Const n]);_]_) =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16)
|_=>false end.
Definition YdWq f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:
forallb(YqF YdWp YdWq)(functions guestAst)=true/\
forallb(YaG(YhU YdWp(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YdWp query=true/\excludes_site(YhU YdWp(fun _=>false))(fun _=>true)Yb0=true/\
YdWp Yb0=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdWr {F}(start caller en:state 64 F):
code start=Yi ->reached QG.entry_call start Yeu caller ->
reached Yb0 caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YP _ _ C _ _ Root)as Cc.
destruct(Yf8 YdWp(fun _=>false)YdWq Decl Parents Yb0 caller en query Cc Good Off At Mark)
as(p&u&Visit&_& [Bad|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate Bad|].
exact(Yn _ _ _ _ _ _ Root(Y6E YIW Yeu caller p u f args query ls rt Visit Here Enter)).
Qed.
End Q2X.

Module Qagd.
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
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN Qbv QU Qbc QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qae QC3 QbI QC8 QxK Qai QbH Qyp Qva QfW Qu9 QDV Q2X Qwn QagR Qko Qch Qa7 Qav QAV Q64 QaN Qbr Qcz Qab Qdx QcY Qeq QaeK QcU.
Lemma YdWs {F}(s:state 64 F)args b ls rt dst:
code s=Yi ->Ya s(strlit "a")dst ->YN YvO(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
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
End Qagd.

Module Qage.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qbw QdP Qag Qao.
Section LeafPrefix.
Variables(leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else if mark p&&leaf_mark p then true else match p with
|Dec _ _ _ b=>leaf_prefix_check b
|Seq a b=>leaf_prefix_check a&&leaf_prefix_check b&&(excludes_site mark allow b||YeR leaf callee a)
|If _ a b=>leaf_prefix_check a&&leaf_prefix_check b
|DecCall _ _ f _ b=>allow f&&callee f&&leaf_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->YdW root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcE root start P p f args.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall(s u:state 64 F)q,~child_run p s q u.
Theorem YdWt p:leaf_prefix_check p=true ->forall s q t,code s=Yi ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT mark allow closed _ _ _ _ C Safe At);congruence];
try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end;
[apply andb_true_iff in Marked as(_&Childless);destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&_)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);
try discriminate Check;
destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;
pose proof(Yfb _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaT mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yyl root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Paid) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
+eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qage.

Module QzU.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qag Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO QagI Qagc QcS Qbg QvF QagK Qage Qbw QdP QAv QaG Qak Qgs QBL.
 
Definition YdWu(p:prog 64):=match p with panLang.Store _(RField i(Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0||N.eqb i 1)|_=>false end.
Definition YdWv f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48]
|_=>false end.
Definition YdWw p:=counter_store p||YdWu p||arithmetic_read_only YX5 p.
Definition YdWx f:=YX5 f||YSc f||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:
forallb(YaG YdWu YdWv)(functions guestAst)=true/\
leaf_prefix_check YdWu YdWu YdWv YdWw YdWx Yb0=true/\
YdWu(panLang.Store(YPC false)(YUX false))=true/\
YdWu(panLang.Store(YPC true)(YUX true))=true/\
keeps_key(strlit "bo")Ynq Yb0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdWy p:counter_store p=true ->exists n o args,
p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n[0;8;16;48].
Proof.
unfold counter_store;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n&In&Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:YdWo(Yh guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:YbiZ(Yh guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdWz {G}(u:state 64 G)args ls rt err v:code u=Yi ->
QJ.entry_call u(strlit "encode_receipt")args(Yh guestFn_encode_receipt)ls rt ->
evaluate(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed&Roots).
assert(Member:YdW1(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(Yeq _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(YdVj _ _ Closed(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))Cu Good err v E).
Qed.
Lemma YdX0 {G}(s u:state 64 G)a e v:code s=Yi ->reached Yb0 s(panLang.Store a e)u ->
YdWu(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn[YdWu]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(YdVO s u receipt_first _ _ v C At eq_refl V).
- exact(YdVO s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:YjA(Yks(w2n out+96))s.
Hypothesis Sponge:YdW5 s out.
Hypothesis Front:w2n YG<=w2n bo.
Lemma YdX1 p:counter_store p=true ->YdW Yb0 s field_word p.
Proof.
intros K u r v At Live W _.
destruct(YdWy p K)as(n&o0&l0& -> &In).
assert(Small:n<=48)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold field_word in*;rewrite<-Live.
pose proof(Ydx u(strlit "bo")bo n Name)as A;unfold Yfn in A.
set(e:=Op o0 l0:exp 64)in*.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yw9 u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbH _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
Qed.

Lemma YdX2(x y:state 64 F):Yy y=Yy x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma YdX3 a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out/\w2n YG<=w2n a.
Proof. intros ->;rewrite Yq by lia;lia. Qed.
Lemma YdX4 p args:YN p(strlit "lst_new")args ->YcE Yb0 s field_word p(strlit "lst_new")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb0 s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yo9 _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re list_entry_marked)as(hp&Heap&Low&Limit).
unfold field_word in*;rewrite(YdKw en v hp r(bo+n2w 32)%w(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(YdX3 _ eq_refl);lia)E).
exact Live.
Qed.
Lemma YdX5 en:reached Yb0 s(Yh guestFn_encode_receipt)en ->
FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge(strlit "keccak_st")ltac:(cbn;auto))as(_&Q&T)|destruct(fixed_receipt_sponge(strlit "keccak_pad")ltac:(cbn;auto))as(_&Q&T)];exact(proj2(Yak _ _ T _ s _ en(proj1 M)Q Re)).
Qed.
Lemma YdX6 en:reached Yb0 s(Yh guestFn_encode_receipt)en ->
Yb4 s Yc8 Yc7 YG ->
Yb4 en Yc8 Yc7 YG.
Proof.
intros Re(S&P&Rest);destruct(YdX5 en Re)as(K1&K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma YdX7 en:reached Yb0 s(Yh guestFn_encode_receipt)en ->
exists hp,Yo en hp/\w2n out+96<=w2n hp/\w2n hp<=w2n Yz.
Proof.
intros Re;destruct(Yo9 YdWo Yb0 s en(Yh guestFn_encode_receipt)_ receipt_encoder_observed(proj1 M)receipt_heap_track Floor Re encoder_entry_marked)as(hp&H&Low&Hi).
exists hp;auto.
Qed.
Lemma YdX8 en v rv:reached Yb0 s(Yh guestFn_encode_receipt)en ->
evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(YdX7 en Re)as(hp&H&Low&Hi).
pose proof(YdX6 en Re(proj2 Sponge))as Actual.
destruct(YdX3 _ eq_refl)as(Top&Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(YdWn en v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E(bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in*;rewrite Same;exact Live.
Qed.
Lemma YdX9 p args:YN p(strlit "encode_receipt")args ->YcE Yb0 s field_word p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb0 s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YdX8 _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdWz u args ls rt err v Cu Enter E).
Qed.
Lemma YdXA p f args:YSc f=true ->YcE Yb0 s field_word p f args.
Proof.
intros Div;unfold YSc in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YP _ _(proj1 M)_ _ At)as Cu.
pose proof(Yeq YdKq YXe division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*.
unfold field_word in*;rewrite<-Live.
refine(YgR b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaT _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YdXB:
(forall p args,YN p(strlit "create_ether")args ->YcE Yb0 s field_word p(strlit "create_ether")args) ->
(forall p,YdWu p=true ->YdW Yb0 s field_word p) ->
forall high u,reached Yb0 s(panLang.Store(YPC high)(YUX high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed&Check&Low&High&_).
refine(YdWt YdWu YdWu YdWv YdWw YdWx Yb0 s field_word YdX2 _ _ Closed _ Yb0 Check s _ u(proj1 M) (reached_root _ _)Init At _).
- intros p Leaf;unfold YdWw in Leaf;destruct(counter_store p)eqn:K;[exact(YdX1 p K)|].
destruct(YdWu p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only YX5 p=true)in Leaf;cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(Ydk _ YdKp p Leaf w v r(YP _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(YdX2 w v Data Live).
- intros p f args Allow Here;unfold YdWx in Allow.
destruct(YX5 f)eqn:R.
{ intros w b ls rt r v Aw Live(vs&A&L&Tick)Ev Good.
pose proof(YP _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(YdKp f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(YdX2 _ v Data Live). }
destruct(YSc f)eqn:Dv;[exact(YdXA p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn[orb]in Allow;apply existsb_exists in Allow as(k&In&Ek);apply bool_decide_spec in Ek;subst f.
cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Create p args Here).
+exact(YdX4 p args Here).
+exact(YdX9 p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.

Definition YdXC:=forall a e w dst,reached Yb0 s(panLang.Store a e)w ->YdWu(panLang.Store a e)=true ->
field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma YdXD:YdXC ->forall p,YdWu p=true ->YdW Yb0 s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in*;rewrite<-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;injection E as _<-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity].
destruct(YdX0 s w e e0 val(proj1 M)At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbH _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem YdXE:
(forall p args,YN p(strlit "create_ether")args ->YcE Yb0 s field_word p(strlit "create_ether")args) ->
YdXC ->
forall high u,reached Yb0 s(panLang.Store(YPC high)(YUX high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(YdXB Create(YdXD Dest)). Qed.
End Field.
End QzU.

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
Import QN QT QU QaD Qaw QQ Qag QcD QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QfX Qbg Qag Qbw QAv QdP Qbq Qbu QbX QvF Qft Ql3 QaS QgS QcP QQw Qll QagH QbD QRJ QQD QagI QLm QcX Qak QUp QBL QQf QagK QR0 QaU QagP QagO Qiz QagQ QagU Qby Qagc QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN QU Qbc QaO QgV QC3 QbI QC8 QxK Qai QbH Qyp QfW Qu9 QDV Qwn Qa7 Qav Q64 QaN Qbr Qcz Qab Qeq QaeK QcU QaMl Qagd QEb QagS Q2X QagV QagR QaeI Qeu Qae Qva Qch QbE QzJ.
Import QDs QOV QAV Qbv Qko Qjb Qah ProtectedGlobal QcY QcG Qdx Qe0 Qam.
Import words alignment.
Import QT QN QJ Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ QU QaO QgV QbE QC5 QagR Qj2 Qdx QcY QcG QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby Qah QdI Qbc Qaf.
Import alist.
Import option.

Import QaB QT Qaag QagN QaO QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae QagS QEb Qagd QagU QagO QzU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Definition YdXF(frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a/\w2n a+8<=hi.










 


 
End Qagf.
