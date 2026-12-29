From Candidate Require Import ProofBatch0003 ProofBatch0007 ProofBatch0000 ProofBatch0036 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0012 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0037 ProofBatch0033 ProofBatch0013 ProofBatch0004 ProofBatch0001 ProofBatch0019 ProofBatch0020 ProofBatch0014 ProofBatch0046 ProofBatch0055 ProofBatch0018 ProofBatch0023 ProofBatch0022 ProofBatch0016 ProofBatch0024 ProofBatch0015 ProofBatch0054 ProofBatch0041 ProofBatch0057 ProofBatch0056 ProofBatch0047 ProofBatch0058 ProofBatch0043 ProofBatch0082 ProofBatch0062 ProofBatch0067 ProofBatch0008 ProofBatch0044 ProofBatch0028 ProofBatch0061 ProofBatch0059 ProofBatch0042 ProofBatch0066 ProofBatch0065 ProofBatch0053 ProofBatch0035 ProofBatch0052 ProofBatch0073 ProofBatch0077 ProofBatch0011 ProofBatch0072 ProofBatch0030 ProofBatch0063 ProofBatch0040 ProofBatch0078 ProofBatch0034 ProofBatch0081 ProofBatch0074 ProofBatch0010 ProofBatch0070 ProofBatch0071 ProofBatch0080 ProofBatch0051 ProofBatch0049 ProofBatch0038 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0076 ProofBatch0064 ProofBatch0060 ProofBatch0031 ProofBatch0032 ProofBatch0079.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE Observations SubmissionModel SourceAllocation.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.

Module QaiU.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import QaE Qne QbP QVC QbL Qbo.
Import Qeg QdN QdX.
Import QbQ Qaef QhS Qacn QcK QbA QoH Qet Qakh QBE Q35 QLI QcrP QaOz QaNR Qxp.
Lemma YiGw {F}(s t:state 64 F)ev rec:
YG ev ->Y7 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
expansion_memory s t ev ->Ya0 s ev rec ->Ya0 t ev rec.
Proof.
intros Fr(h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _)Keys(Heap & High) (Ev & Cur & Empty & Stack).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split;[unfold YD;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.
Theorem YhQk {F}(v out:state 64 F)ev rec amount val:
mapped v ->YG ev ->Y7 v ->
Yab v ev ->Ya v(strlit "expand_by")amount ->
w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64 ->
Ya0 v ev rec ->evaluate(YcX,v)=(Some(panSem.Return val),out) ->Ya0 out ev rec.
Proof.
intros Mv Ev Arena(fp & Fp & Floor & Length & Cap)Sz Safe Stack Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(YhF v out ev rec);[|exact Stack]. pose proof(YdfN v out _ Sz Expand)as E;change(Yx(Yl out)=Yx(Yl v));now rewrite E.
- pose proof Stack as(Active & _ & _ & _ & _ & _ & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
apply(YiGw v out ev rec Ev(expansion_arenas v out val Mv Arena Expand)).
+ intros key Key;exact(YbGr v out key val Key(proj1 Mv)Expand).
+ set(base:=Y8(memory v)ev 24)in *;set(len:=Y8(memory v)ev 32)in *;set(cap:=Y8(memory v)ev 40)in *.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybo).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
* exact(Yd5D v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia)Expand).
* exact(YdxP v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand).
+ exact Stack.
Qed.
End QaiU.

Module QaPX.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Qxl Qkp Q8K Qet Qakh Q7I.
Import Qab3 QaiU QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Section Handler.
Context {input:InputBlob} {ctxt:list(stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Ygw start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec:word 64.
Hypothesis Fr:YG ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>Yik x ev rec.




End Handler.
End QaPX.

Module QaDO.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import QPx Qd9 Qa3 Qjb QaoZ.
Import QaNo QsD QaPW QcL Qbj Qcy QaPX.
Definition Yu3:=Yh guestFn_op_mcopy.
Definition Yar3(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") &&
(match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end ||
match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end)
|_=>false end.
Lemma YdFX p:Yar3 p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold Yar3;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E & _) & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition YjDX:=Eval vm_compute in grow_preparation 16(source_callees Yu3).
Definition YeIM:=QbV.Ydv YjDX.


Example mcopy_scope:forallb(YaE Yar3 YeIM)(functions guestAst)=true /\
forallb(YaE(fun _=>false)YeIM)(functions guestAst)=true /\excludes_site(fun _=>false)YeIM Yu3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example mcopy_lookup:FLOOKUP Yi(strlit "op_mcopy")=Some([],(Yu3,One)).
Proof. vm_compute;reflexivity. Qed.
End QaDO.

Module QaGW.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import QPx Qd9 Qa3 Qjb QaoZ.
Import QaNo QsD QaPW QcL Qbj Qcy QaPX.
Import QaDO Qa2.

Definition YOk : prog 64 :=
(DecCall(strlit "mark")One(strlit "heap_mark") []
(DecCall(strlit "tmp")One(strlit "alloc") [(Var Local(strlit "n"))]
(Seq
(Call(Some(None, (None))) (strlit "memcpy") [(Var Local(strlit "tmp")); (Op asm.Add[(panLang.Load One(Op asm.Add[(Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (Var Local(strlit "s"))]); (Var Local(strlit "n"))])
(Seq
(Call(Some(None, (None))) (strlit "memcpy") [(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (Var Local(strlit "d"))]); (Var Local(strlit "tmp")); (Var Local(strlit "n"))])
(Call(Some(None, (None))) (strlit "heap_release") [(Var Local(strlit "mark"))]))))).
Definition YaW2(p:prog 64):=match p with
|DecCall name _ f[]_=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=YOk)
|_=>false end.
Lemma YcXJ p:YaW2 p=true ->p=YOk.
Proof. unfold YaW2;destruct p;try discriminate;match goal with |-context[match ?es with[]=>_ | _=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_ & E);now apply bool_decide_spec in E. Qed.
End QaGW.

Module Qagw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaV Qbr QCx.
Open Scope N_scope.
Local Opaque evaluate.

Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->post s ->post t.
Lemma YbXU f args(s t:state 64 F)r:
(forall b ls sh o u,QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->
Yaf o ->post u) ->
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YaU r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-];exact(same u(set_locals(locals s)u)eq_refl(Fn _ _ _ _ _ Enter B I)).
- injection E as <- <-;match goal with |-post ?endp=>exact(same u endp eq_refl(Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma Yec8 key sh f args tail(s t:state 64 F)r:
(forall b ls rt,QJ.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaU o ->post z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->post u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->YaU r ->post t.
Proof.
intros Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(Call b ls rt ltac:(exists vs;auto))as(Tail & Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as <- <-;match goal with |-post ?endp=>exact(same z endp eq_refl(Tail v u z o B Z Flow))end.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with |-post ?endp=>exact(same u endp eq_refl(Raised exn u B))end.
Qed.
End local_rules.
End Qagw.

Module Q4t.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QsU Qvn Qdq QiM Qdj Qih QQ QG QN QT Qaj Qau QJ Qad Qae.
Open Scope N_scope.
Definition Yedi(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma Yjck:
Yave Yedi=true /\Yedi Yrb=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yb1e input ctxt s0 k en t pl rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yho start pl ->reached QG.entry_call start Yrb en ->
evaluate(Yrb,en)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory en a.
Proof.
intros D start Dig At Run a Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Yjck as(Checked & Mark).
destruct(YaxG start en Yedi Yrb M(Yad _ _ _ D)
(YGk _ _ D)Checked Mark At)as(ws & Heap & Name & _).
apply(YbUI start en t ws rv M At Name Run).
exact(N.le_trans _ _ _(Dig ws Heap)Above).
Qed.
End Q4t.

Module Q7J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Lemma YdiY {F}(origin s t:state 64 F)ev rec a e r:
YG ev ->w2n rec+104<=w2n ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
Ydo origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->Ydo origin t ev rec.
Proof.
intros Fr Gap A Width((St & Bank & Rc) & Old)E;destruct St as(V & Cur & Empty & Stack).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YKr a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->Yj t ev i=Yj s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
assert(Watch:forall a,Yb8l ev rec a ->memory t a=memory s a).
{ intros a0[(i & L & ->)|Hi];apply Keep;[left|right];rewrite Off by lia;[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
split;[split;[|split]|].
- unfold Ya0,YD,Ybd in *;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold YD in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
exists ev,rec;unfold YD;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Fld:forall i,i<64 ->Yj t rec i=Yj s rec i)by(intros;apply Watch;left;eauto).
destruct Tag as[Root|Safe];[left;now rewrite Fld by lia|right].
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Fld by lia.
- intros a0 W;rewrite Watch by exact(proj1 W);exact(Old a0 W).
Qed.

Lemma YcIi {F} root(start origin:state 64 F)ev rec(leaf:prog 64->bool)fuel:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->
(forall p,leaf p=true ->YdX root start(fun x=>Ydo origin x ev rec)p) ->
forall p,YeM(fun q=>leaf q ||Yd9(effect_function YcE fuel)q)
(YDL(effect_function YcE fuel))p=true ->YdX root start(fun x=>Ydo origin x ev rec)p.
Proof.
intros M Fr Gap Special p Check.
set(P:=fun x=>Ydo origin x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YqN origin x y ev rec Eq)).
refine(YaHn root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r y At(L & Seen)Run Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YXv q x y ev rec fuel r Old Mx Fr(proj1 L)(proj1(proj2 L))(proj2(proj2 L))Run Flow)|].
intros a A;exact(eq_trans(YcbD q x y ev rec fuel r Old Mx Fr Gap L Run Flow a(proj1 A))(Seen a A)).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(YqN origin x z ev rec Eq L).
+ refine(Yoq root start P T YcE _ M fuel site f args Write Here).
intros q fn argv Eff Call x body ls rt r z At(L & Seen)Enter E Flow;split.
* exact(Ybri root start ev rec M Fr q fn argv Eff Call x body ls rt r z At L Enter E Flow).
* intros a W;exact(proj2(YdYT root start ev rec a(memory origin a)M Fr Gap(proj1 W)q fn argv Eff Call x body ls rt r z At(conj L(Seen a W))Enter E Flow)).
Qed.
Theorem YjlM {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ydo origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->YaU r ->Ydo origin t ev rec.
Proof.
intros M Fr Gap L Run Flow.
refine(YcIi _ s origin ev rec jump_dest_write 2 M Fr Gap _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
refine(YdiY origin x y ev rec _ _ res Fr Gap(Ydy x _ ev 0(proj1(proj1(proj1 Live))))_ Live E).
exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Q7J.

Module QRg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Theorem Yaj2 {F} conditional(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w(YED conditional))) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YED conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ydo s z ev rec).
{ intros z r Run Good;destruct(Yb10 conditional)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>Ydo s x ev rec)r Route Look eq_refl M
(fun x y=>YqN s x y ev rec));[|exact Run|exact Good].
intros u o Body Flow;apply(YjlM conditional s(set_locals FEMPTY(dec_clock en))u ev rec o M Fr Gap
(conj Live(fun _ _=>eq_refl))Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YED conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YbDN entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
End QRg.

Module Qyh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QRg Qsg Qjf.
Definition Ybbg {F}(s t:state 64 F)k:=YbM s t k \/
exists pc(b:word 8),eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
Ypr(w2n b)=false /\w2n b<>86 /\w2n b<>87.



Lemma Yj3 {F}(s:state 64 F)pc pc' (b b':word 8):
eval s(Ya7(strlit "ev")0)=Some pc ->eval s(Ya7(strlit "ev")0)=Some pc' ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->
eval(Ybj(Ya2 s)pc')Yan=Some(ValWord(w2w b')) ->w2n b=w2n b'.
Proof.
intros P P' B B';rewrite P in P';injection P' as <-;rewrite B in B'.
assert(E:(w2w b:word 64)=w2w b')by(unfold ValWord in B';congruence).
change(n2w(w2n b)=n2w(w2n b'):>word 64)in E;apply(f_equal w2n)in E.
rewrite !w2n_n2w,!N.mod_small in E by(pose proof(w2n_lt b);pose proof(w2n_lt b');change(dimword 8)with 256 in *;change(dimword 64)with 18446744073709551616;lia);exact E.
Qed.
Lemma YdCb {F}(s t:state 64 F)ev rec k:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YabV s t k ->Ybbg s t k \/Ydo s t ev rec.
Proof.
intros M Fr Gap L Run Work[Clean|(pc & b & Pc & Fetch & Bad)];[left;now left|].
destruct(N.eq_dec(w2n b)86)as[Plain|N86];[|destruct(N.eq_dec(w2n b)87)as[Cond|N87]].
3:{left;right;exists pc,b;auto. }
all:destruct(Ynt s t k(proj1 M)Run Work)as[Clean|(p & u & byte & j & P & B & Call & W & End & Cost)];[left;now left|].
all:right;pose proof(Yj3 s pc p b byte Pc P Fetch B)as Eq.
all:change(eval(Ybj(Ya2 s)p)Yan=Some(ValWord(n2w(w2n byte))))in B.
all:rewrite <-Eq in B;first[rewrite Plain in B;pose proof(Yaj2 false _ u ev rec B M Fr Gap L Call)as Live|
rewrite Cond in B;pose proof(Yaj2 true _ u ev rec B M Fr Gap L Call)as Live].
all:exact(YqN s u t ev rec(f_equal(@Yx F)End)Live).
Qed.
End Qyh.

Module Q6P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import Qyh Qbh QgS Q7J.
Lemma YET {F}(s t:state 64 F)ev:
YG ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
forall i,i<=232 ->Yj t ev i=Yj s ev i.
Proof. intros(Lo & Hi & _)Keep i H;apply Keep;rewrite Yq;[lia|change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia]. Qed.
Theorem Y4n {F}(origin s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
Ydo origin s ev rec ->Ydo origin t ev rec.
Proof.
intros Fr Gap G Keep(((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold YD in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
pose proof(YET s t ev Fr Keep)as Fields.
assert(R:forall i,i<64 ->Yj t rec i=Yj s rec i)by(intros;apply Keep;rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold YD;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Ye5o {F}(s t:state 64 F)ev:YG ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->spendable t ev=spendable s ev.
Proof. intros Fr Keep;unfold spendable,Qbh.Ybh;rewrite !(YET s t ev Fr Keep)by lia;reflexivity. Qed.
End Q6P.

Module QahI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Import Qag QcZ Qbq QeL QbQ QjP QbA Qi6.
Import Qbh QgS QhY Qek.
Lemma YeUB {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=64 \/i=192 ->YaTn ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply Ydg in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slots:forall i,i=64 \/i=192 ->Yj t ev i=Yj s ev i).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s). }
unfold spendable,Qbh.Ybh;now rewrite !Slots by auto.
Qed.
End QahI.

Module QUt.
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
Import Qeq Qrd QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import Qak QwK QhY Qap Qa7 QaE.
Local Opaque evaluate Yi.
Lemma YaGa {F}(s t:state 64 F)ev amount rv:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n amount=spendable s ev.
Proof.
intros M Fr Ev Amt Run.
destruct(Yj s ev 64)as[before]eqn:R.
assert(D:memaddrs s(ev+n2w 64)%w)by(apply(Yca _ _ _ M Fr);[lia|reflexivity]).
destruct(Y45 s t ev before amount rv Ev Amt(YeC _ ev _ _ Ev D R)Run)as(after & A & Used).
destruct(YI8 s t ev rv Ev Run)as(G & W).
assert(Keep:Yj t ev 192=Yj s ev 192).
{ apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qbh.Ybh;rewrite Keep,R;change(Yj t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma Yfob {F}(s t:state 64 F)ev rv:
YD s ev ->evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->
spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,Qbh.Ybh,Yj.
rewrite(proj1(YgCW s t ev rv Ev Run)).
rewrite(proj1(Ycvx s t ev rv 192 ltac:(vm_compute;reflexivity)ltac:(discriminate)Ev Run));reflexivity.
Qed.
End QUt.

Module QEi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y01)YOW=true.
Proof. vm_compute;reflexivity. Qed.
Import QBl QahI QUt QgS Qbh Qa7 QiY QeN Qj6 QwK.
Definition Yyp f:=existsb(fun k=>bool_decide(f=k))(map strlit["stack_push";"stack_pop";"pc_add"]).
Lemma YbKw {F} root(start:state 64 F)ev rec amount:
mapped start ->YG ev ->forall site f args,Yyp f=true ->YJ site f args ->
YcC root start(fun x=>Ya0 x ev rec /\spendable x ev=amount)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit(St & Bal)Enter Body Good.
apply existsb_exists in Check as(k & Member & Id);apply bool_decide_spec in Id;subst k.
assert(Effect:YcE f=true)by(destruct Member as[<-|[<-|[<-|[]]]];reflexivity).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Stz:Ya0 z ev rec).
{ exact(proj1(YCm root start x ev rec M Fr site f args Effect Here x p ls rt o z Visit
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Good)). }
split;[exact Stz|rewrite <-Bal].
set(en:=set_locals ls(dec_clock x))in Body;destruct St as(V & _ & _ & Stack).
destruct Member as[<-|[<-|[<-|[]]]].
- destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUB en z ev o Mx Fr V Stack Width Body Good).
- assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(YBw en ev 16 Mx Fr V ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp rv V Read Body)as(_ & _ & Keep).
unfold spendable,Qbh.Ybh,Yj;rewrite !Keep by(intro Eq;apply Ydg in Eq;try reflexivity;discriminate).
reflexivity.
+ pose proof(YNo en z tag ex(proj1 Mx)Body)as Eq.
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ exact(Yfob en z ev rv V Body).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_pc_add)eq_refl en z ex(proj1 Mx)Body).
Qed.
Theorem YbuX {F} stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function Yyp fuel)stmt=true ->mapped s ->YG ev ->
Ya0 s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
Ya0 t ev rec /\ spendable t ev=spendable s ev.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya0 x ev rec /\ spendable x ev=spendable s ev).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(St & Bal);split;[exact(YhF x y ev rec Eq St)|].
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(YtX stmt s P Transport _(Yoq stmt s P Transport Yyp _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live eq_refl)Run Flow).
exact(YbKw stmt s ev rec(spendable s ev)M Fr).
Qed.
End QEi.

Module QaiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qau Qaj Qdq QiM QpA Q6P Qjf Q7J QEi QgS Qbh.
Definition YefK(p:prog 64):=match p with
|DecCall mark _ f[] (DecCall tmp _ g[panLang.Const w]_)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32)
|_=>false end.
Example calldata_buffer_observed:Yave YefK=true /\YefK Yafn=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhT8 input ctxt s0 k s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yafn s ->evaluate(Yafn,s)=(r,t) ->Yaf r ->
exists u z:state 64 HostMemory.HostMemory,mapped u /\globals u=globals s /\(forall a,scratchStart<=w2n a ->memory u a=memory s a) /\
evaluate(Yacl,u)=(r,z) /\Yx t=Yx z.
Proof.
intros D start Site Run Good.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(YaxG start s YefK _ M0(Yad _ _ _ D)(YGk _ _ D)
(proj1 calldata_buffer_observed)(proj2 calldata_buffer_observed)Site)as(ws & _ & _ & hp & Hp & _ & Hi).
assert(Buf:exists(x last:state 64 HostMemory.HostMemory),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\
w2n hp+32<=w2n Yy /\evaluate(Ya2K,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlG s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlF s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)32 /\evaluate(Yacl,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlI x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlH x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
exists u,z;split;[exact Mu|split;[exact Gl|split;[|exact(conj Tail(eq_trans End Last))]]].
intros a High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia].
Qed.
End QaiV.

Module QPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y01)YOW=true.
Proof. vm_compute;reflexivity. Qed.
Import QBl QahI QUt QgS Qbh QiY QeN Qj6.
Import QEi Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Definition YeRF(q:prog 64):=match q with panLang.Return _=>true|_=>false end.
Lemma Ykai q:YeRF q=true ->exists a,q=panLang.Return a.
Proof. destruct q;cbn;intros H;try discriminate H;eauto. Qed.
Definition YfBJ fuel p:=match YdXu p with
|Some(exist _(f,(_,q))_)=>if YeRF q then match FLOOKUP Yi f with
|Some(_,(body,_))=>match Ya4k body with
|Some(exist _(w,tail)_)=>if Yd9(effect_function Yyp fuel)tail then Some w else None
|_=>None end|_=>None end else None|_=>None end.
Definition YcK6 fuel(b:word 8):=match YfR(w2w b:word 64)dispatcher with
|Some(_,Some p)=>YfBJ fuel p|_=>None end.

Lemma Yju1 {F} f arg pc ls sh rest(s t:state 64 F)rv:
code s=Yi ->lookup_code Yi f[ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq(panLang.Call(Some(None,None))f[panLang.Const arg])rest,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(panLang.Call(Some(None,None))f[panLang.Const arg],s)=(None,set_locals(locals s)u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return rv),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E |- *;cbn[evaluate_body extra.OPT_MMAP eval]in E |- *;
rewrite C in E |- *;cbn[option.OPTION_BIND]in E |- *;rewrite L in E |- *.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E |- *.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Lemma YchT {F} root(start:state 64 F)w tail(s t:state 64 F)ev rec rv:
(forall(x u:state 64 F)v,reached root start tail x ->mapped x ->YG ev ->Ya0 x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->reached root start(Yafq(strlit "charge_gas")w tail)s ->mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(Yafq(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intros Static At M Fr(V & Cur & Empty & Stack)Run.
destruct(Yju1 _ _ _ _ _ _ s t rv(proj1 M)(Yagr w)Run)as(v & x & Charge & Prefix & End).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
assert(Amt:Ya en(strlit "amount")w)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YaGa en x ev w v M Fr V Amt Charge)as Pay.
destruct(YI8 en x ev v V Charge)as(G & W).
set(paid:=set_locals(locals s)x)in End.
assert(Slots:forall i,In i[8;16;232] ->Yj paid ev i=Yj s ev i).
{ intros i In;apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
destruct In as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Placed:Ya0 paid ev rec).
{ change(globals paid=globals s)in G;unfold Ya0,YD,Ybd in *;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & sp & cap & fp & top & B & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;auto);rewrite G;auto. }
pose proof(Static paid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Prefix)) (YP _ en _ _ Charge M)Fr Placed End)as Eq.
rewrite Eq;exact Pay.
Qed.

Lemma YfBO {F} w tail(s t:state 64 F)ev rec rv:
(forall(x u:state 64 F)v,mapped x ->YG ev ->Ya0 x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(Yafq(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof. intros Pay;apply(YchT(Yafq(strlit "charge_gas")w tail)s w tail s t ev rec rv);[intros x u v _;apply Pay|apply reached_root]. Qed.

Lemma Yeg9 {F} fuel w tail(s t:state 64 F)ev rec rv:
Yd9(effect_function Yyp fuel)tail=true ->mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(Yafq(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intro Check;apply YfBO;intros x u v M Fr St E.
exact(proj2(YbuX tail x u ev rec fuel _ Check M Fr St E Logic.I)).
Qed.

Theorem YfBN {F} fuel b price w(s t:state 64 F)ev rec:
YcK6 fuel b=Some w ->mapped s ->YG ev ->Ya0 s ev rec ->
Ysm s t(opcode_returned b price) -> spendable t ev+w2n w=spendable s ev.
Proof.
intros Quote M Fr Stack(pc & z & rv & Pc & Fetch & Work & Run & End).
set(en:=YaY(Ybj(Ya2 s)pc)(w2w b))in Run.
unfold YcK6 in Quote;destruct(YfR _ _)as[[cost[p|]]|]eqn:R;try discriminate Quote.
destruct(YkK _ _ _ R en eq_refl)as(_ & Route & _);rewrite Route in Run.
unfold YfBJ in Quote;destruct(YdXu p)as[[[f[args q]]Shape]|];[|discriminate Quote].
destruct(YeRF q)eqn:RetQ;[|discriminate Quote].
destruct(Ykai _ RetQ)as(a & ->).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn;[|discriminate Quote].
destruct(Ya4k body)as[[[amount tail]Code]|];[|discriminate Quote].
destruct(Yd9 _ tail)eqn:Static;[injection Quote as ->|discriminate Quote].
rewrite Shape in Run;destruct(Yp5 _ _ _ _ _ _ Run)as(vs & body' & ls & sh' & v & u & Args & Look & Body & Ret).
assert(C:code en=Yi)by exact(proj1 M).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->;rewrite Code in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(Yeg9 fuel w tail entry u ev rec v Static M Fr Stack Body)as Pay.
cbn[snd]in Ret.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _ <-.
change(spendable(Yl t)ev+w2n w=spendable s ev);rewrite End;exact Pay.
Qed.
End QPL.

Module QahU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y01)YOW=true.
Proof. vm_compute;reflexivity. Qed.
Import QBl QahI QUt QgS Qbh QiY QeN Qj6.
Import QEi Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Lemma Yb6x {F} root(start:state 64 F)key sh tail(s t:state 64 F)ev rec rv:
reached root start(DecCall key sh(strlit "stack_pop")[]tail)s ->mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(DecCall key sh(strlit "stack_pop")[]tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\Ya0 x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
reached root start tail x /\evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros At M Fr(V & Cur & Empty & St)Run;destruct(binding_return_frame _ _ _ _ _ root start s t rv At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & _ & Pop & Site & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YEh Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(YBw en ev 16 M Fr V ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(YatR en mid ev(Some(panSem.Return val))M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
exists x,last;split;[exact(YP _ en _ _ Pop M)|split].
- unfold Ya0,YD,Ybd in *;change(globals x=globals s)in G;rewrite G;auto.
- assert(Same:spendable mid ev=spendable s ev).
{ unfold spendable,Qbh.Ybh,Yj;rewrite !Cells by(intro Eq;apply Ydg in Eq;try reflexivity;discriminate);reflexivity. }
split;[exact Same|split;[|exact(conj Site Body)]].
unfold YcP;repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;reflexivity.
Qed.
Lemma YeRY {F} key sh tail(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(DecCall key sh(strlit "stack_pop")[]tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\Ya0 x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros M Fr S Run;destruct(Yb6x _ s key sh tail s t ev rec rv(reached_root _ _)M Fr S Run)
as(x & z & Mx & St & B & A & _ & E);exists x,z;auto 7.
Qed.
Definition Yedm:=match Yh guestFn_op_blobhash with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example blobhash_suffix_neutral:Yd9(effect_function Yyp 3)Yedm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhLd {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(Yh guestFn_op_blobhash,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Stack Run.
change(evaluate(DecCall(strlit "iv")(Comb[One;One;One;One])(strlit "stack_pop")[] (Yafq(strlit "charge_gas")(n2w 3)Yedm),s)=(Some(panSem.Return rv),t))in Run.
destruct(YeRY _ _ _ s t ev rec rv M Fr Stack Run)as(x & z & Mx & Sx & Before & After & Rest).
rewrite <-Before,<-After;exact(Yeg9 3(n2w 3)Yedm x z ev rec rv blobhash_suffix_neutral Mx Fr Sx Rest).
Qed.

Theorem YdNl {F} f body(b:word 8)price(s t:state 64 F)fee ev rec:
routed_leaf(w2n b)=Some(YkV f) ->lookup_code Yi f(@nil(panSem.v 64))=Some(body,(FEMPTY,One)) ->
(forall(x u:state 64 F)rv,mapped x ->YG ev ->Ya0 x ev rec ->
evaluate(body,x)=(Some(panSem.Return rv),u) ->spendable u ev+fee<=spendable x ev) ->
mapped s ->YG ev ->Ya0 s ev rec ->Ysm s t(opcode_returned b price) ->
spendable t ev+fee<=spendable s ev.
Proof.
intros Route Fn Pay M Fr St(pc & z & rv & _ & _ & _ & Run & End).
set(en:=YaY(Ybj(Ya2 s)pc)(w2w b))in Run.
unfold routed_leaf in Route;destruct(YfR _ _)as[[cost[p|]]|]eqn:R;try discriminate Route;injection Route as ->.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Run.
destruct(Yakn f body en z rv(proj1 M)Fn Run)as(v & u & Body & Mem & G).
specialize(Pay(set_locals FEMPTY(dec_clock en))u v M Fr St Body);change(spendable(Yl t)ev+fee<=spendable s ev);rewrite End.
change(spendable z ev+fee<=spendable s ev);unfold spendable,Qbh.Ybh,Yj;rewrite Mem;exact Pay.
Qed.

Example blobhash_route:routed_leaf 73=Some(YkV(strlit "op_blobhash")) /\
lookup_code Yi(strlit "op_blobhash")(@nil(panSem.v 64))=Some(Yh guestFn_op_blobhash,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP Yi(strlit "op_blobhash")=Some([],(Yh guestFn_op_blobhash,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YhLe {F}(s t:state 64 F)b price ev rec:
w2n b=73 ->mapped s ->YG ev ->Ya0 s ev rec ->Ysm s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;apply(YdNl(strlit "op_blobhash") (Yh guestFn_op_blobhash)b price s t 3 ev rec);[rewrite Byte;exact(proj1 blobhash_route)|exact(proj2 blobhash_route)|].
intros x u rv M Fr St Body;rewrite(YhLd x u ev rec rv M Fr St Body);lia.
Qed.
End QahU.

Module Qail.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qi6 QdX Qcf Qac Qag QQ QG Qbe Qaf QT QN Qap QZ QY QbF QaE QdS Qbr QaV Qer QeL Qd6 Qca QU Qam QJ Qrd Qahf QbSi QbXa QbSk QbSj Qb2z Qb2y QbXb QbNG QbCE Q4S QGN Qbp QfD QaK QE6 Qafd Qdw Qak Qh9 QaC QcZ Qao QFP.
Import QbD Qbrd Qbq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgZ QPL QEi QFV QyP QBL QgS Qbh QahU QPC Qek.
Definition YbzT {F} ev rec amount(s:state 64 F):=Ya0 s ev rec /\spendable s ev=amount.
Lemma Yccl {F}(s t:state 64 F)ev rec amount:Yx t=Yx s ->
YbzT ev rec amount s ->YbzT ev rec amount t.
Proof. intros Eq(St & Bal);split;[exact(YhF s t ev rec Eq St)|].
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.

Lemma YkbZ {F}(s t:state 64 F)ev rec amount a b i j sp r:
mapped s ->YG ev ->eval s a=Some(ValWord i) ->eval s b=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->YbzT ev rec amount s ->evaluate(YaYb a b,s)=(r,t) ->
YaU r ->YbzT ev rec amount t.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;unfold YaYb in E;
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|];apply(Yccl u _ ev rec amount eq_refl).
destruct Live as((Ev & Cur & Empty & base & h & cap & fp & top & B & H & C & Size & Limit & Low & Gap & Rest) & Balance).
rewrite Height in H;injection H as <-.
destruct(YaEC en u ev i j sp base cap v M Fr Ev eq_refl eq_refl Height B Gap Size FitsI FitsJ Body)as(G & W).
assert(Slots:forall i,i<280 ->Yj u ev i=Yj s ev i).
{ intros k Hi;apply W;right;rewrite Yq by(destruct Fr as(_ & Max & _);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
change(globals u=globals s)in G.
split;[unfold Ya0,YD,Ybd in *;rewrite G;split;[exact Ev|split;[exact Cur|split;[exact Empty|]]]|].
+ exists base,sp,cap,fp,top;rewrite !Slots by lia;rewrite G;auto 8.
+ unfold spendable,Qbh.Ybh;rewrite !Slots by lia;exact Balance.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Qj6.Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Lemma YlrS {F} (exchange:bool)(s t:state 64 F)ev rec v:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate((if exchange then YaG4 else YaLn),s)=(Some(panSem.Return v),t) ->
spendable t ev=spendable s ev.
Proof.
intros M Fr St Body.
set(P:=@YbzT F ev rec(spendable s ev)).
assert(Tail:forall stmt x y r,In stmt[Ybez;Yavw;YamN] ->
mapped x ->YG ev ->P x ->evaluate(stmt,x)=(r,y) ->YaU r ->P y).
{ intros stmt x y r In Mx Field(S & B)E Good.
assert(C:Yd9(effect_function Yyp 1)stmt=true)by(destruct In as[<-|[<-|[<-|[]]]];reflexivity).
destruct(YbuX stmt x y ev rec 1 r C Mx Field S E Good)as(Sy & Eq);exact(conj Sy(eq_trans Eq B)). }
assert(Pt:P t).
{ destruct exchange.
all:first[refine(YfVi ev rec P _ _ Tail _ s t _ M Fr(conj St eq_refl)Body Logic.I)|
refine(YheT ev rec P _ _ Tail _ s t _ M Fr(conj St eq_refl)Body Logic.I)].
all:first[exact(fun x(S:P x)=>proj1 S)|exact(fun x y=>Yccl x y ev rec _)|exact(fun x y a b i j sp r=>YkbZ x y ev rec _ a b i j sp r)]. }
exact(proj2 Pt).
Qed.

Theorem YfWF {F} exchange(s t:state 64 F)b price ev rec:
w2n b=YJL exchange ->mapped s ->YG ev ->Ya0 s ev rec ->Ysm s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;destruct(YaVl exchange)as((cost & R) & Fn).
apply(YdNl(Yeso exchange)(YfWE exchange)b price s t 3 ev rec);
[unfold routed_leaf;rewrite Byte,R;reflexivity|exact Fn|].
intros x u rv M Fr St Body.
assert(Run:evaluate(Yafq(strlit "charge_gas")(n2w 3)(if exchange then YaG4 else YaLn),x)=(Some(panSem.Return rv),u))by(destruct exchange;exact Body).
pose proof(YfBO(n2w 3)_ x u ev rec rv(fun a z v=>YlrS exchange a z ev rec v)M Fr St Run)as Eq.
change(spendable u ev+3=spendable x ev)in Eq;lia.
Qed.
End Qail.

Module QcXZ.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qaj QQ Qah QaU Qc8 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPr QbGn Qnz Qbk QcF Qbe Qao QJ QiU Qom QbL QaV.
Definition YeaB(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition Yecu f:=YbUp f &&negb(bool_decide(f=strlit "op_blockhash") || bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:
forallb(cut_entry Yd6 YeaB Yecu)(functions guestAst)=true /\
Ye0 Yd6 YeaB Yecu QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhB5 input ctxt s0 k site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "track_ancestor_access")args ->
exists bs,FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Proof.
intros D start At Here;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Ye0 Yd6 YeaB Yecu site=false).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(Yft _ _ _(proj1 ancestor_after_init)_ _ _ _ C(proj2 ancestor_after_init)Bad At)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBQ input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & B & _ & _ & Gap & Fit & _).
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(YN _ _ C _ _ Reach)(proj2 block_pointer_after_init)From));exact B|change(w2n Yy)with scratchStart in Hi;lia].
Qed.
Theorem YhB4 input ctxt s0 k x site args p ls rt r z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "track_ancestor_access")args ->
QJ.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros D start At Site Enter Run Good.
destruct(YhB5 input ctxt s0 k site args x D At Site)as(bs & B & Fit).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(off & _ & Of & ->);set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- split;[exact(proj1(YbTP en z bs off(n2w scratchStart)ret B Of ltac:(change(w2n(n2w scratchStart:word 64))with scratchStart;lia)Run))|].
intros a A;exact(proj2(YbTP en z bs off a ret B Of ltac:(lia)Run)).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjP _(Yju 6) (Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
End QcXZ.

Module Qaw3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import SourceSemantics.
Import QsU QaxX QawN Q4t Qvn Qdq QiM QpA Qom QavI Qj6 QaS Qaj Qau Qah.
Inductive workspace_arithmetic:=divide_words | multiply_mod | add_mod | blob_price.
Definition arithmetic_kernel op:=Yh(match op with divide_words=>guestFn_u256_divmod|multiply_mod=>guestFn_u256_mulmod|add_mod=>guestFn_u256_addmod|blob_price=>guestFn_calculate_blob_gas_price end).
Definition Ydib(p:prog 64):=match p with
|Seq(If _(panLang.Return(panLang.RStruct _))panLang.Skip) (DecCall _ _ name _ _)=>(bool_decide(name=strlit "u256_lt") || bool_decide(name=strlit "u256_add_carry"))
|Seq(If _(panLang.Return(panLang.RStruct _))panLang.Skip) (Dec _ _(Op _[Var Global key;_])_)=>bool_decide(key=Yg3)
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")
|_=>false end.
Example arithmetic_head_checked:Yave Ydib=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfrb wide:Ydib(arithmetic_kernel wide)=true.
Proof. destruct wide;reflexivity. Qed.
Theorem YjbI input ctxt s0 k wide s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yaf r ->
globals t=globals s /\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaxG start s Ydib _ M(Yad _ _ _ D)(YGk _ _ D)
arithmetic_head_checked(Yfrb wide)At)as(ws & _ & Ws & hp & _ & Fit & Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(YbD key _(Ybw key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run).
- intros a Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ assert(Fits:w2n ws+640<=w2n a)by(change(w2n Yy)with scratchStart in Hi;lia).
destruct wide;[exact(Yc3J false start s t ws a rv M At Ws Fits Run)|exact(Yc3J true start s t ws a rv M At Ws Fits Run)|exact(YeVT start s t ws a rv M At Ws Fits Run)|exact(YbUI start s t ws rv M At Ws Run a Fits)].
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End Qaw3.

Module QGu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import SourceSemantics.
Import QcXZ Qaw3 Q6P Qaj Qau Qb8 Qjf Q7J.
Definition Yd54 f:=if bool_decide(f=strlit "u256_divmod")then Some divide_words
else if bool_decide(f=strlit "u256_mulmod")then Some multiply_mod
else if bool_decide(f=strlit "u256_addmod")then Some add_mod else if bool_decide(f=strlit "calculate_blob_gas_price")then Some blob_price else None.
Definition Ydfn f:=bool_decide(f=strlit "track_ancestor_access") || match Yd54 f with Some _=>true|_=>false end.
Lemma YlRx f op:Yd54 f=Some op ->
exists ps rt,FLOOKUP Yi f=Some(ps,(arithmetic_kernel op,rt)).
Proof.
unfold Yd54;repeat match goal with |-context[if bool_decide ?T then _ else _]=>destruct(bool_decide T)eqn:? end;try discriminate;
intro H;injection H as <-;match goal with E:bool_decide(_=_)=true |- _=>apply bool_decide_spec in E;subst f end;vm_compute;eauto.
Qed.
Theorem Yfkd input ctxt s0 k root origin(P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root origin ->
(forall x z,globals z=globals x ->(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->P x ->P z) ->
forall site f args,Ydfn f=true ->YJ site f args ->YcC root origin P site f args.
Proof.
intros D start Root Transfer site f args Selected Here x p ls rt r z At Prior Enter E Flow.
unfold Ydfn in Selected;apply orb_true_iff in Selected as[Ancestor|Selected].
{ apply bool_decide_spec in Ancestor;subst f;destruct(YhB4 input ctxt s0 k x site args p ls rt r z D(Yn _ _ _ _ _ _ Root At)Here Enter E Flow)as(G & W);exact(Transfer x z G W Prior). }
destruct(Yd54 f)as[op|]eqn:Kind;[|discriminate].
destruct(YlRx _ _ Kind)as(ps & sh & Fn).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Root At))as C.
pose proof Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Body:reached QG.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter. }
destruct(YjbI input ctxt s0 k op _ z r D Body E Flow)as(G & W).
exact(Transfer x z G W Prior).
Qed.
Definition YeaY f:=YcE f || Ydfn f.
Definition YYo op:=YvU YeaY 5 op.
Example arithmetic_bank_bytes:forallb(fun n=>YYo(n2w n))[4;5;6;7;8;9;74;64]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhDI input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->YYo op=true ->Ya s(strlit "op")op ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(dispatcher,s)=(r,z) ->Yaf r ->Ydo s z ev rec.
Proof.
intros D start At Check Arg Fr Gap Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x=>Ydo s x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YqN s x y ev rec Eq)).
refine(Ybo4 dispatcher s P T YeaY _ Ms 5 op s z r Check Arg(reached_root _ _) (conj Live(fun _ _=>eq_refl))Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- intros x body ls rt o y Visit(Placed & Seen)Entry Body Good0;split.
+ exact(Ybri dispatcher s ev rec Ms Fr site f args Eff Here x body ls rt o y Visit Placed Entry Body Good0).
+ intros a W;exact(proj2(YdYT dispatcher s ev rec a(memory s a)Ms Fr Gap(proj1 W)site f args Eff Here x body ls rt o y Visit(conj Placed(Seen a W))Entry Body Good0)).
- exact(Yfkd input ctxt s0 k dispatcher s P D At(fun x z=>Y4n s x z ev rec Fr Gap)site f args Ws Here).
Qed.
End QGu.

Module QaiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import SourceSemantics.
Import QGu Q6P Qaj Qau QEi QgS Qbh Qail QPL QahU QgZ.
Definition Yfkf:=YeM(Yd9(effect_function Yyp 2))(effect_function Ydfn 5).
Lemma YlRC input ctxt s0 k p s t ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->Yfkf p=true ->YG ev ->Ya0 s ev rec ->
evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros D start At Check Fr Live Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=@YbzT HostMemory.HostMemory ev rec(spendable s ev)).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Yccl x y _ _ _ Eq)).
assert(W:forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y).
{ intros x y G Keeps((V & Cur & Empty & Stack) & Bal);split;[|rewrite(Ye5o x y ev Fr Keeps);exact Bal].
unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(YET x y ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YaHn p s P T _ _ _(Yoq p s P T Ydfn(Yfkd input ctxt s0 k p s P D At W)Ms 5)Ms p Check s _ t(reached_root _ _) (conj Live eq_refl)Run I)).
intros q Ch x r y Visit(St & Bal)E Flow;destruct(YbuX q x y ev rec 2 r Ch(path_mapped _ _ _ _ Ms Visit)Fr St E Flow)as(A & B);split;[exact A|congruence].
Qed.

Definition YgEb(p:prog 64):option {ksq:varname*shape*prog 64 | p=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)}:=
match p as q return option {ksq|q=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)} with
|DecCall k sh f[]tail=>match decide(f=strlit "stack_pop")with
|left E=>Some(exist _(k,sh,tail)(f_equal(fun name=>DecCall k sh name[]tail)E))|right _=>None end
|_=>None end.
Fixpoint workspace_charge_quote depth p:option(word 64):=match Ya4k p with
|Some(exist _(w,tail)_)=>if Yfkf tail then Some w else None
|None=>match depth,YgEb p with S n,Some(exist _(_,tail)_)=>workspace_charge_quote n tail|_,_=>None end end.
Theorem YlRs input ctxt s0 k depth:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall p s t v ev rec fee,reached QG.entry_call start p s ->workspace_charge_quote depth p=Some fee ->
YG ev ->Ya0 s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev+w2n fee=spendable s ev.
Proof.
intros D start;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
induction depth as[|n IH];intros p s t v ev rec fee At Check Fr St Run;
pose proof(path_mapped _ _ _ _ M At)as Ms;cbn[workspace_charge_quote]in Check;
destruct(Ya4k p)as[[[w tail]Shape]|]eqn:C;try discriminate Check.
1,2:destruct(Yfkf tail)eqn:Neutral;[|discriminate Check];injection Check as <-;subst p;
refine(YchT _ start w tail s t ev rec v _ At Ms Fr St Run);
intros x u rv Reach _ Fm Sx E;exact(YlRC input ctxt s0 k tail x u ev rec rv D Reach Neutral Fm Sx E).
destruct(YgEb p)as[[[[key sh]tail]Shape]|];[|discriminate Check];subst p.
destruct(Yb6x _ start key sh tail s t ev rec v At Ms Fr St Run)as(x & z & Mx & Sx & Before & After & Reach & Body).
rewrite <-Before,<-After;exact(IH tail x z v ev rec fee Reach Check Fr Sx Body).
Qed.
End QaiD.

Module QHj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qau Qaj Qdq QiM QpA Q6P Qjf QEi QgS Qbh.
Import QaiV Qbv Qbe QOh QaY Ql4 Qrq Qail QPL QahU Q7J Qa1 QgZ.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(Yafn,s)<>(None,t).
Proof.
intro E;unfold Yafn in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YaFG _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(YaFG _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(Ya3 _ _ _ _ E2)as(mid & _ & E3).
destruct(YaFG _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yctb p eq_refl u z3 E4)end.
Qed.

Definition YefJ:=match Yh guestFn_op_calldataload with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.

Lemma Ychs input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,Yx y=Yx x ->P x ->P y) ->
(forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall u z r,mapped u ->P u ->evaluate(Yacl,u)=(r,z) ->Yaf r ->P z) ->
YdX QG.entry_call start P YefJ.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YdNf;[exact Same|].
apply YaC6;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs & _ & Look & _);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(YbP 5(strlit "sat_word")eq_refl vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)Run)|exact Px].
- change(YdX QG.entry_call start P Yafn).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(YhT8 input ctxt s0 k x y(Some o)D At Run Flow)as(u & z & Mu & Gu & Wu & Push & End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.

Import QsG QpG Qgw QJR Qjf Qd1 Qaf2 Qer QeL QaiD.
Lemma YjI {F} root(start origin:state 64 F)ev rec site f args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YcE f=true ->YJ site f args ->
YcC root start(fun x=>Ydo origin x ev rec)site f args.
Proof.
intros M Fr Gap Eff Here x body ls rt r y Visit(Placed & Seen)Entry Body Good;split.
- exact(Ybri root start ev rec M Fr site f args Eff Here x body ls rt r y Visit Placed Entry Body Good).
- intros a W;exact(proj2(YdYT root start ev rec a(memory origin a)M Fr Gap(proj1 W)site f args Eff Here x body ls rt r y Visit(conj Placed(Seen a W))Entry Body Good)).
Qed.
Lemma YhTU input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->w2n rec+104<=w2n ev ->
YdX QG.entry_call start(fun x=>Ydo origin x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>Ydo origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ord:forall p,Yd9(effect_function YcE 2)p=true ->YdX QG.entry_call start P p).
{ intros p Ch. apply(YcIi _ start origin ev rec(fun _=>false)2 M Fr Gap ltac:(intros q H;discriminate H)).
apply YbD2;exact Ch. }
apply YaC6;[exact(fun s t=>YqN origin s t ev rec)| |].
- apply(YjI _ start origin ev rec _(strlit "stack_pop") []M Fr Gap eq_refl);split;reflexivity.
- apply YadS.
+ apply Ord;vm_compute;reflexivity.
+ refine(Ychs input ctxt s0 k P D(fun x y=>YqN origin x y ev rec) (fun x y=>Y4n origin x y ev rec Fr Gap)_).
intros u z r Mu Seen Push Good;apply(YcIi _ u origin ev rec(fun _=>false)2 Mu Fr Gap ltac:(intros q H;discriminate H)Yacl ltac:(apply YbD2;vm_compute;reflexivity)u r z(reached_root _ _)Seen Push).
* destruct r;exact Good ||contradiction.
Qed.

Lemma YhTZ input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_calldataload)s ->mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(Yh guestFn_op_calldataload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=Yafq(strlit "charge_gas")(n2w 3)YefJ).
change(evaluate(DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(Yb6x _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(YchT _ start(n2w 3)YefJ x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@YbzT HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps((V & Cur & Empty & Stack) & Bal);split;[|rewrite(Ye5o x1 x2 ev Fr Keeps);exact Bal].
unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(YET x1 x2 ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(Ychs input ctxt s0 k P D(fun x z=>Yccl x z _ _ _)Scratch _ y _ u Reach(conj Sy eq_refl)End I)).
intros w last r Mw(Sw & Bal)Push Good;assert(Flow:YaU r)by(destruct r;exact Good ||contradiction).
destruct(YbuX Yacl w last ev rec 2 r ltac:(vm_compute;reflexivity)Mw Fr Sw Push Flow)as(A & B);split;[exact A|congruence].
Qed.
End QHj.

Module QuN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Lemma Y3o {F}(s t:state 64 F)ev rec op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->Ydo s z ev rec) ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(grade & W).
destruct(YgY s t op grade(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YbDN entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
Theorem YRA input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YYo op=true ->
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec.
Proof.
intros D start Root GoodOp Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t op(proj1 M)Root Fetch Call)as Reach.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ydo s z ev rec).
{ intros z r Run Good;exact(YhDI input ctxt s0 k en z ev rec op r D Reach GoodOp eq_refl Fr Gap Live Run Good). }
exact(Y3o s t ev rec op Fetch M Fr Gap Action Call).
Qed.
End QuN.

Module Qo3.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qdi.
Lemma YDe {F}(s t:state 64 F)k other:
code s=Yi ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YbM s t other ->YbM s t k.
Proof.
intros C E W(w & end_ & cost & Selected & Yes & _).
destruct(YatD _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(YaaR _ _ _ _ _ Body B)as(mid & j & h & Sel & J & Finish & H & ->).
change(evaluate(Ygf,Ya2 s)=(None,mid))in Sel.
rewrite Sel in Selected;injection Selected as <-.
destruct(YaBe _ _ _ Sel J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Sel|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N).
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Yes with Ya ?last _ _=>assert(Dl:Ya last(strlit "done")(n2w 0))end.
{ unfold YcP,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Yes,Dl;rewrite Dl in Yes;discriminate Yes.
Qed.
End Qo3.

Module Qor.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QiT QJ Qaa QbN Qbd.
Import QBO.
Import Qo3 Qdi.
Lemma YlC {F} root(start s t:state 64 F)k pc:
code s=Yi ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->~YbM s t k ->
eval s(Ya7(strlit "ev")0)=Some pc ->
reached root start Yz(Ybj(Ya2 s)pc).
Proof.
intros C At Run Work Other Pc;pose proof Run as E.
destruct(YaR0 _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(Ya3 _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start Ygf(Ya2 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YdV1 _ _ _ _ Visit Left)as[(D & Data)|(p & u & P0 & Path & Call & End)].
- exfalso;apply Other;destruct(YaQ YI Ybv mid)as(j & Cost).
apply(YDe s _ k(12+j)C Run Work).
exists mid,fin,j;split;[exact Left|split;[exact D|split;[exact Data|split;[exact Right|split;[exact Cost|split;[reflexivity|auto]]]]]].
- change(eval s(Ya7(strlit "ev")0)=Some p)in P0;rewrite Pc in P0;injection P0 as <-;exact Path.
Qed.
End Qor.

Module QahV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qcf Qni.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import SourceSemantics.
Import QaiD QGu Qor Qdi Qek Qca QUt QgS Qbh Qrd QgZ QNL QXb QCW QiU Que Qau Qaj Qdr Qav.
Definition Yfq8(n:N):=match n with 4=>guestFn_op_div|5=>guestFn_op_sdiv|6=>guestFn_op_mod|7=>guestFn_op_smod|8=>guestFn_op_addmod|64=>guestFn_op_blockhash|74=>guestFn_op_blobbasefee|_=>guestFn_op_mulmod end.
Definition Yfrc(n:N):=strlit(match n with 4=>"op_div"|5=>"op_sdiv"|6=>"op_mod"|7=>"op_smod"|8=>"op_addmod"|64=>"op_blockhash"|74=>"op_blobbasefee"|_=>"op_mulmod" end).
Definition Yfra(n:N):word 64:=if n<=?7 then n2w 5 else if n=?74 then n2w 2 else if n=?64 then n2w 20 else n2w 8.
Lemma YhDK n:In n[4;5;6;7;8;9;74;64] ->
(exists cost,YfR(n2w n)dispatcher=Some(cost,Some(YkV(Yfrc n)))) /\
FLOOKUP Yi(Yfrc n)=Some([],(Yh(Yfq8 n),One)) /\
workspace_charge_quote 3(Yh(Yfq8 n))=Some(Yfra n) /\ 1<=w2n(Yfra n).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]. all:split;[vm_compute;eexists;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity || discriminate]].
Qed.

Lemma Yks7 {F} root(start s t:state 64 F)f body rv:
code s=Yi ->FLOOKUP Yi f=Some([],(body,One)) ->reached root start(YkV f)s ->
evaluate(YkV f,s)=(Some(panSem.Return rv),t) ->
reached root start body(set_locals FEMPTY(dec_clock s)).
Proof.
intros C Fn At Run;pose proof(YwS _ _ Fn)as L.
assert(Tick:clock s<>0).
{ destruct(Ydl _ _ _ _ _(YlT(panLang.Call(Some(None,None))f[])eq_refl)Run)as(u & Call & _).
exact(Yaw0 _ _ _ s u Call). }
eapply reached_child;[exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))|].
assert(Enter:QJ.entry_call s f[]body FEMPTY One)by(exists[];split;[reflexivity|rewrite C;auto]).
exact(called_run _ _ _ _ _ _ _ Enter).
Qed.

Lemma YeAO input ctxt s0 k(b:word 8)price s t j ev rec f p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some j ->~YbM s t j ->
(exists cost,YfR(w2w b:word 64)dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(p,One)) ->
(forall x u rv,reached QG.entry_call start p x ->mapped x ->Ya0 x ev rec ->
evaluate(p,x)=(Some(panSem.Return rv),u) ->spendable u ev+1<=spendable x ev) ->YG ev ->Ya0 s ev rec ->Ysm s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other(cost & R)Fn Pay Fr St(pc & z & rv & Pc & Fetch & Grade & Body & End).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YlC _ start s t j pc(proj1 Ms)At Run Work Other Pc)as Caller.
destruct(Ynt s t j(proj1 Ms)Run Work)as[Clean|(pc2 & u & byte & h & P0 & B0 & Call & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-;set(a:=Ybj(Ya2 s)pc)in *;set(en:=YaY a(w2w b))in *.
pose proof(Yis _ start a u(w2w b)(proj1 Ms)Caller Fetch Call)as Dispatch.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(Yks7 _ start en z _ _ rv(proj1 Ms)Fn Leaf Body)as Inner.
destruct(Yakn _ _ en z rv(proj1 Ms) (YwS _ _ Fn)Body)as(v & last & E & Mem & G).
pose proof(Pay _ last v Inner Ms St E)as Debit.
change(spendable(Yl t)ev+1<=spendable s ev);rewrite End;change(spendable z ev+1<=spendable s ev).
unfold spendable,Qbh.Ybh,Yj;rewrite Mem;exact Debit.
Qed.
Theorem YgLf input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some j ->~YbM s t j ->
In(w2n b)[4;5;6;7;8;9;74;64] ->YG ev ->Ya0 s ev rec ->Ysm s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Member Fr.
destruct(YhDK _ Member)as(Route & Fn & Quote & Pos).
apply(YeAO input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other Route Fn);[|exact Fr].
intros x u rv Inner M St E;pose proof(YlRs input ctxt s0 k 3 D _ x u rv ev rec _ Inner Quote Fr St E);lia.
Qed.
End QahV.

Module QI4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QHj QuN QahV QgZ Que QCW QgS.
Example calldata_nullary_route:
(exists cost,YfR(n2w 53)dispatcher=Some(cost,Some(YkV(strlit "op_calldataload")))) /\
FLOOKUP Yi(strlit "op_calldataload")=Some([],(Yh guestFn_op_calldataload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Lemma YaaS {F}(s t:state 64 F)f r:evaluate(YkV f,s)=(r,t) ->Yaf r ->clock s<>0.
Proof.
intros Run Good Zero;unfold YkV in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code(code s)f[])as[[p[ls sh]]|]in Run;[rewrite Zero in Run|];injection Run as <- <-;contradiction.
Qed.

Import Qbv.
Theorem YgaX input ctxt s0 k s t ev rec(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdX QG.entry_call start(fun x=>Ydo s x ev rec)body ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(Y3o s t ev rec op Fetch M Fr Gap);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Ydo s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YqN s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(conj Live(fun _ _=>eq_refl))Body);destruct o;exact Flow ||contradiction.
Qed.
Theorem Yamj input ctxt s0 k s t ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 53)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros D start;destruct calldata_nullary_route as(R & Fn).
intros Site Fetch M Fr Gap;exact(YgaX input ctxt s0 k s t ev rec _ _ _ D R Fn(YhTU input ctxt s0 k s ev rec D Fr Gap)Site Fetch M Fr Gap).
Qed.
Theorem YgLl input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some j ->~YbM s t j ->
w2n b=53 ->YG ev ->Ya0 s ev rec ->Ysm s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct calldata_nullary_route as(Route & Fn).
assert(R:exists cost,YfR(w2w b:word 64)dispatcher=Some(cost,Some(YkV(strlit "op_calldataload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(YeAO input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(YhTZ input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End QI4.

Module Qagj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo ProtectedGlobal QbU Qae Qaa.
Import QdO.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QbF Qkt Qbr Qag.
Import Qi6 QjP Qh9.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.
Import QN4 QoK QAC Q8F QGr Qgb.
Import Qk5 QajH QOF QDE QdX QdS.
Import QzF.
Import QmC.
Import Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.

Import QLO QAj.
Import Qkc Qbh Qeq QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QyP Qsg Qj6 Qpp QHr.
Import QajV Qahf.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qvk Qpf.
Import QsG Qp2 QbA.
Import Qgw QpG Qia.
Import Qbc QQ Qaq Qt3 Qjz QK1 QbS QaS Qad.
Import Qa0 QgZ QXb QZL QZY Qah Qcf Qaaw QFU Qav6 QE6 Qx9 Qdi Qca Q06.
Import Qb8 Qer QBL Qjf QMD.
Import Qfq QeO QfF QhH Qel QaK Qay QaH Qr9.
Import QeJ QR8 QMF QQt QeX QjA Qf7.
Open Scope N_scope.

Definition xinvQ {F}(Q:word 64->N->Prop)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x /\segQ Q x ev.

Lemma segQ_mem {F}(Q:word 64->N->Prop)(x y:state 64 F)ev:memory y=memory x ->segQ Q x ev ->segQ Q y ev.
Proof.
intros Mem Sq b len(tab & keys & nodes & ord & cap & T & K & N & O & C & R);apply Sq.
unfold Yj in *;rewrite Mem in T,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold Yj;auto 10.
Qed.

Lemma xinvQ_data {F}(Q:word 64->N->Prop)(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinvQ Q ev rec tail l x ->xinvQ Q ev rec tail l y.
Proof. intros N D A(X & S);exact(conj(Yhz x y root stack ev rec tail l N D A X)(segQ_mem Q x y ev(f_equal fst D)S)). Qed.

 
Lemma segQ_five {F}(Q:word 64->N->Prop)(s t:state 64 F)ev tab:
Yj s ev 136=panSem.Word tab ->memory t(ev+n2w 136)%w=memory s(ev+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->segQ Q s ev ->segQ Q t ev.
Proof. intros T K Kh Sq b len R;exact(Sq b len(YAS s t ev tab b len T K Kh R)). Qed.

 
Lemma segQ_scratch {F}(Q:word 64->N->Prop)(s t:state 64 F)ev rec:
Ycp s ev rec ->YG ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->segQ Q s ev ->segQ Q t ev.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & T & _ &(O1 & O2 & O3 & O4 & O5) & _)Fr Keep.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
apply(segQ_five Q s t ev tab T).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Keep;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);nia.
Qed.

Lemma xinv_phraseQ {F}(Q:word 64->N->Prop)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:
nested_frames root stack((ev,rec)::tail) ->Yd9(effect_function YcE fuel)stmt=true ->mapped x ->
xinvQ Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaU rr ->xinvQ Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx & Sq)E Good;split;[exact(YbBs stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx & Px & Plx & L88).
destruct(YPz x ev rec tail Px)as(hp & Hp).
exact(proj2(stack_phrase_packetQ Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtQ {F}(Q:word 64->N->Prop)(z t:state 64 F)root stack ev rec tail l exn:
mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yve,z)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Mz N(Lz & Sq)Er Handler;split;[exact(YbS2 z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(Yg9 z t exn(proj1 Mz)Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as(Sz & Pz & _ & _).
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
pose proof(Ycz z ev rec Sz)as Rlow.
destruct(YPz z ev rec tail Pz)as(hpz & Hpz).
destruct(exception_keeps_packetQ Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_ & Su).
exact(segQ_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(YOc,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live & Sq)Run Good.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(Ycz s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:Yaw u ev rec).
{ apply(Ya30 s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->Yef s p b len ->forall a,YA b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YAO s p q)by(destruct In as[E|In];[injection E as <- <-;exact(Yev s ev rec Act)|exact(Yev s p q(Tl p q In))]).
destruct(YF1 s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(YcuL s u root stack ev rec tail hp N Ps Hp(Yzc s u M Mu)).
+ intros low L;unfold YaG in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaU r)by(destruct r;exact Good ||exact Logic.I).
assert(Squ:segQ Q u ev)by exact(segQ_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseQ Q YPi u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvQ_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply Yzc;[exact(YP _ _ _ _ Tail Mu)|exact(YP _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phraseQ Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseQ Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixQ Q u t root stack ev rec tail l hp nbytes r(YP _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchQ {F}(Q:word 64->N->Prop)b(s t:state 64 F)root stack ev rec tail l hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(xinv_immediate_bodyQ Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvQ_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply Yzc;[exact(YP _ _ _ _ Body M)|exact(YP _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp b:
95<=b<=127 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchQ Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z).
{ intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phraseQ Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import QajH QFV.
Theorem swap_dispatch_packetQ {F}(Q:word 64->N->Prop)b(s t:state 64 F)root stack ev rec tail l r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvQ Q ev rec tail l x).
change(P t).
refine(YdbW ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvQ_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx & _) & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx & Px & Plx & Lx) & Sq)E.
destruct(YPz x ev rec tail Px)as(hp & Hp).
destruct(YbzV x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(YaEC x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ylg;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py & Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+ unfold Yj in *;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l b:
144<=b<=159 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetQ Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsQ {F}(Q:word 64->N->Prop)(x y:state 64 F)root stack ev rec tail l i j sp rv:
nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->
Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l x ->
evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvQ Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0 & Sq)E;split;[exact(YdfM x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx & Px & Plx & Lx).
destruct(YPz x ev rec tail Px)as(hp & Hp).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvQ Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
xinvQ Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinvQ_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsQ Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Theorem extended_swap_packetQ {F}(Q:word 64->N->Prop)exchange(s t:state 64 F)root stack ev rec tail l:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(en:=YaY s(n2w(YJL exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;destruct(YaVl exchange)as(Route & Look).
apply(YcZj en z _ _ _(xinvQ Q ev rec tail l)r Route Look eq_refl M
(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinvQ Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(YctF ev rec(xinvQ Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|
refine(YctG ev rec(xinvQ Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvQ Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedQ Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YJL exchange))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

 
Theorem xinv_extended_bank_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp b:
Ypr b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packetQ Q false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packetQ Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetQ Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byteQ Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(xinv_static_byteQ Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qagj.

Module Qzr.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.

 
Lemma YbL6 {F}(a out:state 64 F)ev rec(op:word 8)bs tx msg fence first owns:
Yer a op ->eval a Yan=Some(ValWord(w2w op)) ->mapped a ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 a ev rec ->
evaluate(Yz,a)=(None,out) ->
YZ a bs tx msg fence first owns ->YZ out bs tx msg fence first owns /\
(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k).
Proof.
intros Test Fetch Ma Fr Low Gap St Body Rt.
pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
destruct(YEK a out ev rec h op Test Fetch Ma Fr Low Gap St H Hi Body)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(Kh:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr"))by(apply K;vm_compute;tauto).
split;[|exact K].
apply(YEO a out bs tx msg fence first h h owns Rt H);
[unfold Yo in *;rewrite Kh;exact H|exact Ah|lia|apply K;vm_compute;tauto|apply K;vm_compute;tauto|exact Dom|exact Be|exact W].
Qed.

 



Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qx9 Qfq Qb8 QjA.
Lemma YaTp(op:word 8):Ypr(w2n op)=true ->Yabi op.
Proof.
intros C;unfold Yabi;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;right;right;right;right;right;
[exists false|exists true];exact A.
- unfold Y9n in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;left;lia.
+ unfold YaJl in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

 
Theorem Ykaa {F}(a out:state 64 F)root stack ev rec tail l hp(op:word 8)bs tx msg fence first:
Ypr(w2n op)=true ->eval a Yan=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Check Fetch M N Hp Hi Live Call(owns & Rt & Res).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
destruct(YbL6 a out ev rec op bs tx msg fence first owns(or_introl(YaTp op Check))Fetch M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
assert(Fetch':eval a Yan=Some(ValWord(n2w(w2n op))))by exact Fetch.
destruct(xinv_extended_bank_byteQ(Yef a ev)a out root stack ev rec tail l hp(w2n op)Check Fetch' M N Hp Hi
(conj Live(fun b len R=>R))Call)as(_ & SqOut).
destruct(YaVk a out ev rec hp(w2n op)Check Fetch' M Fe Low Gap Hp Hi Sx Call)as(_ & Obs).
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r;exact(Res ev rec(or_introl eq_refl)b len(SqOut b len Seg)).
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
pose proof(Yev a p r(Tl p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
{ intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Res p r(or_intror I)b len);apply(YAS a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Qzr.

Module QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Import Q2A QUY QauE QBl Qni.
Import Qjf QV7 Qbe QdC.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Qsg Q2A.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import Qjp QjL Qq7 Qbh Qeq Qbq.
Import QN4 QpG QsG QoK QAC Q8F QGr Qgb.
Import Qt3 Q06 QOF Qf7 Qjz QjA QK1 QqM QbS QBl Qni QdO Qjg QBm QDE.
Import Q7J QRg Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

 
Definition cellP {F}(x:state 64 F)(ev rec a:word 64)v:=YZn x ev rec /\Ytw x ev a /\memory x a=v.
Lemma cellP_data {F}(x y:state 64 F)ev rec a v:Yx y=Yx x ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Eq((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YhF x y ev rec Eq Stack)|split;[exact(Yal6 x y ev rec Eq Bank)|exact(ProofBatch0066.QAj.Ya85 x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem].
Qed.

Theorem YZZ {F}stmt(s t:state 64 F)ev rec fuel r a v:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yls ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaU r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Cls Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
exact(YtX stmt s P Transfer _(Yoq stmt s P Transfer YcE
(YBk stmt s ev rec a v M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _)Live Run Flow).
Qed.

Import QaF.
 
Lemma YfbG {F}(s t:state 64 F)a e addr r:
eval s a=Some(ValWord addr) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Store a e,s)=(r,t) ->
forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A Width E x N.
destruct(eval s e)as[v|]eqn:V.
- destruct(Width v eq_refl)as(w & ->).
destruct r as[r|];[|exact(proj2(proj2(YbE s t a e addr w A V E))x N)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
lazymatch type of E with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)in E end;
first[discriminate E|injection E as _ <-;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity.
Qed.

 
Theorem YjlP {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->a<>(ev+n2w 0)%w ->
cellP s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->YaU r ->cellP t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:YdX(jump_body conditional)s P(jump_body conditional)).
{ refine(YaHn(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Ba & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(Yfl(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydy x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YKr _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(YdiY x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fields in Bb,Cc by lia;exact(Ba base cap Bb Cc).
* rewrite(YfbG x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;exact(YZZ q x y ev rec 2 res a v Old(path_mapped _ _ _ _ M At)Fr Gap Cls L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(cellP_data x z ev rec a v Eq L).
+ exact(Yoq(jump_body conditional)s P T YcE(YBk(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Import QhH Qel QTx Qb8.
 
Theorem YbIR {F} conditional(s t:state 64 F)ev rec a:
eval s Yan=Some(ValWord(n2w(YED conditional))) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yls ev rec a ->a<>(ev+n2w 0)%w ->Yen ev rec a ->
cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=YaY s(n2w(YED conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;destruct(Yb10 conditional)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>cellP x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(YjlP conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YED conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Import Qzr QcO QeX QaR QeJ QOF Qf7 Qt3 QnQ QbS QjA Qfq QdX.
 
Theorem YjlY {F} conditional(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
eval a Yan=Some(ValWord(n2w(YED conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Call(owns & Rt & Res).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
set(op:=(n2w(YED conditional)):word 8).
assert(Fop:eval a Yan=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:Yer a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YbL6 a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
pose proof(Yaj2 conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
 
assert(Cell:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->
Yls ev rec x /\x<>(ev+n2w 0)%w /\Yen ev rec x /\Ytw a ev x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
split;[split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition]|split;[apply Ne;cbn;tauto|split]].
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X;destruct(Cell x X)as(K & O & Hd & Ba).
exact(YbIR conditional a out ev rec x Fetch M Fe Gap K O Hd(conj(Sx)(conj Ba eq_refl))Call). }
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YAS a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(Yev a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YAS a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Theorem YcGK {F}(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,YZ a bs tx msg fence first owns ->YZ out bs tx msg fence first owns) ->
YdV a out ev rec ->
(forall x,scratchStart<=w2n x ->Yls ev rec x ->x<>(ev+n2w 0)%w ->Yen ev rec x ->
Ytw a ev x ->memory out x=memory a x) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YAS a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(Yev a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YAS a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Definition placeP {F}(x:state 64 F)(ev rec l:word 64):=YZn x ev rec /\YBC x ev rec l /\Yj x ev 88=panSem.Word l.
Lemma placeP_data {F}(x y:state 64 F)ev rec l:Yx y=Yx x ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Eq((Stack & Bank & Record) & Pl & L88);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YhF x y ev rec Eq Stack)|split;[exact(Yal6 x y ev rec Eq Bank)|exact(ProofBatch0066.QAj.Ya85 x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Pl base cap Bb Cc)|unfold Yj in *;now rewrite Mem].
Qed.

Theorem YjlR {F} conditional(s t:state 64 F)ev rec l r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(jump_body conditional,s)=(r,t) ->YaU r ->placeP t ev rec l.
Proof.
intros M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Ne0:forall i,0<i<=232 ->(ev+n2w i)%w<>(ev+n2w 0)%w)by(intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia).
assert(Pres:YdX(jump_body conditional)s P(jump_body conditional)).
{ refine(YaHn(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Pl & L88);pose proof W as((Ev & _) & _).
assert(A:eval x(Yfl(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydy x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
pose proof(YdiY x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fk:forall i,0<i<=232 ->Yj y ev i=Yj x ev i)by(intros i I;unfold Yj;exact(YfbG x y _ _ _ res A Width E _(Ne0 i I))).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fk in Bb,Cc by lia;exact(Pl base cap Bb Cc).
* rewrite Fk by lia;exact L88.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof L as(W & Pl & L88).
split;[exact(YXv q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(YbQI q x y ev rec l 2 res Old Mx Fr Gap W Pl L88 E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(placeP_data x z ev rec l Eq L).
+ exact(Yoq(jump_body conditional)s P T YcE(Y1I(jump_body conditional)s ev rec l M Fr Gap)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Theorem YjlV {F} conditional(s t:state 64 F)ev rec l:
eval s Yan=Some(ValWord(n2w(YED conditional))) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YED conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good;destruct(Yb10 conditional)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>placeP x ev rec l)r Route Look eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros u o Body Flow;apply(YjlR conditional(set_locals FEMPTY(dec_clock en))u ev rec l o M Fr Gap Live Body);
destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YED conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QDE QMF Qjz QnQ.
 
Theorem YeC5 {F} conditional(a out:state 64 F)root stack ev rec tail l:
eval a Yan=Some(ValWord(n2w(YED conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
destruct(YjlV conditional a out ev rec l Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w(YED conditional)):word 8).
assert(Fop:eval a Yan=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:Yer a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YEK a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(Yaj2 conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
 
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
Ytw a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(YbIR conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(YaL4 a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(YF1 a p q b len x(Yev a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold Yo in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
Qed.
End QhE.

Module Qdqt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTa QkZ Qaf QaM Qbu QbV Qah Qce QfI Qag QN QT QJ Qgx Qbw Qgk QZ Qap QaX QY QuE QbA.
Open Scope N_scope.
Import Qam QG2 Qay QaH QU Qj3 Qb1S Qvf QxF Qbh Qjb QeK QXc Qy7 Qax Qbi Qao QbU QaY ProtectedGlobal Qa2 Qbw Qmo Qks QhY Qat Qci.
Import asm.
Import panLang.
Import QRT Qao Qak QXc.
Import Qzm QacB QhP.
Import QhS QaZO QgM.
Import Parameters.
Theorem YiGm {F}(s:state 64 F) (ev sp addr:word 64):
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n sp<=w2n ev ->w2n ev+280<=scratchEnd ->
w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
(forall p u args,reached YcX s p u ->YJ p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp) ->
YeI YcX s addr.
Proof.
intros C Ev Ord Roof Above A32 A40 Bounds.
destruct expand_syntax as(Check & Scalar & Globals);destruct expand_helpers_closed as(Closed & Pure).
apply(YbXT YcPR(fun _ _=>false)(fun f=>YcHk f||bool_decide(f=strlit "memzero"))_ _ _ Check).
- intros p u f args b ls rt At Site Allow En;pose proof(YN _ _ C _ _ At)as Cu.
apply orb_true_iff in Allow as[Reader|Zero].
+ pose proof(Yeh YY2 YcHk Pure u f args b ls rt Cu En Reader)as Safe.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT YY2 YcHk Pure _(set_locals ls(dec_clock u))_ st Cu Safe Reach)as Bad;discriminate Bad.
+ apply bool_decide_spec in Zero;subst f;apply(YeI3 u(strlit "memzero")args b ls rt addr Cu eq_refl En).
intros d n Eval;specialize(Bounds p u args At Site d n Eval);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
- intros a e u dst v At Ok D V;destruct(YiGn a e Ok)as(i & I & ->).
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _ C Globals At))as G.
rewrite(Ydy u _ ev i(eq_trans G Ev))in D;injection D as <-.
destruct(YKT YerW Ya34 Closed YcX FEMPTY Scalar s u _ e C
ltac:(intros k sh Bad;discriminate Bad)At Ok v V)as(w & ->).
split;[destruct I as[->| ->];assumption|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.
End Qdqt.

Module QaRO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTa QkZ Qaf QaM Qbu QbV Qah Qce QfI Qag QN QT QJ Qgx Qbw Qgk QZ Qap QaX QY QuE QbA.
Open Scope N_scope.
Import Qam QG2 Qay QaH QU Qj3 Qb1S Qvf QxF Qbh Qjb QeK QXc Qy7 Qax Qbi Qao QbU QaY ProtectedGlobal Qa2 Qbw Qmo Qks QhY Qat Qci.
Import asm.
Import panLang.
Import QRT Qao Qak QXc.
Import Qzm QacB QhP.
Import QhS QaZO QgM.
Import Parameters.
Import Qdqt QUt Qbh QgS.

Theorem YeM5 {F}(s t:state 64 F)ev mem len cap amount fp sp r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "expand_by")amount ->
Yj s ev 24=Word mem ->Yj s ev 32=Word len ->Yj s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
w2n ev+280<=scratchEnd ->w2n amount<274877906944 ->evaluate(YcX,s)=(r,t) ->
forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory t addr=memory s addr.
Proof.
intros C Ev X Mem Len Cap Fp Sp Fit Order Count Before Roof Small Run a High A32 A40.
refine(YgH YcX s a C _(_,s)(reached_root _ _)eq_refl r t Run).
apply(YiGm s ev sp a C Ev Before Roof High A32 A40).
change scratchEnd with 2965299200 in Roof.
assert(Shape:YcX=YclK)by reflexivity.
rewrite Shape;exact(YizA s ev mem len cap amount fp sp C Ev X Mem Len Cap Fp Sp Fit Order Count Before ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End QaRO.

Module Qch7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY Qbe.
Import Qr0 QrD Qrz QgM QqO QhY Qak QqL Qdr QkV QcZ Qbq Qhz QhS QZ.
Local Opaque Yi evaluate.
Import QaRO QUt Qbh QgS.
Import QaQr QbQ Qet.
Import Q35 QLI QabE Qaw.
Theorem YeIV {F}(s t:state 64 F)rv ev(mem len cap fp sp base:word 64)a b c d h i j k:
mapped s ->YG ev ->YD s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
Yj s ev 24=Word mem ->Yj s ev 32=Word len ->Yj s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\
(Y7 s ->Yab s ev ->Yab t ev) /\
(Y7 s ->Y7 t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Run.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(Yeei s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yp5 _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Yjz))as[->|NE];[eexists;reflexivity|].
destruct(Y8g aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydf _(YbP 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
pose proof(YaGa gen z2 ev tot v2(YP _ aen z _ Add Mm)Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord Yjz))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in *;change(w2n Yjz)with 18446744073709551615;lia.
- destruct(Y8g aen z base f(ValWord tot)Ha Hb Add NE)as(sum & Eq & Ext);injection Eq as <-;lia. }
destruct(YI8 gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(Yp5 _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(YcX,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YP _ gen z2 _ Cr2(YP _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YD een ev)by(unfold YD;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(YeM5 een z3 ev mem len cap dl fp sp(Some(panSem.Return v3)) (proj1 Me)E X);
try exact Cr3;try assumption;try(rewrite Ge;assumption);
try(unfold Yj;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/ o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ybj1 _ _ _ _ Tail4)as(Mt & Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qbh.Ybh,Yj;rewrite Mtl,Elast.
change(spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qbh.Ybh,Yj.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qbh.Ybh,Yj in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qbh.Ybh,Yj;lia.
- split.
{ intros Arena Buffer.
apply(Yej z3 t ev).
- unfold Yx;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(Ydkt een z3 ev dl v3 fp sp Me Fr E
(YacU s een(eq_sym Ge)Arena)_ _ Order Before _ X ltac:(lia)Cr3).
+ now rewrite Ge.
+ now rewrite Ge.
+ apply(Yio s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(YacU z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(YacU s een(eq_sym Ge)Arena). }
split.
+ intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(YbGr een z3 key v3 Key(proj1 Me)Cr3);now rewrite Ge.
+ intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
Qed.

Import QbQ QdX QcK QbA.
End Qch7.

Module QaiW.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Qch7 Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.
Theorem Yeg6 {F}(s t:state 64 F)rv ev rec base a b c d h i j k:
mapped s ->YG ev ->Yab s ev ->Ya0 s ev rec ->Y7 s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ Yab t ev /\ Ya0 t ev rec.

Proof.
intros M Fr Buf(Ev & Cur & Empty & Stack)
Arena Bs Sa Sz Run.
pose proof Buf as(fp & Fp & Floor & Count & Fit).
destruct Stack as(b0 & h0 & cap & fp' & top & B & H & C & HCap & Limit & Min & Max & Sp & Fp' & _ & Order & Before).
rewrite Fp in Fp';injection Fp' as <-.
destruct(YeIV s t rv ev(Y8(memory s)ev 24) (Y8(memory s)ev 32)
(Y8(memory s)ev 40)fp top base a b c d h i j k M Fr Ev Bs Sa Sz
(Ybo _ _ _) (Ybo _ _ _) (Ybo _ _ _)Fp Sp Fit Order Count Before Run)
as(Debit & Layouts & Arenas & Keys & Words).
destruct(Arenas Arena)as(hp & fp2 & sp2 & (_ & Fp2 & Sp2) & _ & _ & Floor2 & Order2 & _).
split;[exact Debit|split;[exact(Layouts Arena Buf)|]].
assert(Fields:forall o,List.In o[8;16;232] ->Yj t ev o=Yj s ev o).
{ intros o Ko;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct Ko as[<-|[<-|[<-|[]]]];apply Words;
first[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Ya0,YD,Ybd in *.
destruct Empty as(ew & Ew).
split;[rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;auto 9);exact Ew.
- rewrite Keys in Sp2 by(cbn;auto 9);rewrite Sp in Sp2;injection Sp2 as <-.
exists b0,h0,cap,fp2,top;rewrite !Fields by(cbn;auto);repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.

Corollary YeIW {F}(s t:state 64 F)rv ev rec base a b c d h i j k:
mapped s ->YG ev ->Yab s ev ->Ya0 s ev rec ->Y7 s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ Ya0 t ev rec.

Proof.
intros M Fr Buf St Arena B Sa Sz E.
destruct(Yeg6 s t rv ev rec base a b c d h i j k M Fr Buf St Arena B Sa Sz E)as(Debit & _ & Stack);auto.
Qed.
End QaiW.

Module Qdqu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Qch7 Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import QaiW Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Theorem YkPx {F}(origin s t:state 64 F)rv ev rec base a b c d h i j k:
mapped s ->YG ev ->Yab s ev ->w2n rec+104<=w2n ev ->Ydo origin s ev rec ->Y7 s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ Ydo origin t ev rec.


Proof.
intros M Fr Buffer Gap((Stack & Bank & Rc) & Old)Arena Bs Sa Sz Run.
destruct(YeIW s t rv ev rec base a b c d h i j k M Fr Buffer Stack Arena Bs Sa Sz Run)as(Debit & St).
split;[exact Debit|].
destruct Stack as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
destruct Buffer as(fp' & Fp' & Floor & Count & Fit);rewrite Fp in Fp';injection Fp' as <-.
destruct(YeIV s t rv ev(Y8(memory s)ev 24)(Y8(memory s)ev 32)(Y8(memory s)ev 40)
fp top base a b c d h i j k M Fr V Bs Sa Sz(Ybo _ _ _)(Ybo _ _ _)(Ybo _ _ _)
Fp Sp Fit Order Count Before Run)as(_ & _ & _ & Keys & Words).
destruct Bank as(base' & capacity & tp & B & C & T & BT & Apart);rewrite Sp in T;injection T as <-.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Watch:forall addr,Yb8l ev rec addr ->memory t addr=memory s addr).
{ intros addr Ob;pose proof(Y8i ev rec addr Gap Ob)as Away;apply Words;
try(apply YSA;[exact Away|exact Room|lia]).
destruct Ob as[(o & Small & ->)|Far];[rewrite Yq by lia|];lia. }
assert(Record:forall o,o<64 ->Yj t rec o=Yj s rec o).
{ intros o H;apply Watch;left;exists o;auto. }
assert(Operands:forall o,o=8 \/ o=232 ->Yj t ev o=Yj s ev o).
{ intros o[->| ->];apply Words;first[rewrite Yq by lia;lia|
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia]. }
destruct Rc as(ev' & rec' & V' & Cur' & _ & Low & _ & Tag);unfold YD in V,V';rewrite V in V';injection V' as <-;rewrite Cur in Cur';injection Cur' as <-.
split;[split;[exact St|split]|].
- exists base',capacity,top;rewrite !Operands by auto;rewrite Keys by(cbn;auto 9);auto.
- exists ev,rec;unfold YD;rewrite !Keys by(cbn;auto 9).
split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite Record by lia|right].
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Record by lia.
- intros addr Ob;rewrite Watch by exact(proj1 Ob);exact(Old addr Ob).
Qed.
End Qdqu.

Module Qajr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 Qjq QAU.
Import Qag Qac Qcv QafL QaaY.
Import QbRC QWu Qbe.
Lemma Yfq9 {F} key sh f es q fuel:arithmetic_reader fuel f=true ->
@YaVd F q ->@YaVd F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(YbP fuel f Pure _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(YbP fuel f Pure _ _ _ _ L(set_locals ls(dec_clock s))z _ C B).
Qed.

Lemma YiU7 {F} es q:@YCz F q ->
@YaVd F(Seq(Call(Some(None,None))(strlit "charge_gas")es)q).
Proof.
intros Safe s t err C E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Call _ _ _,s))as[[r|]z]eqn:Call.
- injection E as -> <-.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;destruct(extra.OPT_MMAP _ _)as[vs|]in Call;[|discriminate Call].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(evaluate(_,set_locals ls(dec_clock s)))as[[o|]u]eqn:Body in Call;[destruct o|];try discriminate Call.
+ destruct(negb _)in Call;discriminate Call.
+ injection Call as -> -> <-;exact(Yafp(set_locals ls(dec_clock s))u _ err C Body).
- exfalso;exact(Safe z t err(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)E).
Qed.
Theorem YcXQ {F}:@YaVd F(Yh guestFn_charge_with_memory).
Proof.
apply(Yfq9 _ _ _ _ _ 12);[vm_compute;reflexivity|].
apply(Yfq9 _ _ _ _ _ 1);[vm_compute;reflexivity|].
apply YiU7, (Yzt _(@YmM F 6));vm_compute;reflexivity.
Qed.
End Qajr.

Module Qaf5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Qch7 Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import QaiW Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.

Import Qdqu Qajr Qhw Qab QeT QJ Qag QaV.
Lemma YbDW {F}(s:state 64 F)args p ls rt:
mapped s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
p=Yh guestFn_charge_with_memory /\ exists base a b c d h i j k:word 64,
FLOOKUP ls(strlit "base")=Some(ValWord base) /\
FLOOKUP ls(strlit "start")=Some(YiK a b c d) /\ FLOOKUP ls(strlit "size")=Some(YiK h i j k).
Proof.
intros M(vs & Args & Look & _).
assert(Fn:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,One)=shape_of ?v |- _=>destruct v as[[base]| |];try discriminate H end.
repeat match goal with H:snd(_,YgM)=shape_of ?v |- _=>
let a:=fresh "a" in let b:=fresh "b" in let c:=fresh "c" in let d:=fresh "d" in
destruct(YH2 v(eq_sym H))as(a & b & c & d & ->);clear H end.
split;[reflexivity|];do 9 eexists;repeat split;reflexivity.
Qed.
Lemma Ya6j {F}(origin s t:state 64 F)ev rec args p ls rt r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ydo origin s ev rec ->
Yab s ev ->Y7 s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Ydo origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena Enter Run Flow.
destruct(YbDW s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(proj2(YkPx origin entry t rv ev rec base a b c d h i j k M Fr Buf Gap Bank Arena Base Start Size Run)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YqN origin s t ev rec(YcXQ entry t ex(proj1 M)Run)Bank).
Qed.
Import QoH Qet.
Lemma YfxI {F}(s t:state 64 F)ev rec args p ls rt r:
mapped s ->YG ev ->Yik s ev rec ->Y7 s ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yik t ev rec.
Proof.
intros M Fr(St & Buf)Arena Enter Run Flow.
destruct(YbDW s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(en:=set_locals ls(dec_clock s))in Run.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct(Yeg6 en t rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_ & Layout & Stack);split;assumption.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YrU s t ev rec(YcXQ en t ex(proj1 M)Run)(conj St Buf)).
Qed.
End Qaf5.

Module QMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QBl QahI QUt QgS Qbh QiY Qj6.
Import Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.

Import QaiW QbQ Qaw QabE QcK QbA QEi QmJ QZ QeN.
Definition YbuI:=match Yh guestFn_op_mload with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Yakh:=match YbuI with Seq _ q=>q|_=>Skip end.
Lemma YjIV:Yd9(effect_function Yyp 8)Yakh=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YjIU {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Ya0 s ev rec ->Yab s ev ->Y7 s ->
evaluate(Yh guestFn_op_mload,s)=(Some(panSem.Return rv),t) ->
spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Live Buffer Arena Run.
change(evaluate(DecCall(strlit "start")YgM(strlit "stack_pop")[]YbuI,s)=(Some(panSem.Return rv),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & mid & last & _ & Look & Pop & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YEh Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct Live as(V & Cur & Empty & St).
destruct(YBw en ev 16 M Fr V ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(YatR en mid ev(Some(panSem.Return val))M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
assert(Gx:globals x=globals s)by exact G.
assert(Sx:Ya0 x ev rec).
{ unfold Ya0,YD,Ybd in *;rewrite Gx;auto. }
assert(Ax:Y7 x)by exact(YacU s x(eq_sym Gx)Arena).
assert(Mx:mapped x)by exact(YP _ en _ _ Pop M).
assert(Slots:forall i,List.In i[24;32;40;64;192] ->memory x(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i In;apply Cells;intro Eq;apply Ydg in Eq;
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try reflexivity;discriminate. }
assert(Bx:Yab x ev).
{ unfold Yab,Y8 in *;cbn zeta in *;rewrite Gx,!Slots by(cbn;auto 8);exact Buffer. }
assert(Bal:spendable x ev=spendable s ev).
{ unfold spendable,Qbh.Ybh,Yj;rewrite !Slots by(cbn;auto 8);reflexivity. }
destruct(Yp5 _ _ _ _ _ _ Body)as(args & pc & ls2 & sh & v & post & Args & Lookup & Charge & End).
change(evaluate(Yakh,set_locals(locals x)post)=(Some(panSem.Return rv),last))in End.
cbn[extra.OPT_MMAP eval]in Args;change(locals x)with(locals s |+ (strlit "start",val))in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_ && _)%bool eqn:Ok in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,YgM)=shape_of val |- _=>destruct(YH2 val(eq_sym H))as(a & b & c & d & ->)end.
lazymatch type of Charge with evaluate(_,?q)=_=>set(entry:=q)in Charge end.
destruct(YeIW entry post v ev rec(n2w 3)a b c d(n2w 32)(n2w 0)(n2w 0)(n2w 0)
Mx Fr Bx Sx Ax eq_refl eq_refl eq_refl Charge)as(Pay & Placed).
pose proof(YbuX Yakh(set_locals(locals x)post)last ev rec 8 _ YjIV
(YP _ entry _ _ Charge Mx)Fr Placed End Logic.I)as(_ & Eq).
change(spendable last ev=spendable post ev)in Eq.
change(spendable post ev+3<=spendable x ev)in Pay.
change(spendable last ev+3<=spendable s ev);lia.
Qed.

Import Que QgZ Qrd.
Theorem YgpW {F}(s t:state 64 F)(b:word 8)price ev rec:
w2n b=81 ->mapped s ->YG ev ->Ya0 s ev rec ->Yab s ev ->Y7 s ->
Ysm s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr St Buf Arena(pc & z & rv & Pc & Fetch & Grade & Body & End).
set(en:=YaY(Ybj(Ya2 s)pc)(w2w b))in Body.
assert(Route:exists cost,YfR(w2w b:word 64)dispatcher=Some(cost,Some(YkV(strlit "op_mload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;vm_compute;eexists;reflexivity. }
destruct Route as(cost & R);destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
destruct(Yakn _ _ en z rv(proj1 M) (YwS _ _ Fn)Body)as(v & last & E & Mem & G).
pose proof(YjIU(set_locals FEMPTY(dec_clock en))last ev rec v M Fr St Buf Arena E)as Debit.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qbh.Ybh,Yj;rewrite Mem;exact Debit.
Qed.
End QMz.

Module QL4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA QEi.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QPL QahU Qa1.
Import Qd1 Qaf2 Qer QeL QaiD.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QuN QahV QgZ Que QCW QgS.
Import Qbv.
Import QHj QI4 Q6P QhE Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

 
Lemma YbDC input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->scratchStart<=w2n a ->
YdX QG.entry_call start(fun x=>cellP x ev rec a v)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,Yd9(effect_function YcE 2)p=true ->YdX QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(YZZ p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Ba & Old).
split;[exact(proj1(Y4n x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(YET x y ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply YaC6;[exact Same| |].
- apply(YBk _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YadS.
+ apply Ord;vm_compute;reflexivity.
+ refine(Ychs input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(YZZ Yacl u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good ||contradiction)).
Qed.

Import QhH Qel QTx Qb8 Qbv.
 
Theorem Ybu5 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdX QG.entry_call start(fun x=>cellP x ev rec a(memory s a))body ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yen ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Import Qzr QcO QeX QaR QeJ QbS Qfq.
 
Theorem YhT3 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
apply(YcGK a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Rt.
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yan=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:Yer a op)by(left;right;right;right;left;reflexivity).
exact(proj1(YbL6 a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)).
- exact(proj2(Yamj input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Out Hand Ba.
exact(Ybu5 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YbDC input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hand(conj Sx(conj Ba eq_refl))Call).
Qed.

Import QBm Qjz QqM QDE.
 
Lemma YxU {F}(s:state 64 F)ev rec hp a:
YAO s ev rec ->YG ev ->Yo s hp ->YdW s ev a ->
w2n a+8<=w2n hp \/(w2n rec+104<=w2n a /\w2n a<w2n ev /\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y28 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;exact H|].
destruct(YbXy s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;exact H2|right;left;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Lemma YhTW input ctxt s0 k ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->w2n rec+104<=w2n ev ->
YdX QG.entry_call start(fun x=>placeP x ev rec l)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,Yd9(effect_function YcE 2)p=true ->YdX QG.entry_call start P p).
{ intros p Ch x r y At(W & Pl & L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YXv p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YbQI p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Pl & L88).
assert(Sl:forall i,i<=232 ->Yj y ev i=Yj x ev i)by exact(YET x y ev Fr K).
split;[exact(proj1(Y4n x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply YaC6;[exact Same| |].
- apply(Y1I _ start ev rec l M Fr Gap _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YadS.
+ apply Ord;vm_compute;reflexivity.
+ refine(Ychs input ctxt s0 k P D Same Scr _).
intros u z r Mu(W & Pl & L88)Push Good.
assert(Ch:Yd9(effect_function YcE 2)Yacl=true)by(vm_compute;reflexivity).
assert(Fl:YaU r)by(destruct r;exact Good ||contradiction).
split;[exact(YXv Yacl u z ev rec 2 r Ch Mu Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Push Fl)|].
exact(YbQI Yacl u z ev rec l 2 r Ch Mu Fr Gap W Pl L88 Push Fl).
Qed.

 
Theorem Ygs9 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdX QG.entry_call start(fun x=>placeP x ev rec l)body ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import Qt3 QMF QnQ Qf7 QK1.
 
Theorem YefM input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->
xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
destruct(Ygs9 input ctxt s0 k a out ev rec l _ _ _ D R Fn(YhTW input ctxt s0 k ev rec l D Fe Gap)Site Fetch M Fe Gap
(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yan=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:Yer a op)by(left;right;right;right;left;reflexivity).
destruct(YEK a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(proj2(Yamj input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
Ytw a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:Yls ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(Ybu5 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YbDC input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(YF1 a p q b len x(Yev a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold Yo in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
Qed.
End QL4.

Module QaiE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QBl QahI QUt QgS Qbh QiY Qj6.
Import Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.

Import QaiW QbQ Qaw QabE QcK QbA QEi QmJ QZ QeN.

Import Qaf5 Qagw Qaf2 QMz Q7J QHj Qjf Qb8 Qgw Qd1.
Definition YbuJ:=match YbuI with Seq p _=>p|_=>Skip end.
Lemma YjIN {F}(origin x t:state 64 F)ev rec r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Ydo origin x ev rec ->
Yab x ev ->Y7 x ->
evaluate(YbuI,x)=(r,t) ->YaU r ->Ydo origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena E Flow.
change(evaluate(Seq YbuJ Yakh,x)=(r,t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Charge:forall o z,evaluate(YbuJ,x)=(o,z) ->YaU o ->Ydo origin z ev rec).
{ intros o z;apply(YbXU(fun y=>Ydo origin y ev rec)(fun a b=>YqN origin a b ev rec)).
intros b ls sh result u Enter Body Good;exact(Ya6j origin x u ev rec _ b ls sh result M Fr Gap Bank Buf Arena Enter Body Good). }
destruct(evaluate(YbuJ,x))as[[res|]z]eqn:C in E.
- injection E as <- <-;exact(Charge _ z C Flow).
- pose proof(Charge _ z C I)as Bz;pose proof(YP _ x z _ C M)as Mz.
refine(YcIi Yakh z origin ev rec(fun _=>false)8 Mz Fr Gap ltac:(intros q H;discriminate H)
Yakh _ z r t(reached_root _ _)Bz E Flow).
apply YbD2;vm_compute;reflexivity.
Qed.
Theorem YjIM {F}(origin s t:state 64 F)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ydo origin s ev rec ->
Yab s ev ->Y7 s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->
YaU r ->Ydo origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena.
change(evaluate(DecCall(strlit "start")YgM(strlit "stack_pop")[]YbuI,s)=(r,t) ->YaU r ->Ydo origin t ev rec).
apply(Yec8(fun y=>Ydo origin y ev rec)(fun a b=>YqN origin a b ev rec)).
intros b ls rt Enter;pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YEh Look)as ->.
set(node:=DecCall(strlit "start")YgM(strlit "stack_pop")[]YbuI).
split.
- intros v u z o Pop End Flow.
assert(Bu:Ydo origin u ev rec).
{ exact(YjI node s origin ev rec node(strlit "stack_pop") []M Fr Gap eq_refl
(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Bank Enter Pop I). }
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
pose proof(proj1(proj1(proj1 Bank)))as V.
destruct(YBw en ev 16 M Fr V ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en u ev sp v V Read Pop)as(G & _ & Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:Yab x ev).
{ unfold Yab,Y8 in *;cbn zeta in *;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply Ydg in Eq;try reflexivity;discriminate);exact Buf. }
exact(YjIN origin x z ev rec o(YP _ en u _ Pop M)Fr Gap
(YqN origin u x ev rec eq_refl Bu)Bx(YacU s x(eq_sym Gx)Arena)End Flow).
- intros ex u Pop;exact(YjI node s origin ev rec node(strlit "stack_pop") []M Fr Gap eq_refl
(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Bank Enter Pop eq_refl).
Qed.
End QaiE.

Module Qaet.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY Qbe.
Import Qr0 QrD Qrz QgM QqO QhY Qak QqL Qdr QkV QcZ Qbq Qhz QhS QZ.
Local Opaque Yi evaluate.
Import QaRO QUt Qbh QgS.
Import QaQr QbQ Qet.
Import Q35 QLI QabE Qaw.
Import QaOz QaNR Qacn QaK Qac.
 
Theorem YhYL {F}(s t:state 64 F)rv ev(mem len cap fp sp base:word 64)a b c d h i j k:
mapped s ->YG ev ->YD s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
Yj s ev 24=Word mem ->Yj s ev 32=Word len ->Yj s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
scratchStart<=w2n mem ->Y7 s ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\
(Y7 s ->Yab s ev ->Yab t ev) /\
(Y7 s ->Y7 t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Floor Arena0 Run.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(Yeei s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yp5 _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Yjz))as[->|NE];[eexists;reflexivity|].
destruct(Y8g aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydf _(YbP 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
pose proof(YaGa gen z2 ev tot v2(YP _ aen z _ Add Mm)Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord Yjz))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in *;change(w2n Yjz)with 18446744073709551615;lia.
- destruct(Y8g aen z base f(ValWord tot)Ha Hb Add NE)as(sum & Eq & Ext);injection Eq as <-;lia. }
destruct(YI8 gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(Yp5 _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(YcX,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YP _ gen z2 _ Cr2(YP _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YD een ev)by(unfold YD;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(YeM5 een z3 ev mem len cap dl fp sp(Some(panSem.Return v3)) (proj1 Me)E X);
try exact Cr3;try assumption;try(rewrite Ge;assumption);
try(unfold Yj;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/ o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z3 addr=memory een addr).
{ pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
destruct(classic(dl=n2w 0))as[Z|NZ].
- subst dl;intros addr _;pose proof(YdfN een z3 _ X Cr3)as Zf.
change(memory(Yl z3)addr=memory(Yl een)addr);rewrite Zf;reflexivity.
- assert(Bm:Yj een ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;unfold Yj;rewrite Ne by auto;exact Mem).
assert(Ln:Yj een ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;unfold Yj;rewrite Ne by auto;exact Len).
assert(Cp:Yj een ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;unfold Yj;rewrite Ne by auto;exact Cap).
assert(Sz':Ya een(strlit "expand_by")(n2w(w2n dl)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n dl)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
assert(Ae:Y7 een)by exact(YacU s een(eq_sym Ge)Arena0).
assert(Fe:FLOOKUP(globals een)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Se:FLOOKUP(globals een)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Ge;exact Sp).
destruct(N.le_gt_cases(w2n len+w2n dl)(w2n cap))as[Within|Grow].
+ assert(Lim:w2n mem+w2n cap<=w2n ev)by lia.
exact(proj1(Yd5D een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)v3 Me Fr E Bm Ln Cp Sz' NZ' Floor Within Lim Cr3)).
+ assert(Safe:w2n len+w2n dl+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(YdxP een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)fp sp v3 Me Fr E Ae Bm Ln Cp Sz' NZ' Fe Se Order Before Floor Fit Grow Safe Cr3)). }
destruct(Ybj1 _ _ _ _ Tail4)as(Mt & Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qbh.Ybh,Yj;rewrite Mtl,Elast.
change(spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qbh.Ybh,Yj.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qbh.Ybh,Yj in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qbh.Ybh,Yj;lia.
- split.
{ intros Arena Buffer.
apply(Yej z3 t ev).
- unfold Yx;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(Ydkt een z3 ev dl v3 fp sp Me Fr E
(YacU s een(eq_sym Ge)Arena)_ _ Order Before _ X ltac:(lia)Cr3).
+ now rewrite Ge.
+ now rewrite Ge.
+ apply(Yio s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(YacU z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(YacU s een(eq_sym Ge)Arena). }
split.
+ intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(YbGr een z3 key v3 Key(proj1 Me)Cr3);now rewrite Ge.
+ split.
* intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
* intros addr Small;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Low by exact Small.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
change(memory z2 addr=memory s addr);rewrite Mz2;[now rewrite Mgen| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qaet.

Module QX0.
Import Base.
Import panSem.
Import Qad QME QaR.

Theorem Yp6 {F}(s:state 64 F)bs tx msg fence first left right:
YZ s bs tx msg fence first left ->
YZ s bs tx msg fence first right ->
YZ s bs tx msg fence first(fun b len=>left b len \/right b len).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Group & Unique & Bounds)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold Yo in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(YuV s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|I];[apply Bounds|apply Bounds'];assumption]].
split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len d size[L|R0]Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)b len d size R0 Seg)].
Qed.
End QX0.

Module Qb9J.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qaj QQ Qah QaU Qc8 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPr QbGn Qnz Qbk QcF Qbe Qao QJ QiU Qom QbL QaV.
Import Qez Qawa QR6 Qby Qba Qfz QaS Qb4 Q6C Qnf Qdl Qmt Qbz Qau Qkq QaL.
Definition Y4C:=match Yh guestFn_op_tload with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition Yfj4(p:prog 64):=match p with
|Dec k One(Var Global key) (Seq(panLang.Call _ f[Var Local va;Var Local dest])_)=>
bool_decide(k=strlit "key") &&bool_decide(key=strlit "evm_key_buf") &&bool_decide(f=strlit "u256_to_be32") &&bool_decide(dest=strlit "key")
|_=>false end.
Definition YecP f:=YbUp f &&
negb(existsb(fun k=>bool_decide(f=k))(map strlit["op_dispatch";"op_sload";"op_sstore";"op_tload";"op_tstore"])).
Example word_key_after_init:
forallb(cut_entry Yd6 Yfj4 YecP)(functions guestAst)=true /\
Ye0 Yd6 Yfj4 YecP QG.entry_call=true /\
Ye0 Yd6 Yfj4 YecP Y4C=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygbn input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Y4C s ->
exists kb sk,FLOOKUP(globals s)Yd2=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
w2n sk+52<=scratchStart /\forall p x,reached Y4C s p x ->FLOOKUP(globals x)sk_key=Some(ValWord sk).
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct word_key_after_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Reach)as Cs.
destruct(Ygau input ctxt s0 k st D Reach)as(bs & kb & Al & B & Key & Space).
destruct(YaBQ input ctxt s0 k st D Reach)as(hp & Heap & Hi & base & tab & B0 & _ & _ & Gap & Fit & _).
rewrite B in B0;injection B0 as <-.
destruct(YcUj start st M(Yad _ _ _ D)Reach)as(sk & Sk & hp2 & H2 & SkEnd & Hi2).
change(w2n Yy)with scratchStart in Hi,Hi2.
exists kb,sk;split;[rewrite(proj2(Yam _ _(proj1(proj2(proj2 evm_startup_checks)))Yec st _ s Cs eq_refl From));exact Key|].
split;[lia|split;[lia|]];intros p x At;destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(Yam _ _ Keeps _ st _ x Cs Stable(Yn _ _ _ _ _ _ From At)));exact Sk.
Qed.
End Qb9J.

Module QcFE.
Import Base Classical.
Import list.
Import alist.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qaj QQ Qah QaU Qc8 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPr QbGn Qnz Qbk QcF Qao QJ QiU Qom QbL QaV.
Import Qez Qawa QR6 Qba Qfz QaS Qb4 Q6C Qau Qkq QaL.
Import Qam QU Qla Qa3 QDo Qbr Qb9J Qdl ProtectedGlobal Qbz Qag QeL Qbe Qer QaY Qnf Qmw Qis QaQ7 QhF Qmt Qj6.
Definition YdVA {F}(x z:state 64 F):=globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Lemma YlCn {F} root(start:state 64 F)sk x p ls rt args o z:
mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->
forall site,reached root start site x ->QJ.entry_call x(strlit "get_transient_storage")args p ls rt ->
YJ site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
YdVA x z.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in *.
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(Yh guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]. }
set(P:=YdVA x).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _(G & W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:Yd9 skcall(Yh guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(YtX root start P T _ _ M _ Ch en o z At(conj eq_refl(fun _ _=>eq_refl))Run _).
- intros q f argv Selected Calls s b l sh r t Reach(G & W)Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(YN _ _(proj1 M)_ _ Reach)as Cs.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv & _ & Ll & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+ destruct(Yjn entry t sk ret Cs(Key q s Reach)ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Body)as(Gl & Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by(right;lia);exact(W a A)].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YjP _(Yju 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity)entry t _ Cs Body).
- destruct o;exact Good ||contradiction.
Qed.

Lemma Yhh9 {F}(e u:state 64 F)q args kb:
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach Y4C e q u ->YJ q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof. intros G R Here;unfold Y4C in R;cbn[Yh guestFn_op_tload body]in R;kb_finish R Here G. Qed.
Lemma YlyT {F}(e x z:state 64 F)q args p ls rt r kb:
code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach Y4C e q x ->YJ q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YdVA x z.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(YcV _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(Yhh9 e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:Ya entry YNh kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaSo entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl & W).
split;[exact Gl|intros addr High;apply W;right;lia].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
End QcFE.

Module QbGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qau Qaj Qdq QiM QpA Q6P QEi QgS Qbh.
Import QaiV Qbv Qbe QOh QaY Ql4 Qrq Qail QPL QahU Q7J Qa1 QgZ.
Import QsG QpG Qgw QJR Qjf Qd1 Qaf2 Qer QeL QaiD.
Import QHj QcFE Qb9J QaQ7 Qis Qa3 Qmw Qag Qbz.
Definition Yffo f:=Yyp f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example transient_tail_checked:YeM Ysa Yffo Y4C=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YcD9 input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,Yx y=Yx x ->P x ->P y) ->
(forall x y,YdVA x y ->P x ->P y) ->
(forall s,mapped s ->forall site f args,Yyp f=true ->YJ site f args ->YcC Y4C s P site f args) ->
YdX QG.entry_call start P Y4C.
Proof.
intros D start Same Scratch Neutral s r z At Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbn input ctxt s0 k s D At)as(kb & sk & Kb & Fit & SkFit & Sk).
refine(YaAd Y4C s P(fun x y H _ _=>Same x y H)Yffo _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+ apply YsG;exact(Neutral s Ms site f args Ch Here).
+ apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(YlyT s x y site args p ls rt o kb(proj1 Ms)Kb Fit Reach Here En Run Good)Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(YlCn Y4C s sk x p ls rt args o y Ms SkFit Sk site(Yac _ _ _ _ Reach)En Here Run Good)Px).
Qed.
Lemma YlyK input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->w2n rec+104<=w2n ev ->
YdX QG.entry_call start(fun x=>Ydo origin x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>Ydo origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ord:forall p,Yd9(effect_function YcE 2)p=true ->YdX QG.entry_call start P p).
{ intros p Ch. apply(YcIi _ start origin ev rec(fun _=>false)2 M Fr Gap ltac:(intros q H;discriminate H)).
apply YbD2;exact Ch. }
apply YaC6;[exact(fun s t=>YqN origin s t ev rec)| |].
- apply(YjI _ start origin ev rec _(strlit "stack_pop") []M Fr Gap eq_refl);split;reflexivity.
- apply YadS.
+ apply Ord;vm_compute;reflexivity.
+ refine(YcD9 input ctxt s0 k P D(fun x y=>YqN origin x y ev rec)_ _).
* intros x y(G & H);exact(Y4n origin x y ev rec Fr Gap G H).
* intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key & Member & Id);apply bool_decide_spec in Id;subst key.
apply(YjI _ x origin ev rec site f args Mx Fr Gap);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Lemma Yfeq input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_tload)s ->mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(Yh guestFn_op_tload,s)=(Some(panSem.Return rv),t) ->spendable t ev+100=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=Yafq(strlit "charge_gas")(n2w 100)Y4C).
change(evaluate(DecCall(strlit "kv")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(Yb6x _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(YchT _ start(n2w 100)Y4C x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@YbzT HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps((V & Cur & Empty & Stack) & Bal);split;[|rewrite(Ye5o x1 x2 ev Fr Keeps);exact Bal].
unfold Ya0,YD,Ybd in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(YET x1 x2 ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YcD9 input ctxt s0 k P D(fun x z=>Yccl x z _ _ _)_ _ y _ u Reach(conj Sy eq_refl)End I)).
- intros st z0(G & H);exact(Scratch st z0 G H).
- intros st Match;exact(YbKw Y4C st ev rec(spendable y ev)Match Fr).
Qed.
End QbGs.

Module QSC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QHj QuN QahV QgZ Que QCW QgS.
Import QI4 QbGs.
Import QaiE QMz QbQ Qaw.
Theorem YaIB {F}(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w 81)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros Fetch M Fr Gap Live Buf Arena Call.
apply(Y3o s t ev rec(n2w 81)Fetch M Fr Gap);[|exact Call].
set(en:=YaY s(n2w 81));intros z r Run Good.
assert(Route:exists c,YfR(n2w 81)dispatcher=Some(c,Some(YkV(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(Yx6 en z _ _ _(fun x=>Ydo s x ev rec)r Route(YwS _ _ Fn)eq_refl M(fun x y=>YqN s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YjIM s(set_locals FEMPTY(dec_clock en))y ev rec o M Fr Gap(conj Live(fun _ _=>eq_refl))Buf Arena Body);destruct o;exact Flow ||contradiction.
Qed.
End QSC.

Module Q1l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qeg QbJL Qdq QiD Q5c.
Import QcXX QaO QZS QbL QhF Qom Qbb Qcq Qa9.
Import QQB QtO QhE Qk5 Q6P Qel QhH QTx Qb8 QiU QCW QaK Qmv Qba.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YhB0 {F}(start s:state 64 F)ev rec a v bs site f args:
mapped start ->reached QG.entry_call start Yz s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
Ya17 f=true ->YJ site f args ->YcC Yz s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(YBk Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YW7 en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YW7 en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Ba & Old).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(proj2(YW7 en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.

Lemma YhB1 {F}(start s:state 64 F)ev rec l bs site f args:
mapped start ->reached QG.entry_call start Yz s ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
Ya17 f=true ->YJ site f args ->YcC Yz s(fun x=>placeP x ev rec l)site f args.
Proof.
intros M Root Fr Gap Bs Lb Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(Y1I Yz s ev rec l Ms Fr Gap site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YW7 en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YW7 en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Pl & L88).
split;[exact(proj1(Y4n x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(YET x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YET x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(YET x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem YaTf {F}(start s t:state 64 F)ev rec a bs op:
mapped start ->reached QG.entry_call start Yz s ->YaiF op=true ->eval s Yan=Some(ValWord op) ->
YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->Yen ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YaiF,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(YtX Yz s P Transport _(Yoq _ _ P Transport Ya17
(fun site f args B H=>YhB0 start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem YdhU {F}(start s t:state 64 F)ev rec l bs op:
mapped start ->reached QG.entry_call start Yz s ->YaiF op=true ->eval s Yan=Some(ValWord op) ->
YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros M Root Check Fetch Fr Gap Bs Lb Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YaiF,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(YtX Yz s P Transport _(Yoq _ _ P Transport Ya17
(fun site f args B H=>YhB1 start s ev rec l bs site f args M Root Fr Gap Bs Lb B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.


Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4.
Import Qaq Qcq QaG QaA Qf8 Qaz Qbc QjW.
Import QpP.
Import QaR QX0 Qh5 Qbm Qbf QaiT QaT.
 
Lemma YhB3 {F}(s t:state 64 F)bs tx msg fence first owns P:
YZ s bs tx msg fence first owns ->YZ s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaC]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall hp,Yo s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
YZ t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Kh Kb Kt Dom Byte Fields W0.
pose proof(Yp6 s bs tx msg fence first owns P Ro Rp)as RU.
apply(Yd4 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yo in *;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(Ydcm s hp r bs b len Ready Seg Away).
pose proof Ready as(Base & Width & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' & Pos & End').
apply W;unfold YA in *;lia.
Qed.
Import QsU Qvn Qdq QiM Qdj Qih QQ QG QN QT Qaj Qau QJ Qad Qae.
Import Parameters.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 QdX Qcf Qa2 Qom QiU QY Qap QZ Qbq Qbv Qab Qaa Qac Qag Qak Qay Qam QU Qah ProtectedGlobal QaE QaK Qa1 Qaf QaV Qbp Qar Qca QaP Qbz Qci Qao.
Import Qash.
 
Theorem Ybbm {F}(start s t:state 64 F)ev rec op bs:
mapped start ->reached QG.entry_call start Yz s ->YaiF op=true ->
eval s Yan=Some(ValWord op) ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n bs+72<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(YcOG s t ev rec _(w2n bs+72)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>YbVC s x ev rec(w2n bs+72)).
intros z r Run Good.
refine(Ybo4 Yz s P
(fun x y D0 _ _=>Ydl9 s x y ev rec(w2n bs+72)D0)Ya17 _ Ms 5 op
(YaY s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(YCm Yz s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(YN _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YW7 en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G & _).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(YW7 en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->Yj u ev off0=Yj x ev off0).
{ intros off0 H;unfold Yj;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold YD in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qaq Qjz QeX QeJ Qfq QbS.
Import SourceSemantics.
 
Lemma Yae4(ev rec x:word 64):
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
Yls ev rec x /\Yen ev rec x /\scratchStart<=w2n x.
Proof.
intros Fe Low Gap X.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
split;[|split;[split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]|exact Sa]].
split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
Qed.

 
Theorem YeaA input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->YaiF op=true ->YYo op=true ->
eval a Yan=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YdhU start a out ev rec l bs op Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(Ybbm start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
pose proof(proj2(YRA input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(YaTf start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Import Qcq.
 
Theorem YhB2 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->YaiF op=true ->YYo op=true ->
eval a Yan=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(Yz,a)=(None,out) ->
(exists P,YZ a bs tx msg fence first P /\P(n2w 88)(w2n bs+80-88)) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P & Rp & Pfx)C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(Ybbm start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YcGK a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YhB3 a out bs tx msg fence first owns P Ro Rp Pfx);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(Cls:Yls ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:Yen ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:Ytw a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;left;lia).
exact(YaTf start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
+ intros hp Hp addr A1 A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
exact(Wint addr ltac:(lia)ltac:(lia)).
- exact(proj2(YRA input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
exact(YaTf start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hand Bs Lb Rm(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Q1l.

Module QoI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA QEi.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QPL QahU Qa1.
Import Qd1 Qaf2 Qer QeL QaiD.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QuN QahV QgZ Que QCW QgS.
Import Qbv.
Import QHj QI4 Q6P QhE Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QahI QUt QgS Qbh QiY Qj6.
Import Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.

Import QabE QcK QbA QEi QmJ QZ QeN.

Import Qagw Qaf2 QMz Q7J QHj Qjf Qb8 Qgw Qd1.

Import QL4 QaiE Qaet Qaf5 QaiW Qajr QbQ Qaw Qk5 QhE QsG QBl Q35 Qni QLs Qsg QzF.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YcYh {F}(s t:state 64 F)ev(P:state 64 F->Prop)r:
mapped s ->YG ev ->YD s ev ->Yab s ev ->Y7 s ->
(forall x y,Yx y=Yx x ->P x ->P y) ->
(forall root site,YJ site(strlit "stack_pop")[] ->YcC root s P site(strlit "stack_pop")[]) ->
(forall x args p ls rt o u,mapped x ->P x ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->P u) ->
(forall x o z,mapped x ->P x ->evaluate(Yakh,x)=(o,z) ->YaU o ->P z) ->
P s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->YaU r ->P t.
Proof.
intros M Fr V Buf Arena Same PopR ChR TailR Ps.
change(evaluate(DecCall(strlit "start")YgM(strlit "stack_pop")[]YbuI,s)=(r,t) ->YaU r ->P t).
apply(Yec8 P Same).
intros b ls rt Enter;pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YEh Look)as ->.
set(node:=DecCall(strlit "start")YgM(strlit "stack_pop")[]YbuI).
split.
- intros v u z o Pop End Flow.
assert(Pu:P u)by exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop I).
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(YBw en ev 16 M Fr V ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en u ev sp v V Read Pop)as(G & _ & Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:Yab x ev).
{ unfold Yab,Y8 in *;cbn zeta in *;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply Ydg in Eq;try reflexivity;discriminate);exact Buf. }
assert(Px:P x)by exact(Same u x eq_refl Pu).
assert(Mx:mapped x)by exact(YP _ en u _ Pop M).
assert(Ax:Y7 x)by exact(YacU s x(eq_sym Gx)Arena).
change(evaluate(Seq YbuJ Yakh,x)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall o' z',evaluate(YbuJ,x)=(o',z') ->YaU o' ->P z').
{ intros o' z';apply(YbXU P Same).
intros b' ls' sh result u' Enter' Body Good;exact(ChR x _ b' ls' sh result u' Mx Px Bx Ax Enter' Body Good). }
destruct(evaluate(YbuJ,x))as[[res|]z']eqn:C in End.
+ injection End as <- <-;exact(Charge _ z' C Flow).
+ pose proof(Charge _ z' C I)as Pz;pose proof(YP _ x z' _ C Mx)as Mz.
exact(TailR z' o z Mz Pz End Flow).
- intros ex u Pop;exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop eq_refl).
Qed.

 
Lemma YbDU {F}(x u:state 64 F)ev rec args p ls rt o:
mapped x ->YG ev ->Ya0 x ev rec ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->
Ya0 u ev rec /\(forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals x)k) /\
(forall top,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord top) ->forall a,w2n top<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) /\
(forall a,w2n a+8<=scratchStart ->memory u a=memory x a).
Proof.
intros M Fr St Buf Arena Enter Run Flow.
destruct(YbDW x args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(entry:=set_locals ls(dec_clock x))in Run.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof St as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
pose proof Buf as(fp' & Fp' & Floor & Count & Fit);rewrite Fp in Fp';injection Fp' as <-.
destruct(Yeg6 entry u rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_ & _ & Su).
destruct(YhYL entry u rv ev(Y8(memory x)ev 24)(Y8(memory x)ev 32)(Y8(memory x)ev 40)fp top base a b c d h i j k M Fr V Base Start Size
(Ybo _ _ _)(Ybo _ _ _)(Ybo _ _ _)Fp Sp Fit Order Count Before Floor Arena Run)as(_ & _ & _ & Keys & High & Low).
split;[exact Su|split;[exact Keys|split;[|exact Low]]].
intros top' Sp' addr A N32 N40 N64 N184;rewrite Sp in Sp';injection Sp' as <-;exact(High addr A N32 N40 N64 N184).
- change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YcXQ entry u ex(proj1 M)Run)as E.
split;[exact(YhF x u ev rec E St)|split;[intros k0 _;rewrite(f_equal snd E:globals u=globals x);reflexivity|split]].
+ intros top _ addr _ _ _ _ _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
+ intros addr _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
Qed.

 
Lemma YaF9 {F}(x u:state 64 F)(ev rec top:word 64)(q:N):
YG ev ->w2n rec+104<=w2n ev ->w2n top<=w2n rec ->q<=232 ->q<>32 ->q<>40 ->q<>64 ->q<>184 ->
(forall a,w2n top<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) ->
Yj u ev q=Yj x ev q.
Proof.
intros Fr Gap Tr Q N32 N40 N64 N184 Hu.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
unfold Yj;apply Hu;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
Qed.

Lemma YjIP {F}(e y:state 64 F)ev rec a v o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab e ev ->Y7 e ->cellP e ev rec a v ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(YcYh e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(YBk root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W & Ba & Old)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(Ya6j x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(YaF9 x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YaF9 x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+ rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(YZZ Yakh x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.

Lemma YjIS {F}(e y:state 64 F)ev rec l o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->placeP e ev rec l ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaU o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YcYh e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live Run Flow).
- intros root site Here;exact(Y1I root e ev rec l M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W & Pl & L88)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(Ya6j x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(YaF9 x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YaF9 x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
+ rewrite(YaF9 x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
- intros x o' z Mx(W & Pl & L88)E Fl.
assert(Ch:Yd9(effect_function YcE 8)Yakh=true)by(vm_compute;reflexivity).
split;[exact(YXv Yakh x z ev rec 8 o' Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YbQI Yakh x z ev rec l 8 o' Ch Mx Fr Gap W Pl L88 E Fl).
Qed.


 
Theorem Yctt {F}(s t:state 64 F)ev rec(op:word 64)f body a:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaU o ->cellP y ev rec a(memory s a)) ->
eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yen ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(Yx6 en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem YeL3 {F}(s t:state 64 F)ev rec l(op:word 64)f body:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaU o ->placeP y ev rec l) ->
eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(Yx6 en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

 
Definition YaPx:=map strlit["heap_ptr";"bs";"ts";"ev";"cur_cont";"evm_empty"].
Definition YQI {F}(origin x:state 64 F)ev rec:=
Ya0 x ev rec /\(forall k,List.In k YaPx ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma YaPy {F}(origin x y:state 64 F)ev rec:
Yx y=Yx x ->YQI origin x ev rec ->YQI origin y ev rec.
Proof.
intros D(St & Kx & W);split;[exact(YhF x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma YerY k:List.In k YaPx ->List.In k YOW.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma Yb3W k:List.In k YaPx ->List.In k expansion_global_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma Yb3h {F} root(st origin:state 64 F)ev rec:
mapped st ->YG ev ->forall site f args,YcE f=true ->YJ site f args ->
YcC root st(fun x=>YQI origin x ev rec)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
destruct(YCm root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YerY k I))(Kx k I))(fun a A=>eq_trans(Wu a A)(Wx a A)))).
Qed.
Lemma YjIR {F}(origin e y:state 64 F)ev rec o:
mapped e ->YG ev ->Yab e ev ->Y7 e ->YQI origin e ev rec ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaU o ->YQI origin y ev rec.
Proof.
intros M Fr Buf Arena Live Run Flow.
set(P:=fun x=>YQI origin x ev rec).
assert(T2:forall x z,Yx z=Yx x ->P x ->P z)by(intros x z E;exact(YaPy origin x z ev rec E)).
assert(T4:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z)by(intros x z E _ _;exact(T2 x z E)).
refine(YcYh e y ev P o M Fr(proj1(proj1 Live))Buf Arena T2 _ _ _ Live Run Flow).
- intros root site Here;exact(Yb3h root e origin ev rec M Fr site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(Sx & Kx & Wx)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o' Mx Fr Sx Bx Ax En Ru Fl)as(Su & Ku & _ & Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(Yb3W k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
- intros x o' z Mx L E Fl.
assert(Ch:Yd9(effect_function YcE 8)Yakh=true)by(vm_compute;reflexivity).
exact(YtX Yakh x P T4 _(Yoq _ _ P T4 YcE(Yb3h Yakh x origin ev rec Mx Fr)Mx 8)Mx _ Ch x o' z(reached_root _ _)L E Fl).
Qed.

Lemma YcYi:(exists c,YfR(n2w 81)dispatcher=Some(c,Some(YkV(strlit "op_mload")))) /\
FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Theorem Yb3V {F}(s t:state 64 F)ev rec a:
eval s Yan=Some(ValWord(n2w 81)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yls ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab s ev ->Y7 s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct YcYi as(Route & Fn).
apply(Yctt s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YjIP(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.

Theorem YgpV {F}(s t:state 64 F)ev rec l:
eval s Yan=Some(ValWord(n2w 81)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yab s ev ->Y7 s ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YcYi as(Route & Fn).
apply(YeL3 s t ev rec l(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YjIS(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec l o M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem YbKh {F}(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w 81)) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Ya0 s ev rec ->Yab s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Buf Arena Call;set(en:=YaY s(n2w 81))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YQI s z ev rec).
{ intros z r Run Good;destruct YcYi as(Route & Fn).
apply(Yx6 en z _ _ _(fun x=>YQI s x ev rec)r Route(YwS _ _ Fn)eq_refl M(fun x y=>YaPy s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YjIR s(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec o M Fr Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YaPx)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yie)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4.
Import QaG QaA Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT QaR QX0 Qh5 Qbf Qbm QaT Qcq QSC.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qaq Qjz QeX QeJ Qfq QbS.
Import Q1l.
Local Opaque Yi guestAst evaluate dispatcher.

 
Theorem YbBO {F}(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,YZ a bs tx msg fence first owns ->YZ out bs tx msg fence first owns) ->
YdV a out ev rec ->
(forall x,(w2n x=w2n ev+136 \/(w2n rec+104<=w2n x /\w2n x+8<=w2n ev)) ->scratchStart<=w2n x ->Yls ev rec x ->x<>(ev+n2w 0)%w ->Yen ev rec x ->
Ytw a ev x ->memory out x=memory a x) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W as[W|W];[left;exact W|right;split;nia].
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YAS a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(Yev a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YAS a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Lemma Yb3X {F}(s t:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaC]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall hp,Yo s hp ->forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
YZ t bs tx msg fence first owns.
Proof.
intros Ro Kh Kb Kt Dom Byte Fields W0.
destruct Ro as(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yo in *;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready & Away).
pose proof Ready as(Base & Width & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' & Pos & End').
apply W;unfold YA in *;lia.
Qed.

Theorem YjIW(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
eval a Yan=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Yab a ev ->Y7 a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YgpV a out ev rec l Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(YbKh a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_ & Keys & Wint).
pose proof(proj2(YaIB a out ev rec Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(Yb3V a out ev rec x Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem YjIT(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
eval a Yan=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yab a ev ->Y7 a ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Call C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YbKh a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YbBO a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(Yb3X a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YaIB a out ev rec Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(Yb3V a out ev rec x Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QoI.

Module QOG.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Qac QN QT QmJ Qob QcED.
Open Scope N_scope.

Definition YgV1(test:N->bool)(r:option(result 64)):bool:=
match r with
|Some(panSem.Return(RStruct[Val(Word a);Val(Word b);Val(Word c);Val(Word d)]))=>
test(w2n(Yhb a b c d))
|_=>false
end.



 



Local Opaque evaluate Yi guestAst.
Lemma YkBs {F}(s:state 64 F)test:
YgV1 test(fst(evaluate(Yh guestFn_stack_pop,Yl s)))=true ->
forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(YiK a b c d)),z) ->
test(w2n(Yhb a b c d))=true.
Proof.
intros Check z a b c d Run.
destruct(evaluate(Yh guestFn_stack_pop,Yl s))as[r last]eqn:Test.
destruct r as[r|];[destruct r|];try discriminate Check.
lazymatch type of Test with _=(?res,_) =>
assert(Good:res<>Some panSem.TimeOut)by discriminate;
pose proof(evaluate_add_clock_eq(Yh guestFn_stack_pop)(Yl s)res last(clock(dec_clock s))(conj Test Good))as Lift
end.
change(set_clock(clock(Yl s)+clock(dec_clock s))(Yl s))
with(set_locals FEMPTY(dec_clock s))in Lift.
rewrite Run in Lift;injection Lift as Eq _;subst.
exact Check.
Qed.








Import Parameters.
Import string.
Import mlstring.
Import QbA QZ QaE.
Definition YcGJ {F}(s:state 64 F):N:=
match FLOOKUP(globals s)(strlit "ev")with Some(Val(Word ev))=>w2n(Y8(memory s)ev 40)|_=>0 end.
Lemma Yhwg {F}(s:state 64 F)ev:
YD s ev ->YcGJ s=w2n(Y8(memory s)ev 40).
Proof. intro Ev;unfold YcGJ;rewrite Ev;reflexivity. Qed.
Definition YhGR {F} wide(s:state 64 F) (cur:word 64):=
YgV1(fun off=>(off+(if wide:bool then 32 else 1)<=?w2n cur) || (off+32<=?dimword 64+YcGJ s))
(fst(evaluate(Yh guestFn_stack_pop,Yl s))).
Definition YauD {F} wide(s:state 64 F)(cur gas:word 64):=
w2n gas<18446744073709551615 \/ (if wide:bool then YhGR true s cur=true else True).
Lemma YlL0 {F}(s:state 64 F)ev cur gas:
YD s ev ->
YauD true s cur gas ->w2n gas<18446744073709551615 \/ (forall z a b c d,
evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(YiK a b c d)),z) ->
w2n(Yhb a b c d)+32<=w2n cur \/ (w2n(Yhb a b c d)+32<=dimword 64+w2n(Y8(memory s)ev 40) /\ True)).
Proof.
intros Ev[Low|Checked];[now left|right;intros z a b c d Run].
pose proof(YkBs s _ Checked z a b c d Run)as Fits.
apply Bool.orb_true_iff in Fits;destruct Fits as[Fits|Fits];apply N.leb_le in Fits;[now left|right;split;[rewrite <-(Yhwg s ev Ev);exact Fits|exact I]].
Qed.
End QOG.

Module Qaki.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import QRB Qd3 Qdz QaKt Qiz QfX.
Import SourceSemantics.
Import alignment.
Import QA2 QbN.
Import Qiz QJ.
Import SourceSemantics Parameters.
Lemma Yhsu {F} dst rhs(s t:state 64 F)addr:
mapped s -> eval s dst=Some(ValWord addr) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
sourceBase<=w2n addr<heapEnd.
Proof.
intros M A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s rhs)as[[[v]| | ]|];try discriminate E.
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory s(byte_align addr));destruct(classical_dec _)as[D|];try discriminate E.
apply YaXv;rewrite <-(proj2 M);exact D.
Qed.
Lemma YlTd {F} dst rhs(s t:state 64 F)(base off:word 64):
mapped s -> eval s dst=Some(ValWord(base+off)%w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
heapEnd<=w2n off ->dimword 64<=w2n base+w2n off.
Proof.
intros M A E High;pose proof(Yhsu _ _ _ _ _ M A E)as(_ & Limit).
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap];[|lia].
unfold word_add in Limit;rewrite w2n_n2w,N.mod_small in Limit by exact Small;lia.
Qed.
End Qaki.

Module Qaeg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import asm.
Import extra.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Lemma YkrW {F}(origin en s t:state 64 F)ev rec cur gas q:
mapped en ->YG ev ->YD en ev ->
Yj en ev 32=Word cur ->Yj en ev 64=Word gas ->
YauD false en cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached YaaN en q s ->Yar4 q=true ->
w2n rec+104<=w2n ev ->Ydo origin s ev rec ->Yab s ev ->
evaluate(q,s)=(None,t) ->
Ydo origin t ev rec /\Yab t ev /\ spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark Gap Bank Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeIf en s q ev cur gas M Fr Ev Len Gas Al Limit At Mark)as(-> & len & off & L32 & Off & Bound).
destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Run.
set(mem:=Y8(memory s)ev 24).
assert(B:Yj s ev 24=Word mem)by apply Ybo.
pose proof(YeC s ev 24 mem(proj1(proj1(proj1 Bank)))(Yca s ev 24 Ms Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[Yf3 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Yf3 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct Bound as[Bound|Wrap].
2:{ exact(Yfyd origin s t ev rec(mem+off)%w _ _ Fr Gap Bank Buf Dst(YlR1 origin s ev rec off Bank Buf(YlTd _ _ s t mem off Ms Dst Run Wrap))Run). }
refine(YhPZ origin s t ev rec off _ _ Fr Gap Bank Buf Dst _ Run).
unfold Y8;unfold Yj in L32;rewrite L32;exact Bound.
Qed.
End Qaeg.

Module QBq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import asm.
Import extra.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import Qch7 Qaf5 Qajr QabE Qxl Qd1 Qer Qd6 QeN Qbr QaV Qagw QHj Qcf Qbv QB3 Qam Qa2 QbV ProtectedGlobal Qik QjF Qao Qni QdX Qom QO6 QMz Qag.
Definition Yi2 {F}(origin x:state 64 F)ev rec:=
Ydo origin x ev rec /\Yab x ev /\Y7 x.
Lemma YCq {F}(origin x y:state 64 F)ev rec:
Yx y=Yx x ->Yi2 origin x ev rec ->Yi2 origin y ev rec.
Proof.
intros D(B & P & A);split;[exact(YqN origin x y ev rec D B)|split].
- exact(Yej x y ev D P).
- exact(YacU x y(eq_sym(f_equal snd D))A).
Qed.

Lemma Yhc9 {F}(origin s t:state 64 F)ev rec args p ls rt r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yi2 origin s ev rec ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yi2 origin t ev rec.
Proof.
intros M Fr Gap(Bank & Buf & Arena)Enter E Flow.
split;[exact(Ya6j origin s t ev rec args p ls rt r M Fr Gap Bank Buf Arena Enter E Flow)|].
split;[exact(proj2(YfxI s t ev rec args p ls rt r M Fr(conj(proj1(proj1 Bank))Buf)Arena Enter E Flow))|].
destruct(YbDW s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(en:=set_locals ls(dec_clock s))in E.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct Buf as(fp & Fp & Floor & Count & Fit).
destruct Bank as(( (Ev & _ & _ & b0 & h0 & cap & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & Roof) & _) & _).
rewrite Fp in Fp';injection Fp' as <-.
destruct(YeIV en t rv ev(Y8(memory s)ev 24)(Y8(memory s)ev 32)(Y8(memory s)ev 40)
fp top base a b c d h i j k M Fr Ev Base Start Size(Ybo _ _ _)(Ybo _ _ _)(Ybo _ _ _)
Fp Sp Fit Ord Count Roof E)as(_ & _ & A & _);exact(A Arena).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YacU en t(eq_sym(f_equal snd(YcXQ en t ex(proj1 M)E)))Arena).
Qed.
Definition Ydbv f:=Ydv(map strlit["stack_pop";"pc_add";"charge_with_memory"])f.


Lemma Yhdo {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/ f=strlit "pc_add") ->mapped s ->Y7 s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Y7 t.
Proof.
intros Name M(hp & fp & sp & (Hp & Fp & Sp) & Order) (vs & _ & L & _)E.
rewrite(proj1 M)in L;exists hp,fp,sp;split;[|exact Order].
assert(K:forall key:mlstring,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;refine(Ybw key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
unfold YaL;rewrite !K by(cbn;auto);auto.
Qed.

Lemma Ydbr {F} root(start origin:state 64 F)ev rec site f args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->Ydbv f=true ->YJ site f args ->
YcC root start(fun x=>Yi2 origin x ev rec)site f args.
Proof.
intros M Fr Gap H Here x p ls rt r y At Live Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ymf in H;destruct H as[<-|[<-|[<-|[]]]].
- pose proof Live as(B & Buf & A);split.
+ exact(YjI root start origin ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+ split;[|exact(Yhdo x y _ args p ls rt r(or_introl eq_refl)Mx A Enter E)].
destruct Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh L)as ->.
exact(Ybv4(set_locals ls(dec_clock x))y ev r Mx Fr(proj1(proj1(proj1 B)))E Flow Buf).
- pose proof Live as(B & Buf & A);split.
+ exact(YjI root start origin ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+ split;[exact(Ybzc x y(strlit "pc_add")args p ls rt ev r eq_refl Mx(proj1(proj1(proj1 B)))Enter E Buf)|
exact(Yhdo x y _ args p ls rt r(or_intror eq_refl)Mx A Enter E)].
- exact(Yhc9 origin x y ev rec args p ls rt r Mx Fr Gap Live Enter E Flow).
Qed.

Import Qaeg.
Import QOG.
Lemma YgqH {F}(origin s:state 64 F)ev rec cur gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YD s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD false s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,Yar4 q=true ->forall x res y,reached YaaN s q x ->
Yi2 origin x ev rec ->evaluate(q,x)=(res,y) ->YaU res ->
Yi2 origin y ev rec /\spendable y ev=spendable x ev.
Proof.
intros M Fr Gap Ev L G Fund Align Roof.
intros q Mark x res y At(B & Buf & A)Step Good.
pose proof(YeIf s x q ev cur gas M Fr Ev L G Align Roof At Mark)as(Shape & _).
subst q;pose proof Step as Raw;destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QO6.YdbC x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjP _(Yju 0)YaPA eq_refl x y _(proj1(path_mapped _ _ _ _ M At))Raw). }
subst res;destruct(YkrW origin s x y ev rec cur gas YaPA M Fr Ev
L G Fund Align Roof At Mark Gap B Buf Raw)as(Keep & Layout & GasSame).
split;[|exact GasSame];split;[exact Keep|split;[exact Layout|]].
rewrite(evaluate_eqn(StoreByte _ _))in Step;cbn[evaluate_body]in Step.
repeat match type of Step with context[match ?v with _=>_ end]=>destruct v in Step;try discriminate end;
injection Step as <-;exact A.
Qed.
End QBq.

Module QcFF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qla Qfe Qak QaF QaJ Qbd QmM Qac QHC Qat QaC Qcw Ql4.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Import Qmt Qaki Qiz QaF Qav QA2 Qdr.
Import Parameters.
Lemma YiNz {F}(s t:state 64 F)key w p x tail ret:
mapped s ->Ya s key p ->Ya s w x ->
evaluate(Seq(panLang.Store(Var Local key)(Var Local w))tail,s)=(Some(panSem.Return ret),t) ->
w2n p<heapEnd.
Proof.
intros M A X E;destruct(YcM _ _ _ _ _ _ E)as(u & W & _).
destruct(YbE s u(Var Local key)(Var Local w)p x A X W)as(D & _);rewrite(proj2 M)in D;pose proof(YBS _ D);lia.
Qed.
Lemma Yfoo {F}(s t:state 64 F)key arg p tail ret:
mapped s ->Ya s key p ->key<>strlit "w" ->
evaluate(DecCall(strlit "w")One(strlit "bswap64")[arg]
(Seq(panLang.Store(Var Local key)(Var Local(strlit "w")))tail),s)=(Some(panSem.Return ret),t) ->
w2n p<heapEnd.
Proof.
intros M P Ne E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u & _ & L & Call & Run & _).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(YdkJ _ _ _ Call)as(x & ->).
lazymatch type of Run with evaluate(_,?st)=_=>eapply(YiNz st _ key _ p x);[exact(YP _ _ _ _ Call M)|apply Yav;[congruence|exact P]|apply YaS|exact Run]end.
Qed.
Lemma Yfzg {F} f body(s t:state 64 F)dst value tail ret p:
FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
mapped s ->eval s dst=Some(ValWord p) ->
(forall(u z:state 64 F)rv,mapped u ->Ya u(strlit "p")p ->evaluate(body,u)=(Some(panSem.Return rv),z) ->w2n p<heapEnd) ->
evaluate(Seq(Call(Some(None,None))f[dst;value])tail,s)=(Some(panSem.Return ret),t) ->w2n p<heapEnd.
Proof.
intros Fn M D Bound E;destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & Run).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Bound en z rv M eq_refl Call)end.
Qed.
Lemma Ylih {F}(s t:state 64 F)p rv:
mapped s ->Ya s(strlit "p")p ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;unfold Yh in E;cbn[guestFn_st_be32 body]in E.
lazymatch type of E with evaluate(Seq(StoreByte ?dst ?v)_,_)=_ =>
destruct(Ydl _ _ _ _ _(fun a b r R=>YY6(StoreByte dst v)eq_refl a b _ R)E)as(u & Write & _);
exact(proj2(Yhsu dst v s u p M P Write))end.
Qed.
Lemma Ylii {F}(s t:state 64 F)p rv:
mapped s ->Ya s(strlit "p")p ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P Run;cbv[Yh guestFn_st_be64 body]in Run;fold YcHi in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>destruct(eval s g)as[[[v]| | ]|]in Run end;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(YcHi,s))as[[r|]z]eqn:R in Run.
+ injection Run as -> ->;exact(Yfoo s t(strlit "p")_ p _ rv M P ltac:(discriminate)R).
+ exfalso;exact(YgVu _ _ _ _ _ _ _ _ _ R).
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
eapply(Yfzg _ _ s t(Var Local(strlit "p"))_ _ rv p YbQ4 M P);[intros;eapply Ylih;eassumption|exact Run].
Qed.
Theorem YizJ {F}(s t:state 64 F)p rv:
mapped s ->Ya s YNh p ->evaluate(YauE,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;change(evaluate(Seq YaG8 YdX5,s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaG8,s))as[o u]eqn:H.
pose proof H as H0;cbv[YaG8 YauE Yh guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;try(injection H0 as <- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(Ycfm,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(Yfoo s t YNh _ p _ rv M P ltac:(discriminate)H0)|].
exfalso;cbv[Ycfm YaG8 YauE Yh guestFn_u256_to_be32 body]in H0;refine(YcNs _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as <- <-.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
eapply(Yfzg _ _ s t(Var Local YNh)_ _ rv p Fn M P);[intros;eapply Ylii;eassumption|exact E].
Qed.
End QcFF.

Module QcFG.
Import Base.
Import words.
Import lemmas.
Import Parameters.
Open Scope N_scope.

Lemma YlMv(base off:word 64)cap:
heapEnd<=w2n off ->w2n(base+off)%w<heapEnd ->
w2n off+32<=dimword 64+cap ->w2n(base+off)%w+32<=w2n base+cap.
Proof.
intros Big Mapped Span;pose proof(w2n_lt base)as B;pose proof(w2n_lt off)as O.
unfold word_add in *;rewrite w2n_n2w in *.
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap].
- rewrite N.mod_small in Mapped by exact Small;lia.
- replace(w2n base+w2n off)with((w2n base+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
End QcFG.

Module QcFH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import asm.
Import extra.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QBq QaoY QapG Qmt QhF Qla Qom Qav QaV Qbr Qag.
Local Opaque evaluate Yi guestAst.
Lemma YiPG {F}(origin s t:state 64 F)ev rec start size:
YG ev ->w2n rec+104<=w2n ev ->Yi2 origin s ev rec ->
start+size<=w2n(Y8(memory s)ev 24)+w2n(Y8(memory s)ev 40) ->YML s t start size ->
Yi2 origin t ev rec /\spendable t ev=spendable s ev.
Proof.
intros Fr Gap(Live & Buf & Arena)To(G & W).
pose proof Buf as(fp & Fp & Floor & Length & Fit).
pose proof Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros;apply High;rewrite Yq;[lia|];destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[split;[exact(YfGI origin s t ev rec Fr Gap G High Live)|split]|].
- apply(Yio s t ev);[now rewrite G|intros i I;apply Field;unfold Ymm in I;lia|exact Buf].
- exact(QabE.YacU s t(eq_sym G)Arena).
- unfold spendable,Qbh.Ybh;rewrite !Field by lia;reflexivity.
Qed.



Import QOG QcFF QcFG.
Lemma YgqI {F}(origin s:state 64 F)ev rec cur gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YD s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD true s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,Ya1m q=true ->forall y r fin,reached wide_body s q y ->
Yi2 origin y ev rec ->evaluate(q,y)=(r,fin) ->YaU r ->
Yi2 origin fin ev rec /\spendable fin ev=spendable y ev.
Proof.
intros M Fr Gap Ev Len Gas Funds Align Limit q Check y r fin Y Live Body Flow.
destruct(YfDx(fun _=>True)s y q ev cur gas M Fr Ev Len Gas(YlL0 s ev cur gas Ev Funds)Align Limit Y Check)as(-> & len & off & L32 & Off & Bound).
pose proof Live as(L & Buf & _).
set(mem:=Y8(memory y)ev 24).
assert(B:Yj y ev 24=Word mem)by apply Ybo.
pose proof(path_mapped _ _ _ _ M Y)as My.
pose proof(YeC y ev 24 mem(proj1(proj1(proj1 L)))(Yca y ev 24 My Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval y(Op asm.Add[Yf3 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Yf3 24)as lhs eqn:Def;assert(R:eval y lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 7)YbSu ltac:(vm_compute;reflexivity)y fin _(proj1 My)Body). }
destruct(YbI _ _ _ _ _ Body RunNormal)as(vs & p & ls & rt & rv & endStore & Args & Look & Emit & -> & ->).
assert(Sign:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(YauE,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval y)[Var Local(strlit "value");Op asm.Add[Yf3 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval y(Var Local(strlit "value")));try discriminate Args;injection Args as <-;eauto. }
destruct Values as(v & ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(AtOut:Ya entry YNh(mem+off)%w)by(unfold entry,YNh,Ya;cbn;reflexivity).
assert(LenW:Y8(memory y)ev 32=len)by(unfold Y8;unfold Yj in L32;rewrite L32;reflexivity).
pose proof(YizJ entry endStore(mem+off)%w rv My AtOut Emit)as MappedDst.
assert(Inside:w2n(mem+off)%w+32<=w2n mem+w2n(Y8(memory y)ev 40)).
{ destruct Bound as[Inside|(Huge & Span & _)].
- assert(Sum:w2n(mem+off)%w=w2n mem+w2n off).
{ rewrite <-(n2w_w2n off)at 1;apply Yq.
destruct Buf as(fp & _ & _ & LenOk & CapOk);rewrite LenW in LenOk;unfold mem;pose proof(w2n_lt fp);lia. }
rewrite Sum;destruct Buf as(fp & _ & _ & LenOk & CapOk);rewrite LenW in LenOk;lia.
- exact(YlMv mem off _ Huge MappedDst Span). }
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(change Parameters.heapEnd with 33806089704 in MappedDst;change(dimword 64)with 18446744073709551616;lia).
pose proof(YaSo entry endStore(mem+off)%w rv(proj1 My)AtOut Fit Emit)as Write.
exact(YiPG origin y(set_locals(locals y)endStore)ev rec _ _ Fr Gap Live Inside Write).
Qed.
End QcFH.

Module QajI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QcK QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Open Scope N_scope.

Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import asm.
Import extra.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QBq QaoY QapG Qmt QhF Qla Qom Qav QaV Qbr Qag.
Local Opaque evaluate Yi guestAst.
Import QcFH Qxl Qbv.
Definition YayO(wide:bool):=if wide then wide_body else YaaN.
Definition Ydbx(wide:bool):=if wide then Ya1m else Yar4.
Definition YloX(wide:bool):word 64:=if wide then n2w 32 else n2w 1.
Definition YfbC wide:=panLang.Call(Some(None,None))(strlit "charge_with_memory")
[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(YloX wide);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]].
Definition Ycb0(wide:bool):=if wide then Yd48 else ms_t3.
Definition Yfbu wide:=Seq(YfbC wide)(Ycb0 wide).
Definition Yhc8 wide:=DecCall(strlit "value")quad(strlit "stack_pop")[](Yfbu wide).
Lemma Yhdu wide:YayO wide=DecCall(strlit "start")quad(strlit "stack_pop")[](Yhc8 wide).
Proof. destruct wide;reflexivity. Qed.
Import QOG.
Lemma Yhdv {F} wide(origin s:state 64 F)ev rec cur gas:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YD s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,Ydbx wide q=true ->forall y r fin,reached(YayO wide)s q y ->
Yi2 origin y ev rec ->evaluate(q,y)=(r,fin) ->YaU r ->
Yi2 origin fin ev rec /\spendable fin ev=spendable y ev.
Proof. destruct wide;[apply YgqI|apply YgqH]. Qed.



Theorem Ylow {F} wide(origin s t:state 64 F)ev rec cur gas r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yi2 origin s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(YayO wide,s)=(r,t) ->YaU r ->Yi2 origin t ev rec.
Proof.
intros M Fr Gap Live L G Fund Align Roof E Flow.
pose proof Live as(Bank & _).
set(P:=fun x=>Yi2 origin x ev rec).
refine(Yzp(YayO wide)s P(fun x y D _ _=>YCq origin x y ev rec D)
Ydbv(fun q f args=>Ydbr _ s origin ev rec q f args M Fr Gap)M(Ydbx wide)_
(YayO wide)ltac:(destruct wide;vm_compute;reflexivity)s r t(reached_root _ _)Live E Flow).
intros q Mark x res y At B Step Good.
exact(proj1(Yhdv wide origin s ev rec cur gas M Fr Gap(proj1(proj1(proj1 Bank)))L G Fund Align Roof q Mark x res y At B Step Good)).
Qed.
End QajI.

Module QEB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QHj QuN QahV QgZ Que QCW QgS.
Import QI4 QbGs.
Import QaiE QMz QbQ Qaw.
Import QBq QZ1 QBE QoH.
Import QajI.
Definition Y3Q(wide:bool):N:=if wide then 82 else 83.
Definition YeI0(wide:bool):=if wide then strlit "op_mstore" else strlit "op_mstore8".
Lemma YaW5 wide:exists c,YfR(n2w(Y3Q wide))dispatcher=Some(c,Some(YkV(YeI0 wide))).
Proof. destruct wide;vm_compute;eexists;reflexivity. Qed.
Lemma YaW4 wide:FLOOKUP Yi(YeI0 wide)=Some([],(YayO wide,One)).
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QOG.
Theorem Ycb5 {F} wide(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w(Y3Q wide))) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YauD wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof.
intros Fetch M Fr Gap L Buf Arena Len Gas Cap Al Limit Call.
set(en:=YaY s(n2w(Y3Q wide))).
pose proof(YaW5 wide)as Route;pose proof(YaW4 wide)as Fn.
assert(Body:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yi2 s z ev rec).
{ intros z r Run Good.
apply(Yx6 en z _ _ _(fun x=>Yi2 s x ev rec)r Route(YwS _ _ Fn)eq_refl M(fun x y=>YCq s x y ev rec));[|exact Run|exact Good].
intros y o E Flow.
apply(Ylow wide s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o M Fr Gap
(conj(conj L(fun _ _=>eq_refl))(conj Buf Arena))Len Gas Cap Al Limit E).
destruct o;exact Flow ||contradiction. }
split.
- apply(Y3o s t ev rec(n2w(Y3Q wide))Fetch M Fr Gap);[|exact Call].
intros z r Run Good;exact(proj1(Body z r Run Good)).
- refine(proj2(YaiS s t ev rec(n2w(Y3Q wide))Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;destruct(Body z r Run Good)as((Stack & _) & Layout & _);exact(conj(proj1 Stack)Layout).
Qed.

Theorem Ycb4 {F} wide(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w(Y3Q wide))) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof. intros;eapply(Ycb5 wide s t ev rec cur gas);eauto;now left. Qed.

Theorem YeKr {F}(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w 83)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec /\Yab t ev.
Proof. apply(Ycb4 false s t ev rec cur gas). Qed.
End QEB.

Module QoT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA QEi.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QPL QahU Qa1.
Import Qd1 Qaf2 Qer QeL QaiD.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QuN QahV QgZ Que QCW QgS.
Import Qbv.
Import QHj QI4 Q6P QhE Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QahI QUt QgS Qbh QiY Qj6.
Import Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.

Import QabE QcK QbA QEi QmJ QZ QeN.

Import Qagw Qaf2 QMz Q7J QHj Qjf Qb8 Qgw Qd1.

Import QL4 QaiE Qaet Qaf5 QaiW Qajr QbQ Qaw Qk5 QhE QsG QBl Q35 Qni QLs Qsg QzF.
Local Opaque Yi guestAst evaluate dispatcher.

Import QoI Qaeg QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qaeg Qom QO6.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma buffer_below_rec {F}(x:state 64 F)ev rec:
Yab x ev ->Yaw x ev rec ->
scratchStart<=w2n(Y8(memory x)ev 24) /\w2n(Y8(memory x)ev 24)+w2n(Y8(memory x)ev 32)<=w2n rec.
Proof.
intros(fp & Fp & Floor & Length & Cap)((V & Cur & Empty & (b0 & h0 & cap & fp' & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Order & Before)) & (bb & cc & top' & Bb & Cc & T & Tr & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in T;injection T as <-.
split;[exact Floor|lia].
Qed.

 
Lemma YhR6 {F}(en s t:state 64 F)ev cur gas q:
mapped en ->YG ev ->YD en ev ->
Yj en ev 32=Word cur ->Yj en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached YaaN en q s ->Yar4 q=true ->YD s ev ->Yab s ev ->
evaluate(q,s)=(None,t) ->
globals t=globals s /\YdA s t(w2n(Y8(memory s)ev 24))(w2n(Y8(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas G2 Al Limit At Mark Vs Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YjOd en s q ev cur gas M Fr Ev Len Gas G2 Al Limit At Mark)as(-> & len & off & L32 & Off & Lt).
destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Run.
set(mem:=Y8(memory s)ev 24).
assert(B:Yj s ev 24=Word mem)by apply Ybo.
pose proof(YeC s ev 24 mem Vs(Yca s ev 24 Ms Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[Yf3 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Yf3 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof Buf as(fp & Fp & Floor & Length & Cap).
assert(LenW:Y8(memory s)ev 32=len)by(unfold Y8;unfold Yj in L32;rewrite L32;reflexivity).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite <-(n2w_w2n off)at 1;apply Yq;pose proof(w2n_lt fp);unfold mem in *;lia).
assert(Range:w2n mem<=w2n(mem+off)%w<w2n mem+w2n(Y8(memory s)ev 32))by(rewrite Sum,LenW;lia).
destruct(YDQ _ _ s t(mem+off)%w(w2n mem)(w2n(Y8(memory s)ev 32))Dst Range Run)as(_ & G & W).
exact(conj G W).
Qed.

 
Lemma YcJ8 {F}(s t:state 64 F)ev rec origin cur gas(P:state 64 F->Prop)r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YD s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
(forall x y,Yx y=Yx x ->P x ->P y) ->
(forall root site f args,YcE f=true ->YJ site f args ->YcC root s P site f args) ->
(forall x args p ls rt o u,mapped x ->P x ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->P u) ->
(forall x y,globals y=globals x ->YdA x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw y ev rec ->P x ->P y) ->
P s ->Yi2 origin s ev rec ->evaluate(YaaN,s)=(r,t) ->YaU r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x /\Yi2 origin x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y D _ _(Px & Bx);exact(conj(Same x y D Px)(YCq origin x y ev rec D Bx))).
assert(Fund:YauD false s cur gas)by(left;lia).
refine(proj1(Yzp YaaN s Q T Ydbv _ M Yar4 _ YaaN ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px & Bx)Enter Run Fl.
split;[|exact(Ydbr YaaN s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply Ymf in H';destruct H' as[<-|[<-|[<-|[]]]].
+ exact(HS YaaN site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HS YaaN site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px & Bx)Step Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Bx as(Bk & Buf & A).
pose proof(YgqH origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By & _).
destruct(YeIf s x q ev cur gas M Fr Ev L G Al Roof At Mark)as(Shape & _).
subst q;pose proof Step as Raw;destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QO6.YdbC x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjP _(Yju 0)YaPA eq_refl x y _(proj1 Mx)Raw). }
subst res.
destruct(YhR6 s x y ev cur gas YaPA M Fr Ev L G G2 Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Raw)as(Gl & W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.

 
Lemma YfBg {F}(x u:state 64 F)ev rec a v args p ls rt o:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
cellP x ev rec a v ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->cellP u ev rec a v.
Proof.
intros Mx Fr Gap Cls Ra N32 N40(W & Ba & Old)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(Ya6j x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YaF9 x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YaF9 x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
- rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
Qed.
Lemma YgDe {F}(x u:state 64 F)ev rec l args p ls rt o:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->placeP x ev rec l ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->placeP u ev rec l.
Proof.
intros Mx Fr Gap(W & Pl & L88)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(Ya6j x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YaF9 x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YaF9 x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
- rewrite(YaF9 x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
Qed.
Lemma Ygl6 {F}(origin x u:state 64 F)ev rec args p ls rt o:
mapped x ->YG ev ->YQI origin x ev rec ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->YQI origin u ev rec.
Proof.
intros Mx Fr(Sx & Kx & Wx)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o Mx Fr Sx Bx Ax En Ru Fl)as(Su & Ku & _ & Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(Yb3W k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
Qed.

 
Lemma Ydwh {F}(x y:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
YdA x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->forall q,q<=232 ->Yj y ev q=Yj x ev q.
Proof.
intros Fr Gap W Buf Sx q Q.
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo & Hi).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
unfold Yj;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YbDQ {F}(x y:state 64 F)ev rec a v:
YG ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->
globals y=globals x ->YdA x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw y ev rec ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Ra G W Buf Sx Sy(_ & Ba & Old).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo & Hi).
pose proof(Ydwh x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite W by(right;lia);exact Old]].
Qed.
Lemma YdMa {F}(x y:state 64 F)ev rec l:
YG ev ->w2n rec+104<=w2n ev ->
globals y=globals x ->YdA x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw y ev rec ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap G W Buf Sx Sy(_ & Pl & L88).
pose proof(Ydwh x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
Lemma YdFl {F}(origin x y:state 64 F)ev rec:
globals y=globals x ->YdA x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw y ev rec ->YQI origin x ev rec ->YQI origin y ev rec.
Proof.
intros G W Buf Sx Sy(_ & Kx & Wx).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo & Hi).
split;[exact(proj1 Sy)|split;[intros k I;rewrite G;exact(Kx k I)|intros a A;rewrite W by(left;lia);exact(Wx a A)]].
Qed.

Lemma YhRR {F}(e y:state 64 F)ev rec a v cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(YaaN,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YcJ8 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YBk root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfBg x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YbDQ x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma YhR1 {F}(e y:state 64 F)ev rec l cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP e ev rec l ->evaluate(YaaN,e)=(o,y) ->YaU o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YcJ8 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Y1I root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YgDe x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YdMa x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma YhRY {F}(origin e y:state 64 F)ev rec cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yaw e ev rec ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YQI origin e ev rec ->evaluate(YaaN,e)=(o,y) ->YaU o ->YQI origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(YcJ8 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>YaPy origin x z ev rec E)_ _ _ Live
(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Yb3h root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(Ygl6 origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(YdFl origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.

Theorem Ychc {F}(s t:state 64 F)ev rec a cur gas:
eval s Yan=Some(ValWord(n2w 83)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yls ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(Yctt s t ev rec(n2w 83)_ _ a(YaW5 false)(YaW4 false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YhRR(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem Yfyn {F}(s t:state 64 F)ev rec l cur gas:
eval s Yan=Some(ValWord(n2w 83)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(YeL3 s t ev rec l(n2w 83)_ _(YaW5 false)(YaW4 false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YhR1(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem Ydlh {F}(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w 83)) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w 83))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YQI s z ev rec).
{ intros z r Run Good;pose proof(YaW5 false)as Route;pose proof(YaW4 false)as Fn.
apply(Yx6 en z _ _ _(fun x=>YQI s x ev rec)r Route(YwS _ _ Fn)eq_refl M(fun x y=>YaPy s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YhRY s(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YaPx)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yie)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import QSC QaR.

Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qbm Qcq QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq.
Import Q1l.
 
Theorem YhR8(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yan=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(Yfyn a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(Ydlh a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(proj1(YeKr a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(Ychc a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem YhR7(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yan=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(Ydlh a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YbBO a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(Yb3X a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(YeKr a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(Ychc a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.

Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QBq QhF Qla Qom Qav QaV Qbr Qag.
Import QOG QcFF QcFG.
Import QapG QcFH QaoY Qmt.
 
Lemma YlMq {F}(en s t:state 64 F)ev cur gas q r:
mapped en ->YG ev ->YD en ev ->
Yj en ev 32=Word cur ->Yj en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached wide_body en q s ->Ya1m q=true ->YD s ev ->Yab s ev ->
evaluate(q,s)=(r,t) ->YaU r ->
globals t=globals s /\YdA s t(w2n(Y8(memory s)ev 24))(w2n(Y8(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas GM Align Limit At Check Vs Buf Body Flow.
destruct(YfDx(fun _=>False)en s q ev cur gas M Fr Ev Len Gas(or_introl GM)Align Limit At Check)as(-> & len & off & L32 & Off & Bound).
destruct Bound as[Bound|(_ & _ & [])].
pose proof(path_mapped _ _ _ _ M At)as My.
set(mem:=Y8(memory s)ev 24).
assert(B:Yj s ev 24=Word mem)by apply Ybo.
pose proof(YeC s ev 24 mem Vs(Yca s ev 24 My Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[Yf3 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Yf3 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 7)YbSu ltac:(vm_compute;reflexivity)s t _(proj1 My)Body). }
destruct(YbI _ _ _ _ _ Body RunNormal)as(vs & p & ls & rt & rv & endStore & Args & Look & Emit & -> & ->).
assert(Sign:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(YauE,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "value");Op asm.Add[Yf3 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(Var Local(strlit "value")));try discriminate Args;injection Args as <-;eauto. }
destruct Values as(v & ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(AtOut:Ya entry YNh(mem+off)%w)by(unfold entry,YNh,Ya;cbn;reflexivity).
assert(LenW:Y8(memory s)ev 32=len)by(unfold Y8;unfold Yj in L32;rewrite L32;reflexivity).
pose proof Buf as(fp & Fp & Floor & Length & Cap).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite <-(n2w_w2n off)at 1;apply Yq;pose proof(w2n_lt fp);unfold mem in *;lia).
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(rewrite Sum;pose proof(w2n_lt fp);unfold mem in *;lia).
destruct(YaSo entry endStore(mem+off)%w rv(proj1 My)AtOut Fit Emit)as(G & W).
split;[exact G|].
intros a A;rewrite LenW in A;apply W;rewrite Sum;unfold mem in *;lia.
Qed.

 
Lemma YdeJ {F}(s t:state 64 F)ev rec origin cur gas(P:state 64 F->Prop)r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YD s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
(forall x y,Yx y=Yx x ->P x ->P y) ->
(forall root site f args,YcE f=true ->YJ site f args ->YcC root s P site f args) ->
(forall x args p ls rt o u,mapped x ->P x ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->P u) ->
(forall x y,globals y=globals x ->YdA x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw y ev rec ->P x ->P y) ->
P s ->Yi2 origin s ev rec ->evaluate(wide_body,s)=(r,t) ->YaU r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x /\Yi2 origin x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y D _ _(Px & Bx);exact(conj(Same x y D Px)(YCq origin x y ev rec D Bx))).
assert(Fund:YauD true s cur gas)by(left;lia).
refine(proj1(Yzp wide_body s Q T Ydbv _ M Ya1m _ wide_body ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px & Bx)Enter Run Fl.
split;[|exact(Ydbr wide_body s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply Ymf in H';destruct H' as[<-|[<-|[<-|[]]]].
+ exact(HS wide_body site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HS wide_body site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px & Bx)Step Good.
pose proof Bx as(Bk & Buf & A).
pose proof(YgqI origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By & _).
assert(GM:w2n gas<18446744073709551615)by lia.
destruct(YlMq s x y ev cur gas q res M Fr Ev L G GM Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Step Good)as(Gl & W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.

Lemma YlL1 {F}(e y:state 64 F)ev rec a v cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(wide_body,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YdeJ e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YBk root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfBg x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YbDQ x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma YlMd {F}(e y:state 64 F)ev rec l cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP e ev rec l ->evaluate(wide_body,e)=(o,y) ->YaU o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YdeJ e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Y1I root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YgDe x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YdMa x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma YlMb {F}(origin e y:state 64 F)ev rec cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yaw e ev rec ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YQI origin e ev rec ->evaluate(wide_body,e)=(o,y) ->YaU o ->YQI origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(YdeJ e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>YaPy origin x z ev rec E)_ _ _ Live
(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Yb3h root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(Ygl6 origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(YdFl origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.

Theorem YcFv {F}(s t:state 64 F)ev rec a cur gas:
eval s Yan=Some(ValWord(n2w 82)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yls ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(Yctt s t ev rec(n2w 82)_ _ a(YaW5 true)(YaW4 true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YlL1(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem Yhpo {F}(s t:state 64 F)ev rec l cur gas:
eval s Yan=Some(ValWord(n2w 82)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(YeL3 s t ev rec l(n2w 82)_ _(YaW5 true)(YaW4 true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YlMd(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem Yd46 {F}(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w 82)) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w 82))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YQI s z ev rec).
{ intros z r Run Good;pose proof(YaW5 true)as Route;pose proof(YaW4 true)as Fn.
apply(Yx6 en z _ _ _(fun x=>YQI s x ev rec)r Route(YwS _ _ Fn)eq_refl M(fun x y=>YaPy s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YlMb s(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YaPx)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yie)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem YlMs(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yan=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(Yhpo a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(Yd46 a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(proj1(Ycb4 true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YcFv a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem YlMr(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yan=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(Yd46 a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YbBO a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(Yb3X a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(Ycb4 true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YcFv a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QoT.

Module QRW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Import Qag QcZ Qbq QeL QbQ QjP QbA Qi6.
Import Qet.
Lemma YFB {F}(s t:state 64 F)f args p ls rt ev r:
Ydv Y5Y f=true ->mapped s ->YD s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall i,Ymm i ->Yj t ev i=Yj s ev i.
Proof.
intros Name M Ev Enter Run.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y3P ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydg in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YAI p en ev _ _ _(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
intros i[->|[->| ->]];apply Keep;cbn;auto.
Qed.
Lemma Y1J {F}(s t:state 64 F)ev r:mapped s ->YG ev ->YD s ev ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->forall i,Ymm i ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yj s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC s ev 16 sp Ev);[apply(Yca s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YDF s t ev sp rv Ev Read Run)as(Gl & _ & Rest).

intros i I;unfold Yj;apply Rest;intro Eq;apply Ydg in Eq;unfold Ymm in I;change(dimword 64)with 18446744073709551616 in *;intuition lia.
- intros i _;unfold Yj;rewrite(f_equal fst(YNo s t tag ex(proj1 M)Run):memory t=memory s);reflexivity.
Qed.
End QRW.

Module QjM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA QEi.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QPL QahU Qa1.
Import Qd1 Qaf2 Qer QeL QaiD.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QuN QahV QgZ Que QCW QgS.
Import Qbv.
Import QHj QI4 Q6P QhE Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QahI QUt QgS Qbh QiY Qj6.
Import Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.

Import QabE QcK QbA QEi QmJ QZ QeN.

Import Qagw Qaf2 QMz Q7J QHj Qjf Qb8 Qgw Qd1.

Import QL4 QaiE Qaet Qaf5 QaiW Qajr QbQ Qaw Qk5 QhE QsG QBl Q35 Qni QLs Qsg QzF.
Local Opaque Yi guestAst evaluate dispatcher.

Import QoI Qaeg QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qaeg Qom QO6.
Local Opaque Yi guestAst evaluate dispatcher.

Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Qxl Q8K Qet Qakh.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.

Import QoT Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Local Opaque Yi guestAst evaluate dispatcher.





Example output_nullary rev:exists c,YfR(n2w(YJ0 rev))dispatcher=Some(c,Some(YkV(Ybvs rev))).
Proof. destruct rev;vm_compute;eexists;reflexivity. Qed.

 
Lemma YoQ {F}(u z:state 64 F)ev rec amount rv:
mapped u ->YG ev ->w2n rec+104<=w2n ev ->Y7 u ->Yab u ev ->Yaw u ev rec ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->
Yaw z ev rec /\Yab z ev /\Y7 z /\
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k) /\
(forall a,w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory z a=memory u a) /\
(forall a,w2n a+8<=scratchStart ->memory z a=memory u a).
Proof.
intros M Fr Gap Arena Buf Sx Arg Small Run.
pose proof Sx as(St & Bx & Rx).
pose proof St as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
pose proof Buf as(fp' & Fp' & Floor & Length & Cap);rewrite Fp in Fp';injection Fp' as <-.
pose proof Bx as(bb & cc & top' & Bb & Cc & T & Tr & Side);rewrite Sp in T;injection T as <-.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k)by(intros k I;exact(YbGr u z k rv I(proj1 M)Run)).
assert(High:forall addr,w2n top<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z addr=memory u addr).
{ apply(YeM5 u z ev(Y8(memory u)ev 24)(Y8(memory u)ev 32)(Y8(memory u)ev 40)amount fp top _(proj1 M)V Arg
(Ybo _ _ _)(Ybo _ _ _)(Ybo _ _ _)Fp Sp Cap Order Length Before ltac:(change scratchEnd with 2965299200;lia)Small Run). }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory u addr).
{ destruct(classic(amount=n2w 0))as[Z|NZ].
- subst amount;intros addr _;pose proof(YdfN u z _ Arg Run)as Zf.
change(memory(Yl z)addr=memory(Yl u)addr);rewrite Zf;reflexivity.
- set(mem:=Y8(memory u)ev 24)in *;set(len:=Y8(memory u)ev 32)in *;set(cp:=Y8(memory u)ev 40)in *.
assert(Bm:Yj u ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;apply Ybo).
assert(Ln:Yj u ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(Cp:Yj u ev 40=Word(n2w(w2n cp)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya u(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cp))as[Within|Grow].
+ assert(Lim:w2n mem+w2n cp<=w2n ev)by lia.
exact(proj1(Yd5D u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)rv M Fr V Bm Ln Cp Sz' NZ' Floor Within Lim Run)).
+ assert(Safe:w2n len+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(YdxP u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)fp top rv M Fr V Arena Bm Ln Cp Sz' NZ' Fp Sp Order Before Floor Cap Grow Safe Run)). }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Field:forall q,q<=232 ->q<>32 ->q<>40 ->Yj z ev q=Yj u ev q).
{ intros q Q N1 N2;unfold Yj;apply High;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
assert(Rec:forall o,o<104 ->Yj z rec o=Yj u rec o).
{ intros o O;unfold Yj;assert(Ro:w2n(rec+n2w o)%w=w2n rec+o)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply High;[lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite Ro,Off in E by lia;lia. }
assert(Safe0:w2n(Y8(memory u)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[split;[|split]|split;[|split;[|split;[exact Keys|split;[intros a A N32 N40;apply High;[lia|exact N32|exact N40]|exact Low]]]]].
- exact(YhQk u z ev rec amount rv M Fr Arena Buf Arg Safe0 St Run).
- exists bb,cc,top;rewrite !Field by lia;rewrite Keys by(vm_compute;tauto);auto.
- destruct Rx as(ev' & rec' & Ae & Cc' & Fe' & Lo' & Gp' & Tag).
unfold YD in V,Ae;rewrite V in Ae;injection Ae as <-;rewrite Cur in Cc';injection Cc' as <-.
exists ev,rec;unfold YD;rewrite !Keys by(vm_compute;tauto).
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Y8 in *;change(memory z(rec+n2w 48)%w)with(Yj z rec 48);change(memory z(rec+n2w 56)%w)with(Yj z rec 56).
rewrite !Rec by lia;exact Tw.
- exact(Ydkt u z ev amount rv fp top M Fr V Arena Fp Sp Order Before Buf Arg Small Run).
- exact(expansion_arenas u z rv M Arena Run).
Qed.

 
Definition YO9:=[64;104;120;128;184].
Definition YaCH {F}(x y:state 64 F)(ev:word 64):=globals y=globals x /\
forall a,(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a) ->memory y a=memory x a.
Lemma Ya6Q {F}(x y:state 64 F)ev q:
YG ev ->YaCH x y ev ->q<=232 ->(forall i,List.In i YO9 ->q+8<=i \/i+8<=q) ->Yj y ev q=Yj x ev q.
Proof.
intros Fr(G & W)Q Away;pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold Yj;apply W;intros i I;unfold Ylg;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct(Away i I);[left|right];lia.
Qed.
Lemma Ygwq {F}(x y:state 64 F)ev a:YaCH x y ev ->w2n a+8<=w2n ev+64 ->memory y a=memory x a.
Proof. intros(G & W)A;apply W;intros i I;unfold Ylg;cbn in I;repeat destruct I as[<-|I];try contradiction;left;lia. Qed.
Lemma YbeO q:List.In q[8;16;24;32;40;88;168;176;232] ->forall i,List.In i YO9 ->q+8<=i \/i+8<=q.
Proof. intros Q i I;cbn in Q,I;repeat destruct Q as[<-|Q];try contradiction;repeat destruct I as[<-|I];try contradiction;lia. Qed.
Lemma Ygws {F}(x y:state 64 F)ev rec:YG ev ->YaCH x y ev ->Ya0 x ev rec ->Ya0 y ev rec.
Proof.
intros Fr K Stack;pose proof K as(G & _).
pose proof Stack as(Ev & Cur & Empty & base & height & cap & fp & top & B & H & C & Rest).
assert(Keep:forall j,j=8 \/j=16 \/j=232 \/j=168 \/j=176 ->Yj y ev j=Yj x ev j).
{ intros j J;apply(Ya6Q x y ev j Fr K);[destruct J as[->|[->|[->|[->| ->]]]];lia|apply YbeO;cbn;destruct J as[->|[->|[->|[->| ->]]]];tauto]. }
split;[unfold YD in *;now rewrite G|split;[now rewrite G|split;[unfold Ybd in *;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Keep by intuition;rewrite G;tauto.
Qed.
Lemma YbLd {F}(x y:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->YaCH x y ev ->Yaw x ev rec ->Yaw y ev rec.
Proof.
intros Fr Gap K(St & Bx & Rx);pose proof K as(G & W).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Rec:forall o,o<104 ->Yj y rec o=Yj x rec o).
{ intros o O;unfold Yj;apply(Ygwq x y ev _ K);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(Ygws x y ev rec Fr K St)|split].
- destruct Bx as(bb & cc & top & Bb & Cc & T & Tr & Side);exists bb,cc,top.
rewrite(Ya6Q x y ev 8 Fr K ltac:(lia)(YbeO 8 ltac:(cbn;tauto))),(Ya6Q x y ev 232 Fr K ltac:(lia)(YbeO 232 ltac:(cbn;tauto))),G;auto.
- destruct Rx as(ev' & rec' & Ae & Cc' & Fe' & Lo' & Gp' & Tag);exists ev',rec'.
pose proof St as(V & Cur & _).
unfold YD in V,Ae|-*;rewrite V in Ae;injection Ae as <-;rewrite Cur in Cc';injection Cc' as <-.
rewrite G;split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Y8 in *;change(memory y(rec+n2w 48)%w)with(Yj y rec 48);change(memory y(rec+n2w 56)%w)with(Yj y rec 56).
rewrite !Rec by lia;exact Tw.
Qed.
Lemma YeNI {F}(x y:state 64 F)ev:YG ev ->YaCH x y ev ->Yab x ev ->Yab y ev.
Proof.
intros Fr K Buf;pose proof K as(G & _).
apply(Yio x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;unfold Ymm in I;apply(Ya6Q x y ev i Fr K);[destruct I as[->|[->| ->]];lia|apply YbeO;cbn;destruct I as[->|[->| ->]];tauto].
Qed.
Lemma YeNH {F}(x y:state 64 F)ev:YaCH x y ev ->Y7 x ->Y7 y.
Proof. intros(G & _)A;exact(YacU x y(eq_sym G)A). Qed.
Lemma Ygwr {F}(x y:state 64 F)ev rec a v:
YG ev ->w2n rec+104<=w2n ev ->(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a) ->
YaCH x y ev ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Out K(W & Ba & Old);pose proof K as(G & Wk).
split;[exact(YbLd x y ev rec Fr Gap K W)|split;[|rewrite(Wk a Out);exact Old]].
intros b0 c0 B0 C0;rewrite(Ya6Q x y ev 8 Fr K ltac:(lia)(YbeO 8 ltac:(cbn;tauto)))in B0.
rewrite(Ya6Q x y ev 232 Fr K ltac:(lia)(YbeO 232 ltac:(cbn;tauto)))in C0;exact(Ba b0 c0 B0 C0).
Qed.
Lemma YjWQ {F}(x y:state 64 F)ev rec l:
YG ev ->w2n rec+104<=w2n ev ->YaCH x y ev ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap K(W & Pl & L88).
split;[exact(YbLd x y ev rec Fr Gap K W)|split].
- intros b0 c0 B0 C0;rewrite(Ya6Q x y ev 8 Fr K ltac:(lia)(YbeO 8 ltac:(cbn;tauto)))in B0.
rewrite(Ya6Q x y ev 232 Fr K ltac:(lia)(YbeO 232 ltac:(cbn;tauto)))in C0;exact(Pl b0 c0 B0 C0).
- rewrite(Ya6Q x y ev 88 Fr K ltac:(lia)(YbeO 88 ltac:(cbn;tauto)));exact L88.
Qed.
Lemma YjWP {F}(origin x y:state 64 F)ev rec:
YG ev ->YaCH x y ev ->YQI origin x ev rec ->YQI origin y ev rec.
Proof.
intros Fr K(St & Kx & Wx);pose proof K as(G & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf.
split;[exact(Ygws x y ev rec Fr K St)|split;[intros k I;rewrite G;exact(Kx k I)|]].
intros a A;rewrite(Ygwq x y ev a K ltac:(lia));exact(Wx a A).
Qed.

Import Qxp QRW QBq.
Definition Y8m f:=bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "charge_gas") || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").
Example out_bnd_checked rev:Yj7 Yb5j(effect_function Y8m 5)(output_body rev)=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
Lemma YcvU {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas") ->mapped s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs & _ & L & _)E key In;rewrite(proj1 M)in L.
refine(Ybw key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

 
Lemma Yc0n {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YaCH x z ev ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
assert(ObsOut:forall a,YMr ev rec a ->forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a).
{ intros a([(off & L & ->)|Hi] & _)i I;unfold Ylg;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YaCH x z ev ->Q x ->Q z).
{ intros x z K(Px & (Bk & Bf & Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YbLd x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YeNI x z ev Fr K Bf)|exact(YeNH x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(Yzp(output_body rev)e Q T _(Yoq _ _ Q T Y8m _ M 5)M Yb5j _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y8m in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(YcvU x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(YcvU x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & (Bk & Bf & Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YeNY _ Mark)as(i & Off & ->).
destruct(YeNZ e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G & W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YO9)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.


 
Theorem YbKH input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(YaY s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaU o ->cellP y ev rec a(memory s a)) ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yen ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem YdIe input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(YaY s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaU o ->placeP y ev rec l) ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Lemma YjXF {F}(start e y:state 64 F)(rev:bool)ev rec a v o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a) ->
Yab e ev ->Y7 e ->cellP e ev rec a v ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(Yc0n start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YBk _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(Ygwr x z ev rec a v Fr Gap Out K Px).
Qed.
Lemma YjYc {F}(start e y:state 64 F)(rev:bool)ev rec l o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->placeP e ev rec l ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
refine(Yc0n start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y1I _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W & Pl & L88)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z K Px;exact(YjWQ x z ev rec l Fr Gap K Px).
Qed.
Lemma YjXZ {F}(start origin e y:state 64 F)(rev:bool)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yaw e ev rec ->Yab e ev ->Y7 e ->
YQI origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaU o ->YQI origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Live Run Flow.
refine(Yc0n start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>YaPy origin x z ev rec E)_ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(Yb3h _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0 & Ku0 & Wu0)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & Kz & _ & Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(Yb3W k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros x z K Px;exact(YjWP origin x z ev rec Fr K Px).
Qed.


Theorem Yb5i input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a) ->
Yab s ev ->Y7 s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YbKH input ctxt s0 k s t ev rec(n2w(YJ0 rev))(Ybvs rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YjXF start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
Theorem YgwQ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yab s ev ->Y7 s ->placeP s ev rec l ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YdIe input ctxt s0 k s t ev rec l(n2w(YJ0 rev))(Ybvs rev)(output_body rev)D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YjYc start _ y rev ev rec l o Cs Inside M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem YbLl input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w(YJ0 rev)))in *.
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YQI s z ev rec).
{ intros z r Run Good;destruct(output_nullary rev)as(cost & R);pose proof(output_code rev)as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(Ybvs rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>YQI s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YaPy s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YjXZ start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YaPx)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yie)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx HostMemory.HostMemory)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

 
Lemma YjXz {F}(start origin e y:state 64 F)(rev:bool)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
Ydo origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaU o ->Ydo origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(Yc0n start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>YqN origin x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YjI _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0 & Ob)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z K(Sx & Ob);split;[exact(YbLd x z ev rec Fr Gap K Sx)|].
intros a A;rewrite(proj2 K a).
+ exact(Ob a A).
+ intros i I;unfold Ylg;cbn in I;destruct A as([(off & L & ->)|Hi] & _).
* left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
* right;repeat destruct I as[<-|I];try contradiction;lia.
Qed.
Theorem YaXB input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;set(en:=YaY s(n2w(YJ0 rev))).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y3o s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost & R);pose proof(output_code rev)as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(Ybvs rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Ydo s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YqN s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YjXz start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Buf Arena(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow ||contradiction.
Qed.

Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.

Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import SourceSemantics.
 
Theorem YjYF input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(n2w(YJ0 rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Yab a ev ->Y7 a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YgwQ input ctxt s0 k a out rev ev rec l D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(YbLl input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_ & Keys & Wint).
pose proof(proj2(YaXB input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Yb5i input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem YjYg input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(n2w(YJ0 rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yab a ev ->Y7 a ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Call C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YbLl input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YbBO a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(Yb3X a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YaXB input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(Yb5i input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QjM.

Module Qapr.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import QPx Qd9 Qa3 Qjb QaoZ.
Definition YLB:=Yh guestFn_op_returndatacopy.
Definition YaJF(p:prog 64):=match p with
|panLang.Call(Some(None,None))f(Op asm.Add[_;Var Local v]::_)=>bool_decide(f=strlit "memcpy") && bool_decide(v=strlit "ms")
|_=>false end.
Lemma YkqU p:YaJF p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold YaJF;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite andb_true_iff;intros(E & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition YkqS:=Eval vm_compute in grow_preparation 16(source_callees YLB).
Definition YeVK:=QbV.Ydv YkqS.
Example rdc_scope:forallb(YaE YaJF YeVK)(functions guestAst)=true /\
forallb(YaE(fun _=>false)YeVK)(functions guestAst)=true /\excludes_site(fun _=>false)YeVK YLB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example rdc_lookup:FLOOKUP Yi(strlit "op_returndatacopy")=Some([],(YLB,One)).
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Ygw start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:YG ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yab x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YdkR ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,Ycg3 g=true ->YJ st g argv ->YcC Yz s P st g argv:=
@YdkQ input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Y8(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydp s ev.




End Dispatch.
End Qapr.

Module Qasy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qap QZ QamZ QU Qeg Qpl QbQ QdN QaE QQ QbA QcK.
Import list.
Import alist.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem Yboi {F}(u t:state 64 F)args b ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a z:
code u=Yi ->YG ev ->entry_call u(strlit "buffer_read")args b ls rt ->
(forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Y8(memory u)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32)) ->
Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a z ->Yab u ev ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a z /\Yab t ev.
Proof.
intros Cu Fr En Ok Live Buf Run.
assert(Db:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.

destruct(Ok _ _ _ Av eq_refl eq_refl)as(From & To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp & _ & Floor & Len & Cap).
eapply(Yhwe inner t ev rec bs pl rows n bo arr tx log builder msg fence first a z _ _ Fr From To).
- apply(YbbY inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];
try(unfold inner,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- exact(Yix u inner ev rec bs pl rows n bo arr tx log builder msg fence first a z eq_refl Live).
- exact Buf.
Qed.
End Qasy.

Module QauY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qbg Qa6 QaV Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import Qmw QpI PlacedSites QsM Qqc Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qrj QeV Qnv SiteEm QsP QhS QqO QrS.
Import Qb9I QbQ QcK QbA QLI Qd9 QdP Qrl Qql QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM Qam Qag Qp4 QhI QeT QrH QcZ Qbq QkV Qa7 Qax Qa3 Qao.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yiaf {F}(e u:state 64 F)q args bs(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
lreach(Yh guestFn_copy_from_buffer)e q u ->YJ q(strlit "buffer_read")args ->
Yab u ev ->forall vs dst sz,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 4=Some(ValWord dst) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Y8(memory u)ev 24)<=w2n dst /\w2n dst+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit Lb R Here Buf.
destruct(Yj e ev 16)as[sp0]eqn:S16;destruct(Yj e ev 24)as[mem]eqn:M24;destruct(Yj e ev 40)as[cap]eqn:M40.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_copy_from_buffer body]in R.
 
destruct(Ynb _ _ _ _ _ _ _ _ R)as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & En1 & E1 & Sh1 & R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1 & S1 & G1).
destruct(YH2 v1 Sh1)as(a & b & c & d & ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
 
destruct(Ynb _ _ _ _ _ _ _ _ R1)as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & En2 & E2 & Sh2 & R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "dstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2 & S2 & G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
 
destruct(Ynb _ _ _ _ _ _ _ _ R2)as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & En3 & E3 & Sh3 & R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3 & S3 & G3).
destruct(YH2 v3 Sh3)as(h & i & j & k & ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite Ylx by discriminate;unfold s2;rewrite Ylx by discriminate;unfold s1;exact(Yr9 _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(Yr9 _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
 
destruct(Ynb _ _ _ _ _ _ _ _ R3)as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & En4 & E4 & Sh4 & R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4 & Mz4).
destruct(YpR s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "v",YgM)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YiK h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yalb _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
 
destruct(Ynb _ _ _ _ _ _ _ _ R4)as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & En5 & E5 & Sh5 & R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5 & Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !Ylx by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !Ylx by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(Yhb h i j k)))by(unfold s5;rewrite Ylx by discriminate;unfold s4;exact(Yr9 _ _ _ _)).
 
destruct(Ynb _ _ _ _ _ _ _ _ R5)as[(-> & _)|(b6 & ls6 & rt6 & v6 & z6 & En6 & E6 & Sh6 & R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6 & Mz6).
destruct(YpR s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YaxF in Q6;[|exact(proj1 W5)];destruct Q6 as(fee & dl & -> & Bd).
assert(Cov:fee<>Yjz ->Yhb h i j k=n2w 0 \/
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5 & M5 & G5 & C24 & C32 & C40).
refine(Ya9H _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold YD;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
 
assert(Gas6:Yj s6 ev 64=panSem.Word gas).
{ unfold Yj,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite Ylx by discriminate;unfold s5;exact(Yr9 _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yr9 _ _ _ _)).
 
destruct(Ynb _ _ _ _ _ _ _ _ R6)as[(-> & _)|(b7 & ls7 & rt7 & v7 & z7 & En7 & E7 & Sh7 & R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7 & Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7 & A7 & _ & _).
assert(Lb6:FLOOKUP(locals s6)(strlit "base")=Some(ValWord bs))by(unfold s6,s5,s4,s3,s2,s1;rewrite !Ylx by discriminate;exact Lb).
pose proof A7 as A7o;cbn[extra.OPT_MMAP eval]in A7;rewrite Lb6,Lw6,Lx6 in A7;cbn in A7.
destruct(YpR s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7o)as(-> & ->).
injection A7 as <-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa & Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yj s7 ev 64=panSem.Word gas)by(unfold Yj,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
 
destruct(lreach_seq _ _ _ _ _ R7)as[(-> & _)|[Rl|(w8 & E8 & R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8 & ls8 & rt8 & v8 & z8 & En8 & Eb8 & ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(YpR s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yr9;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7 & M7 & G7 & C24_7 & C32_7 & C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ya7(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeC gen ev 64 gas EvG);[exact(Yca gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(Y45 gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after & _ & Debit).
assert(Fin:fee<>Yjz).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Yjz))as[Eq|NE].
- injection Eq as ->;change(w2n Yjz)with 18446744073709551615 in Debit;lia.
- destruct(Y8g aen z7 xa Yjz(ValWord tot)Ha Hb E7 NE)as(sum & Es & Ex);injection Es as <-.
change(w2n Yjz)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YI8 gen z8 ev v8 EvG Eb8)as(Gz8 & Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YP _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yj,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite Ylx by discriminate;exact Lx6).
 
destruct(lreach_seq _ _ _ _ _ R8)as[(-> & _)|[Rl|(w12 & E12 & R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12 & ls12 & rt12 & v12 & z12 & En12 & Eb12 & ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(YpR s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(YcX,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10 & M10 & G10 & C24_10 & C32_10 & C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yj z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite <-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YD;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:YD z12 ev).
{ unfold YD;rewrite(YbGr een z12(strlit "ev")v12 ltac:(cbn;auto 12)C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhb h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];
rewrite !Ylx by discriminate;unfold s6,s5;rewrite !Ylx by discriminate;unfold s4;exact(Yr9 _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];
rewrite !Ylx by discriminate;unfold s6;rewrite Ylx by discriminate;exact Lm5. }
 
destruct(lreach_seq _ _ _ _ _ R12)as[(-> & _)|[Rl|(w13 & E13 & R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> & _)|[Rl|(w14 & _ & Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YLq in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Yar0 _ _ _ _ _ _ Rl)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YLq in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Ynb _ _ _ _ _ _ _ _ Rb)as[(-> & _)|(b14 & ls14 & rt14 & v14 & z14 & En14 & E14 & Sh14 & R14)];[notsite Here|].
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(YpR s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "v",YgM)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(YiK a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yalb _ z14 a b c d v14 FLm E14)as ->.
destruct(YAp s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14 & Gz14).
set(s14:=set_var(strlit "ms")_ _)in R14.
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(Ynb _ _ _ _ _ _ _ _ R14)as[(-> & _)|(b15 & ls15 & rt15 & v15 & z15 & En15 & E15 & Sh15 & R15)];[notsite Here|].
destruct(YAp s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15 & Gz15).
apply YGB in R15;destruct R15 as(-> & ->).
set(u:=set_var(strlit "ds")v15(set_locals(locals s14)z15)).
assert(NZ:Yhb h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(mem_now:=Y8(memory u)ev 24).
assert(U24:Yj u ev 24=panSem.Word mem_now)by apply Ybo.
assert(U32:Yj u ev 32=panSem.Word(cur+dl)%w)by(unfold Yj,u;cbn[memory set_var set_locals];rewrite Mz15;unfold s14;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(unfold u;cbn[globals set_var set_locals];rewrite Gz15;unfold s14;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(Yhb h i j k)))by(unfold u;rewrite Ylx by discriminate;unfold s14;rewrite Ylx by discriminate;exact Ln12).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(Yhb a b c d)))by(unfold u;rewrite Ylx by discriminate;unfold s14;exact(Yr9 _ _ _ _)).
assert(Cu:code u=Yi)by(unfold u;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3 & Y3 & Ea3);rewrite N3 in Y3;injection Y3 as <-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4 & Y4 & Ea4);rewrite N4 in Y4;injection Y4 as <-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as <-.
destruct(YHu _ _ _ _ Ea4)as(aa1 & bb1 & L1 & B1 & Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as <-.
assert(End:Y8(memory u)ev 32=(cur+dl)%w)by(unfold Y8;unfold Yj in U32;rewrite U32;reflexivity).
change(Yab u ev)in Buf;destruct Buf as(ptr & Ptr & BaseLow & Length & Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+Yhb a b c d)%w=w2n mem_now+w2n(Yhb a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End QauY.

Module QauZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import QPx.
Definition copy_leaf(src len:exp 64):prog 64:=Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len])(panLang.Return(panLang.Const(n2w 0))).
Example copy_lookup:FLOOKUP Yi(strlit "copy_from_buffer")=Some([(strlit "base",One);(strlit "buf",One);(strlit "buf_len",One)],(YFW,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yh91 {F}(s t:state 64 F)src len r(P:state 64 F->Prop):
(forall x y,Yl y=Yl x ->P x ->P y) ->code s=Yi ->
(forall ls z o,entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]YFW ls One ->
Ya(set_locals ls(dec_clock s))(strlit "base")(n2w 3) ->evaluate(YFW,set_locals ls(dec_clock s))=(o,z) ->Yaf o ->P z) ->
evaluate(copy_leaf src len,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Frame C Body Run Flow;unfold copy_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
remember[panLang.Const(n2w 3);src;len]as args.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|injection Run as <- <-;contradiction].
assert(Vals:exists x y,vs=[ValWord(n2w 3);x;y]).
{ subst args;cbn[extra.OPT_MMAP eval]in A;destruct(eval s src), (eval s len);try discriminate A;injection A as <-;eauto. }
destruct Vals as(x & y & ->).
unfold lookup_code in Run;rewrite C,copy_lookup in Run.
destruct(_ && _)%bool eqn:Ok in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(YFW,set_locals ?ls(dec_clock s))]=>set(l:=ls)in * end.
assert(En:entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]YFW l One).
{ exists[ValWord(n2w 3);x;y];split;[now subst args|split;[unfold lookup_code;rewrite C,copy_lookup,Ok;reflexivity|exact Tick]]. }
subst args.
assert(Base:Ya(set_locals l(dec_clock s))(strlit "base")(n2w 3))by reflexivity.
destruct(evaluate(YFW,set_locals l(dec_clock s)))as[[o|]u]eqn:Inner;[|injection Run as <- <-;contradiction].
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Flow)].
Qed.
End QauZ.

Module Qau0.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import QeL QPx Qasy QauY Qa3.




Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Ygw start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:YG ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yab x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YdkR ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,Ycg3 g=true ->YJ st g argv ->YcC Yz s P st g argv:=
@YdkQ input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Y8(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydp s ev.


End Dispatch.
End Qau0.

Module QR0.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qau0 QauZ QPx.
Definition Y0T(data:bool):word 64:=if data then n2w 55 else n2w 57.
Definition copy_name(data:bool):=if data then strlit "op_calldatacopy" else strlit "op_codecopy".
Definition YbpD(data:bool):=Yh(if data then guestFn_op_calldatacopy else guestFn_op_codecopy).
Definition YfHu(base:exp 64)(off:N):exp 64:=panLang.Load One(Op asm.Add[base;panLang.Const(n2w off)]).
Definition Ycjt(data:bool):=if data then YfHu(Var Local(strlit "msg"))88 else Yf3 48.
Definition Ycjo(data:bool):=if data then YfHu(Var Local(strlit "msg"))96 else Yf3 56.
Example copy_lookup_handler data:FLOOKUP Yi(copy_name data)=Some([],(YbpD data,One)).
Proof. destruct data;vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Ygw start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:YG ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yab x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YdkR ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,Ycg3 g=true ->YJ st g argv ->YcC Yz s P st g argv:=
@YdkQ input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Y8(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydp s ev.






End Dispatch.
End QR0.

Module Qon.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import SourceSemantics.
Import Qvn Q4t Qdq QiM QpA QEi.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QPL QahU Qa1.
Import Qd1 Qaf2 Qer QeL QaiD.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QBL QyP Qj6 Qpp QHr Qr9.
Import Qjf Q7J Qsg Q2A.
Import QGu QiU.
Import QuN QahV QgZ Que QCW QgS.
Import Qbv.
Import QHj QI4 Q6P QhE Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QahI QUt QgS Qbh QiY Qj6.
Import Qak QhY Qap Qa7 QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.

Import QabE QcK QbA QEi QmJ QZ QeN.

Import Qagw Qaf2 QMz Q7J QHj Qjf Qb8 Qgw Qd1.

Import QL4 QaiE Qaet Qaf5 QaiW Qajr QbQ Qaw Qk5 QhE QsG QBl Q35 Qni QLs Qsg QzF.
Local Opaque Yi guestAst evaluate dispatcher.

Import QoI Qaeg QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qaeg Qom QO6.
Local Opaque Yi guestAst evaluate dispatcher.

Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Qxl Qkp Q8K Qet Qakh Q7I.
Import Qab3 QaiU QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.

Import Parameters.
Import QT QN QJ Qap QZ QamZ QU Qeg Qdl QnG QhF Qpl QbQ QdN QaE QQ QbA QcK.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.

Import QjM QoT QnG Qdl Qapr QaoZ QPx.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YjEw {F}(u t:state 64 F)args b ls rt rv ev:
panSem.code u=Yi ->entry_call u(strlit "memcpy")args b ls rt ->
(forall o src sz,extra.OPT_MMAP(eval u)args=Some[ValWord o;ValWord src;ValWord sz] ->
w2n(Y8(memory u)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32)) ->
Yab u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
globals t=globals u /\YdA u t(w2n(Y8(memory u)ev 24))(w2n(Y8(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av)as(From & To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp & _ & Floor & Len & Cap).
assert(W:YdA inner t(w2n w1)(w2n w)).
{ apply(YVH inner t w1(w2n w)rv);[reflexivity|now rewrite n2w_w2n| | |exact Run];
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
split;[exact(YMn inner t _ Cu Run)|intros a A;apply W;lia].
Qed.

 
Lemma Y3v {F}(origin x y:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals y=globals x ->(forall a,w2n rec<=w2n a ->memory y a=memory x a) ->
Yi2 origin x ev rec ->Yi2 origin y ev rec.
Proof.
intros Fr Gap G Up(((St & Bx & Rx) & Ob) & Buf & A).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Field:forall q,q<=232 ->Yj y ev q=Yj x ev q)
by(intros q Q;unfold Yj;apply Up;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Rec:forall o,o<104 ->Yj y rec o=Yj x rec o)
by(intros o O;unfold Yj;apply Up;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[split;[split;[|split]|]|split].
- pose proof St as(Ev & Cur & Empty & base & height & cap & fp & top & B & H & C & Rest).
split;[unfold YD in *;now rewrite G|split;[now rewrite G|split;[unfold Ybd in *;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Field by lia;rewrite G;tauto.
- destruct Bx as(bb & cc & top & Bb & Cc & T & Tr & Side);exists bb,cc,top;rewrite !Field by lia;rewrite G;auto.
- destruct Rx as(ev' & rec' & Ae & Cc' & Fe' & Lo' & Gp' & Tag).
pose proof St as(V & Cur & _).
unfold YD in V,Ae;rewrite V in Ae;injection Ae as <-;rewrite Cur in Cc';injection Cc' as <-.
exists ev,rec;unfold YD;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Y8 in *;change(memory y(rec+n2w 48)%w)with(Yj y rec 48);change(memory y(rec+n2w 56)%w)with(Yj y rec 56).
rewrite !Rec by lia;exact Tw.
- intros a([(off & L & ->)|Hi] & N);rewrite Up;[exact(Ob _(conj(or_introl(ex_intro _ off(conj L eq_refl)))N))| |exact(Ob a(conj(or_intror Hi)N))|lia].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(Yio x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;apply Field;unfold Ymm in I;lia.
- exact(YacU x y(eq_sym G)A).
Qed.


Import Qxp QRW QBq Qkp QhY QaiU.
Definition YUl f:=bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "charge_gas") || bool_decide(f=strlit "pc_add") ||
bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").
Example rdc_copy_checked:Yj7 YaJF(effect_function YUl 5)YLB=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_keys {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->mapped s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs & _ & L & _)E key In;rewrite(proj1 M)in L.
refine(Ybw key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

 
Lemma YcMc {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj7 mark(effect_function YUl 5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yi2 e x ev rec ->evaluate(q,x)=(r,z) ->YaU r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(body,e)=(o,y) ->YaU o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
refine(proj1(Yzp body e Q T _(Yoq _ _ Q T YUl _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YUl in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.


 
Lemma YbwT {F}(e:state 64 F)ev cur gas:
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
forall q,YaJF q=true ->forall x r z,reached YLB e q x ->Yab x ev ->evaluate(q,x)=(r,z) ->YaU r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)).
Proof.
intros Mx Fr Ev Len Gas FundsU Align Limit q Check y r fin Y Buf Body Flow.
destruct rdc_scope as(Scope & Closed & Root).
pose proof(YOv _ _ _ _ _ _ Scope Closed Root(proj1 Mx)Y Check)as Lex.
destruct(YkqU q Check)as(args & ->).
pose proof(YkNt e y(panLang.Call(Some(None,None))(strlit "memcpy")args)args ev cur gas Mx Fr Ev Len Gas FundsU Align Limit Lex(conj eq_refl eq_refl)Buf)as Span.
pose proof(YN _ _(proj1 Mx)_ _ Y)as Cy.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 6)(panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)y fin _ Cy Body). }
destruct(YbI _ _ _ _ _ Body Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
destruct(call_none _ _ _ _ Body)as(p & ls & rt & rv & out & En & Copy & ->).
destruct(YjEw y out args p ls rt rv ev Cy En Span Buf Copy)as(G & W).
exact(conj G W).
Qed.
Example rdc_nullary:exists c,YfR(n2w 62)dispatcher=Some(c,Some(YkV(strlit "op_returndatacopy"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Lemma YkqR {F}(start e y:state 64 F)ev rec a v cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YLB e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->
evaluate(YLB,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YcMc start e y YLB YaJF ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YBk _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark x r z At Bx Body Fl;exact(YbwT e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YbDQ x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma YkqW {F}(start e y:state 64 F)ev rec l cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YLB e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->placeP e ev rec l ->
evaluate(YLB,e)=(o,y) ->YaU o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YcMc start e y YLB YaJF ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y1I _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W & Pl & L88)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark x r z At Bx Body Fl;exact(YbwT e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YdMa x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma YkqT {F}(start origin e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YLB e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yaw e ev rec ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
YQI origin e ev rec ->evaluate(YLB,e)=(o,y) ->YaU o ->YQI origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YcMc start e y YLB YaJF ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>YaPy origin x z ev rec E)_ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(Yb3h _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0 & Ku0 & Wu0)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & Kz & _ & Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(Yb3W k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark x r z At Bx Body Fl;exact(YbwT e ev cur gas M Fr(proj1(proj1 Live))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YdFl origin x z ev rec Gl W Bx Sx Sz Px).
Qed.

Lemma YkqP {F}(start origin e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YLB e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Ydo origin e ev rec ->evaluate(YLB,e)=(o,y) ->YaU o ->Ydo origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YcMc start e y YLB YaJF ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>YqN origin x z ev rec E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YjI _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0 & Ob)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark x r z At Bx Body Fl;exact(YbwT e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo & Hi);destruct A as([(off & L & ->)|Hi'] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Theorem Ycxj input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 62)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab s ev ->Y7 s ->cellP s ev rec a(memory s a) ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YbKH input ctxt s0 k s t ev rec(n2w 62)(strlit "op_returndatacopy")YLB a D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YkqR start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem YgK1 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 62)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yab s ev ->Y7 s ->placeP s ev rec l ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YdIe input ctxt s0 k s t ev rec l(n2w 62)(strlit "op_returndatacopy")YLB D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YkqW start _ y ev rec l cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem YdOU input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 62)) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w 62))in *.
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YQI s z ev rec).
{ intros z r Run Good;destruct rdc_nullary as(cost & R);pose proof rdc_lookup as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YLB FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YLB(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>YQI s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YaPy s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YkqT start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YaPx)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yie)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx HostMemory.HostMemory)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem Yc3F input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 62)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;set(en:=YaY s(n2w 62)).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y3o s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost & R);pose proof rdc_lookup as Fn.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YLB FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YLB(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Ydo s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YqN s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YkqP start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow ||contradiction.
Qed.

Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.

Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import SourceSemantics.
Import QjM.

 
Theorem Ykq0 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YgK1 input ctxt s0 k a out ev rec l cur gas D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Lc Gc Gc2 Alc Rfc Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(YdOU input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(Yc3F input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Ycxj input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Lc Gc Gc2 Alc Rfc Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem YkqX input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YdOU input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YbBO a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(Yb3X a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(Yc3F input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(Ycxj input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Lc Gc Gc2 Alc Rfc Call).
- exact C.
Qed.


Import list.
Import alist.
Import extra.
Import Qasy Qpl QauY QauZ Qau0 QR0.
 
Lemma Yafh {F}(u t:state 64 F)args b ls rt rv ev:
panSem.code u=Yi ->QJ.entry_call u(strlit "buffer_read")args b ls rt ->
(forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Y8(memory u)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32)) ->
Yab u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
globals t=globals u /\YdA u t(w2n(Y8(memory u)ev 24))(w2n(Y8(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av eq_refl eq_refl)as(From & To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp & _ & Floor & Len & Cap).
assert(R:globals t=globals inner /\YdA inner t(w2n w)(w2n w0)).
{ apply(YbbY inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];
try(unfold inner,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
destruct R as(G & W);split;[exact G|intros a A;apply W;lia].
Qed.
Lemma Ybw6 {F}(e:state 64 F)ev cur gas bs:
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
forall site args x p ls rt r z,reached YFW e site x ->YJ site(strlit "buffer_read")args ->Yab x ev ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)).
Proof.
intros Me Fr Ev Len Gas Fu Al Lim Base site args x p ls rt r z Y Here Buf En Body Flow.
assert(Mark:Yc4a site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(YhQa e x site(proj1 Me)Y Mark)as Lex.
pose proof(Yiaf e x site args bs ev cur gas Me Fr Ev Len Gas Fu Al Lim Base Lex Here Buf)as Span.
pose proof(YN _ _(proj1 Me)_ _ Y)as Cy.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yafh x z args p ls rt rv ev Cy En Span Buf Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body).
Qed.

Definition Yamu(w:mlstring)f:=YUl f || bool_decide(f=w).
Example reader_checked:Yj7(fun _=>false)(effect_function(Yamu(strlit "buffer_read"))5)YFW=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YcMd {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj7 mark(effect_function(Yamu w)5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yi2 e x ev rec ->evaluate(q,x)=(r,z) ->YaU r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->YJ site w args ->Yi2 e x ev rec ->
QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
globals z=globals x /\YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdA x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->
Yab x ev ->Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(body,e)=(o,y) ->YaU o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
refine(proj1(Yzp body e Q T _(Yoq _ _ Q T(Yamu w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Yamu,YUl in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G & W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:Yi2 e z ev rec)by(apply(Y3v e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma YkwO {F}(start e y:state 64 F)ev rec a v cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YFW e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->cellP e ev rec a v ->
evaluate(YFW,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YcMd start e y YFW(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YBk _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(Ybw6 e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YbDQ x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma YkwW {F}(start e y:state 64 F)ev rec l cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YFW e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->placeP e ev rec l ->
evaluate(YFW,e)=(o,y) ->YaU o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YcMd start e y YFW(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y1I _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W & Pl & L88)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(Ybw6 e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YdMa x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma YkwS {F}(start origin e y:state 64 F)ev rec cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YFW e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yaw e ev rec ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
YQI origin e ev rec ->evaluate(YFW,e)=(o,y) ->YaU o ->YQI origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YcMd start e y YFW(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>YaPy origin x z ev rec E)_ _ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(Yb3h _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0 & Ku0 & Wu0)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & Kz & _ & Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(Yb3W k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(Ybw6 e ev cur gas bs M Fr(proj1(proj1 Live))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YdFl origin x z ev rec Gl W Bx Sx Sz Px).
Qed.

Lemma YkwL {F}(start origin e y:state 64 F)ev rec cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YFW e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
Ydo origin e ev rec ->evaluate(YFW,e)=(o,y) ->YaU o ->Ydo origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YcMd start e y YFW(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>YqN origin x z ev rec E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YjI _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0 & Ob)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(Ybw6 e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo & Hi);destruct A as([(off & L & ->)|Hi'] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


 
Theorem YfBi {F}(s t:state 64 F)ev rec(op:word 64)a:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yen ev rec a ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)) ->
evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Hand Action Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem Yj9M {F}(s t:state 64 F)ev rec l(op:word 64):
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->placeP z ev rec l) ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem YjzZ {F}(s t:state 64 F)ev rec(op:word 64):
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->YQI s z ev rec) ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in *.
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YaPx)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yie)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

 
Lemma YbWB {F}(s t:state 64 F)(data:bool)(P:state 64 F->Prop)z r:
mapped s ->eval s Yan=Some(ValWord(Y0T data)) ->evaluate(Yz,s)=(None,t) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall e o y,Yl e=Yl s ->reached Yz s YFW e ->Ya e(strlit "base")(n2w 3) ->
evaluate(YFW,e)=(o,y) ->Yaf o ->P y) ->
evaluate(dispatcher,YaY s(Y0T data))=(r,z) ->Yaf r ->P z.
Proof.
intros M Fetch Call Frame BodyR Step Flow.
pose proof(Yis Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(en:=YaY s(Y0T data))in *.
assert(Route:exists cost,YfR(Y0T data)dispatcher=Some(cost,Some(YkV(copy_name data))))by(destruct data;eexists;reflexivity).
assert(Look:lookup_code Yi(copy_name data)(@nil(panSem.v 64))=Some((YbpD data),(FEMPTY,One)))by exact(YwS _ _(copy_lookup_handler data)).
assert(LeafRule:forall v o' last,Yl v=Yl s ->reached Yz s(copy_leaf(Ycjt data)(Ycjo data))v ->
evaluate(copy_leaf(Ycjt data)(Ycjo data),v)=(o',last) ->Yaf o' ->P last).
{ intros v o' last Same Hv Run' Fl'.
eapply(Yh91 v last _ _ o' P Frame(YN _ _(proj1 M)_ _ Hv));[|exact Run'|exact Fl'].
intros ls fin' out En Base Body' Good'.
apply(BodyR(set_locals ls(dec_clock v))out fin' Same);[|exact Base|exact Body'|exact Good'].
eapply reached_child;[eapply reached_child;[exact Hv|apply seq_left_run]|eapply called_run;exact En]. }
apply(YeL0 en z(Y0T data)(copy_name data)(YbpD data)r P Frame Route Look eq_refl M);[|exact Step|exact Flow].
intros fin o Tick Body Good.
assert(Entry:QJ.entry_call en(copy_name data)[](YbpD data)FEMPTY One)
by(exists[];split;[reflexivity|split;[rewrite(proj1 M:panSem.code en=Yi);exact Look|exact Tick]]).
destruct Route as(cost & R);pose proof(YEN _ _ _ _ _ _ _ R(eq_refl:Ya en(strlit "op")(Y0T data))Dispatch)as Leaf.
set(u:=set_locals FEMPTY(dec_clock en))in *.
assert(Hit:reached Yz s(YbpD data)u)by(eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exact Entry]).
destruct data.
- change(evaluate(Dec(strlit "msg")One(Yf3 112)(copy_leaf(Ycjt true)(Ycjo true)),u)=(o,fin))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;destruct(eval u(Yf3 112))as[v|]eqn:Val;[|injection Body as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection Body as <- <-;contradiction].
lazymatch type of Body with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r' last]eqn:Body2 end;injection Body as <- <-.
lazymatch goal with |-P ?dest=>apply(Frame last dest eq_refl)end.
apply(LeafRule(set_var(strlit "msg")v u)r' last eq_refl);[|exact Body2|exact Good].
eapply reached_child;[exact Hit|apply dec_run;[exact Val|exact Sh]].
- exact(LeafRule u o fin eq_refl Hit Body Good).
Qed.

 
Ltac copy_entry_facts s e ev Same Buf Arena:=
let MG:=fresh "MG" in let Gs:=fresh "Gs" in
assert(MG:Yx e=Yx s)by exact(f_equal(@Yx _)Same);
assert(Gs:forall q,Yj e ev q=Yj s ev q)by(intros q;unfold Yj;rewrite(f_equal fst MG:memory e=memory s);reflexivity);
let Be:=fresh "Be" in let Ae:=fresh "Ae" in
assert(Be:Yab e ev)by exact(Yej s e ev MG Buf);
assert(Ae:Y7 e)by exact(YacU s e(eq_sym(f_equal snd MG))Arena).

Theorem Ybc1 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(Y0T data)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfBi s t ev rec _ a Fetch M Fr Gap Hand);[|exact Call].
intros z r Step Flow.
apply(YbWB s t data _ z r M Fetch Call(fun x y E=>cellP_data x y ev rec a(memory s a)(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaU o)by(destruct o;exact Good ||contradiction).
exact(YkwO start e y ev rec a(memory s a)cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Cls Ra N32 N40 Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(cellP_data s e ev rec a(memory s a)MG Live)Body Fl).
Qed.
Theorem YejE input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(Y0T data)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Yj9M s t ev rec l _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(YbWB s t data _ z r M Fetch Call(fun x y E=>placeP_data x y ev rec l(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaU o)by(destruct o;exact Good ||contradiction).
exact(YkwW start e y ev rec l cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(placeP_data s e ev rec l MG Live)Body Fl).
Qed.
Theorem Ycjq input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(Y0T data)) ->
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YjzZ s t ev rec _ Fetch M Fr Low Gap);[|exact Call].
intros z r Step Flow.
apply(YbWB s t data _ z r M Fetch Call(fun x y E=>YaPy s x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaU o)by(destruct o;exact Good ||contradiction).
exact(YkwS start s e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap
(Yei s e ev rec MG Sx)Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base
(YaPy s s e ev rec MG(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))Body Fl).
Qed.
Theorem Ycjl input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(Y0T data)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y3o s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(YbWB s t data _ z r M Fetch Call(fun x y E=>YqN s x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaU o)by(destruct o;exact Good ||contradiction).
exact(YkwL start s e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(YqN s s e ev rec MG(conj Sx(fun _ _=>eq_refl)))Body Fl).
Qed.

 
Theorem YfHv input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(Y0T data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YejE input ctxt s0 k a out data ev rec l cur gas D Root Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(Ycjq input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(Ycjl input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Ybc1 input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem copy_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->eval a Yan=Some(ValWord(Y0T data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yab a ev ->Y7 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->Ycn out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(Ycjq input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YbBO a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(Yb3X a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n Yy)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(Ycjl input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(Ybc1 input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qon.

Module QBF.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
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
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import lemmas.
Import QamZ Qla Qhw QeT QaoY QapG QgM Que Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import QPx Qd9 Qa3 Qjb QaoZ.
Import QaDO QaNo QaPX QaPW QcL Qbj Qcy QsD Qad Qnv QeV QpD Qaf.
Import QaGW Qbr QdX Qbw Qfo QOM.

Import QqR QT QU.
Import QG0 QaY Qa0 QaP QaF Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import Qff Qat.
Import QaWA QN.
Import Qrn QAm QDR Qdw Qfk Qam QtR QMr QaL Qae QhD Qdl.
Import Qw3.

Import alignment.
Import Q3z QbY Qan Qw3 Qff.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition Ycqv:=match Yh guestFn_op_keccak with
|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ q)))))))=>q
|_=>panLang.Skip end.
Definition YaB1(p:prog 64):=match p with
|DecCall name _ f[]_=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=Ycqv)
|_=>false end.
Lemma YcVl p:YaB1 p=true ->p=Ycqv.
Proof. unfold YaB1;destruct p;try discriminate;match goal with |-context[match ?es with[]=>_ | _=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_ & E);now apply bool_decide_spec in E. Qed.

 
Lemma Yjmb {F}(s t:state 64 F)src len dst st pad out n a:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
(w2n a+8<=w2n st \/w2n st+200<=w2n a) ->(w2n a+8<=w2n pad \/w2n pad+136<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap F1 F2 Fit R1 R2 R3 E.
apply(YbmN s t src len dst st pad out n C St Pad D L As Ap F1 F2 Fit E(Yij a(memory s a))).
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.


Import Qagw QOh Qfk Qdw QbL Qat Qae QlM QgM QqO QEg Qd9 QaNo Qa0.
Lemma seq_split {F}(p q:prog 64)(s t:state 64 F)r:evaluate(Seq p q,s)=(r,t) ->
(exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(r,t)) \/(r<>None /\evaluate(p,s)=(r,t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[rr|]m]eqn:Pe;[right;injection E as <- <-;split;[discriminate|reflexivity]|left;exists m;split;[reflexivity|exact E]].
Qed.

 
Definition YcqN:=match Ycqv with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition YcqO:=match YcqN with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition Yb2d:=match YcqO with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition YgfS:=match Yb2d with Seq p _=>p |_=>panLang.Skip end.
Definition YcVB:=match Yb2d with Seq _ q=>q |_=>panLang.Skip end.
Definition Yb2e:=match YcVB with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition YgfU:=match Yb2e with Seq p _=>p |_=>panLang.Skip end.
Definition YcqP:=match Yb2e with Seq _ q=>q |_=>panLang.Skip end.
Definition YgfT:=match YcqP with Seq p _=>p |_=>panLang.Skip end.
Definition YdCC:=match YcqP with Seq _ q=>q |_=>panLang.Skip end.
Definition kt_pc:=match YdCC with Seq p _=>p |_=>panLang.Skip end.
Definition kt_ret:=match YdCC with Seq _ q=>q |_=>panLang.Skip end.
Example kt_shapes:
Yb2e=Seq YgfU YcqP /\YcqP=Seq YgfT YdCC /\YdCC=Seq kt_pc kt_ret /\
YgfU=panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")] /\
kt_ret=panLang.Return(panLang.Const(n2w 0)) /\
(exists args,YgfT=panLang.Call(Some(None,None))(strlit "stack_push")args) /\
(exists args,kt_pc=panLang.Call(Some(None,None))(strlit "pc_add")args).
Proof. cbv;repeat split;eexists;reflexivity. Qed.

 
Definition YPo {F}(root:prog 64)(e0:state 64 F)(R:state 64 F->Prop)f:=forall y args b ls sh o u,R y ->
QJ.reached root e0(panLang.Call(Some(None,None))f args)y ->QJ.entry_call y f args b ls sh ->
evaluate(b,set_locals ls(dec_clock y))=(o,u) ->Yaf o ->R u.
 
Lemma YdjC {F}(R:state 64 F->Prop)(RS:forall a b,Yx b=Yx a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:
QJ.reached root e0(DecCall key sh f args tail)s ->
(forall b ls rt,QJ.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaU o ->R z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->YaU r ->R t.
Proof.
intros At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail & Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction];apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))
by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as <- <-;match goal with |-R ?endp=>exact(RS z endp eq_refl(Tail v u z o B AtT Z Flow))end.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with |-R ?endp=>exact(RS u endp eq_refl(Raised exn u B))end.
Qed.

 
Lemma YjnH {F}(y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F):
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
R y ->QJ.reached root e0 YcqP y ->evaluate(YcqP,y)=(r,z) ->YaU r ->R z.
Proof.
intros RS RPush RPc Ry At Run Flow.
destruct kt_shapes as(_ & Ept & Epc & _ & Eret & (pa & Epush) & (ca & Epca)).
rewrite Ept in Run,At;pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_left_run _ _ _))as AtP;rewrite Epush in AtP.
destruct(seq_split _ _ _ _ _ Run)as[(m & P1 & Rest)|(Nn & P1)].
- assert(Rm:R m).
{ rewrite Epush in P1;apply(YbXU R RS(strlit "stack_push")pa y m None);[|exact P1|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl). }
pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtR;rewrite Epc in Rest,AtR.
pose proof(QJ.reached_child _ _ _ _ _ _ AtR(QJ.seq_left_run _ _ _))as AtC;rewrite Epca in AtC.
destruct(seq_split _ _ _ _ _ Rest)as[(m2 & P2 & Last)|(Nn2 & P2)].
+ assert(Rm2:R m2).
{ rewrite Epca in P2;apply(YbXU R RS(strlit "pc_add")ca m m2 None);[|exact P2|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl). }
rewrite Eret in Last;destruct(Ybj1 _ _ _ _ Last)as(Mz & Gz).
apply(RS m2 z);[unfold Yx;rewrite Mz,Gz;reflexivity|exact Rm2].
+ rewrite Epca in P2;apply(YbXU R RS(strlit "pc_add")ca m z r);[|exact P2|exact Flow].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl).
- rewrite Epush in P1;apply(YbXU R RS(strlit "stack_push")pa y z r);[|exact P1|exact Flow].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl).
Qed.


Import Qav Qom.
 
Definition kkept(hp0 a:word 64):=(w2n YF<=w2n a /\w2n a+8<=w2n hp0) \/w2n hp0+32<=w2n a.
 
Lemma YjnJ {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yo x hp0 ->w2n hp0+32<=w2n Yy ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
QJ.reached root e0 Yb2e y ->evaluate(Yb2e,y)=(r,z) ->YaU r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_shapes as(Ev & _ & _ & Erel & _ & _ & _).
rewrite Ev in Run,At;destruct(seq_split _ _ _ _ _ Run)as[(m & P1 & Rest)|(Nn & P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Erel in P1;destruct(Yabp y m hp0 Cy Mk P1)as(_ & Mm & Gm).
assert(Rm:R m).
{ apply RB;[exact HL32| |].
- apply fmap_eq_flookup;intro key;rewrite Gm,Gy,!FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[<-|Nk];[unfold Yo in Hp;rewrite Hp;reflexivity|reflexivity].
- intros a A;rewrite Mm;exact(Ky a A). }
exact(YjnH m z r R root e0 RS RPush RPc Rm AtN Rest Flow).
- rewrite Erel in P1.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 6)(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(YbI _ _ _ _ _ P1 Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Er & _).
exfalso;exact(Nn Er).
Qed.


Import Qom Qbe.
 
Lemma YaRt {F} name args b ls sh(y u:state 64 F)ex:primitive_evm_safe_callee 6 name=true ->panSem.code y=Yi ->
QJ.entry_call y name args b ls sh ->evaluate(b,set_locals ls(dec_clock y))=(Some(Exception(strlit "EvmErr")ex),u) ->False.
Proof.
intros S C(vs & _ & L & _)E;rewrite C in L.
exact(Yju 6 name S vs b ls sh L(set_locals ls(dec_clock y))u ex C E).
Qed.
Example kt_read_shape:exists sh args,YcVB=DecCall(strlit "v")sh(strlit "u256_from_be")args Yb2e.
Proof. cbv;do 2 eexists;reflexivity. Qed.
Example u256_safe:primitive_evm_safe_callee 6(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.
Example u256_reader:arithmetic_reader 5(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YjnI {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yo x hp0 ->w2n hp0+32<=w2n Yy ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
QJ.reached root e0 YcVB y ->evaluate(YcVB,y)=(r,z) ->YaU r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_read_shape as(sh & args & Eh);rewrite Eh in Run,At.
revert Run Flow;apply(YdjC R RS root e0(strlit "v")sh(strlit "u256_from_be")args Yb2e y z r At);intros b ls rt Enter;split.
2:{ intros ex u E;exfalso;exact(YaRt _ _ _ _ _ y u ex u256_safe Cy Enter E). }
intros v u z1 o Rd AtT Tail Fl.
destruct(YAp y u(strlit "u256_from_be")_ _ _ _ _ u256_reader Cy Enter Rd)as(Mu & Gu).
apply(YjnJ x(set_var(strlit "v")v(set_locals(locals y)u))z1 o R root e0 hp0 q);try assumption.
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Rd);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.


Import ProtectedGlobal Qav QgM.
 
Lemma Ycqs {F}(s t:state 64 F)args r:panSem.code s=Yi ->
evaluate(discard "keccak256" args,s)=(r,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_eq_flookup;intro key.
assert(K:routine_keeps_global key 8(strlit "keccak256")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(Yvk key 8)(discard "keccak256" args)K s t r C E).
Qed.
Example kt_hash_shape:Yb2d=Seq YgfS YcVB /\
exists src,YgfS=discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")].
Proof. cbv;split;[reflexivity|eexists;reflexivity]. Qed.

 
Lemma Yjmh {F}(y:state 64 F)src b ls rt:panSem.code y=Yi ->
QJ.entry_call y(strlit "keccak256")[src;Var Local(strlit "n");Var Local(strlit "out")]b ls rt ->exists nv,Ya y(strlit "n")nv.
Proof.
intros Cu(vs & Av & L & _).
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[clear L|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
exists nv;unfold Ya.
cbn[extra.OPT_MMAP]in Av;destruct(eval y src)in Av;[|discriminate Av].
cbn[eval]in Av;destruct(FLOOKUP(locals y)(strlit "n"))as[w|]eqn:N in Av;[|discriminate Av].
destruct(FLOOKUP(locals y)(strlit "out"))in Av;[|discriminate Av].
rewrite N;injection Av;intros;subst;reflexivity.
Qed.

 
Lemma YjnF {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q st pad:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Ya y(strlit "out")hp0 ->
Yo x hp0 ->w2n YF<=w2n hp0 ->w2n hp0+32<=w2n Yy ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YF ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
QJ.reached root e0 Yb2d y ->evaluate(Yb2d,y)=(r,z) ->YaU r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_hash_shape as(Es & src & Eh);rewrite Es in Run,At.
destruct(seq_split _ _ _ _ _ Run)as[(m & P1 & Rest)|(Nn & P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Eh in P1.
pose proof(call_none _ _ y m P1)as(b0 & ls0 & rt0 & v0 & z00 & En0 & _);destruct(Yjmh y src b0 ls0 rt0 Cy En0)as(nv & Mn).
pose proof(Ycqs y m _ None Cy P1)as Gm.
assert(Sty:FLOOKUP(globals y)(strlit "keccak_st")=Some(ValWord st)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact St]. }
assert(Pady:FLOOKUP(globals y)(strlit "keccak_pad")=Some(ValWord pad)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact Pad]. }
assert(Fr:w2n YF=2701132496)by reflexivity.
assert(HLv:w2n Yy=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Km:forall a,kkept hp0 a ->memory m a=memory y a).
{ intros a A;unfold kkept in A.
apply(Yjmb y m src(Var Local(strlit "n"))(Var Local(strlit "out"))st pad hp0 nv a Cy Sty Pady Mo Mn As Ap);
[lia|lia|lia|lia|lia|lia|exact P1]. }
destruct(call_none _ _ y m P1)as(b & ls & rt & v & z0 & En & Ev & ->).
refine(YjnI x(set_locals(locals y)z0)z r R root e0 hp0 q _ _ Hp Fit _ _ RB RS RPush RPc AtN Rest Flow).
+ cbn[set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
+ exact Mk.
+ rewrite Gm;exact Gy.
+ intros a A;rewrite(Km a A);exact(Ky a A).
- rewrite Eh in P1;exfalso.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 6)(discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(YbI _ _ _ _ _ P1 Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Er & _).
exact(Nn Er).
Qed.


Import Qam.
Example kt_bind_shapes:
(exists sh args,YcqO=DecCall(strlit "s")sh(strlit "sat_word")args Yb2d) /\
(exists sh,YcqN=DecCall(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]YcqO) /\
(exists sh,Ycqv=DecCall(strlit "mark")sh(strlit "heap_mark")[]YcqN).
Proof. cbv;split;[|split];repeat eexists;reflexivity. Qed.
Example kt_callee_facts:primitive_evm_safe_callee 6(strlit "sat_word")=true /\arithmetic_reader 5(strlit "sat_word")=true /\
primitive_evm_safe_callee 6(strlit "alloc")=true /\primitive_evm_safe_callee 6(strlit "heap_mark")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YjnK {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q st pad:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Ya y(strlit "out")hp0 ->
Yo x hp0 ->w2n YF<=w2n hp0 ->w2n hp0+32<=w2n Yy ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YF ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
QJ.reached root e0 YcqO y ->evaluate(YcqO,y)=(r,z) ->YaU r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as((sh & args & E) & _);destruct kt_callee_facts as(Safe & Rd & _).
rewrite E in Run,At;revert Run Flow;apply(YdjC R RS root e0(strlit "s")sh(strlit "sat_word")args Yb2d y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YaRt _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Ev AtT Tail Fl.
destruct(YAp y u(strlit "sat_word")_ _ _ _ _ Rd Cy Enter Ev)as(Mu & Gu).
refine(YjnF x(set_var(strlit "s")v(set_locals(locals y)u))z1 o R root e0 hp0 q st pad _ Mk Mo Hp Hf Fit St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.

 
Lemma YjnG {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 st pad:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->
Yo x hp0 ->w2n YF<=w2n hp0 ->w2n hp0<=w2n Yy ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YF ->
globals y=globals x ->memory y=memory x ->
(forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
QJ.reached root e0 YcqN y ->evaluate(YcqN,y)=(r,z) ->YaU r ->R z.
Proof.
intros Cy Mk Hp Hf Hlim St Pad As Ap Sp Pf Gy My RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_ & (sh & E) & _);destruct kt_callee_facts as(_ & _ & Safe & _).
rewrite E in Run,At;revert Run Flow;apply(YdjC R RS root e0(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]YcqO y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YaRt _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Al AtT Tail Fl.
pose proof Enter as(vs & Args & Look & _);rewrite Cy in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as Eb;subst bytes.
destruct(YdK(set_locals ls(dec_clock y))u(n2w 32)v Cy Arg Al)as(h & Orig & Room & Limit & -> & Mem & G).
assert(Eh:h=hp0).
{ unfold Yo in Hp;rewrite<-Gy in Hp;change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h))in Orig;rewrite Hp in Orig;injection Orig as Eq;exact(eq_sym Eq). }
subst h.
assert(W32:w2n(n2w 32:word 64)=32)by reflexivity.
assert(HL:w2n Yy=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
pose proof(Room Hlim)as R0;rewrite W32 in R0.
refine(YjnK x(set_var(strlit "out")(ValWord hp0)(set_locals(locals y)u))z1 o R root e0 hp0(Yaa hp0(n2w 32))st pad _ Mk _ Hp Hf _ St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Al);exact Cy.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- lia.
- cbn[set_var set_locals globals];rewrite G;exact(f_equal(fun g=>g |+ (strlit "heap_ptr",ValWord(Yaa hp0(n2w 32))))Gy).
- intros a _;cbn[set_var set_locals memory];rewrite Mem;change(memory y a=memory x a);rewrite My;reflexivity.
Qed.

 
Lemma YcVk {F}(x z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 st pad:
panSem.code x=Yi ->
Yo x hp0 ->w2n YF<=w2n hp0 ->w2n hp0<=w2n Yy ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YF ->
(forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yx b=Yx a ->R a ->R b) ->
YPo root e0 R(strlit "stack_push") ->YPo root e0 R(strlit "pc_add") ->
QJ.reached root e0 Ycqv x ->evaluate(Ycqv,x)=(r,z) ->YaU r ->R z.
Proof.
intros Cx Hp Hf Hlim St Pad As Ap Sp Pf RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_ & _ & (sh & E));destruct kt_callee_facts as(_ & _ & _ & Safe).
rewrite E in Run,At;revert Run Flow;apply(YdjC R RS root e0(strlit "mark")sh(strlit "heap_mark")[]YcqN x z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YaRt _ _ _ _ _ x u ex Safe Cx Enter Ex). }
intros v u z1 o Mkr AtT Tail Fl.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock x))u(Var Global(strlit "heap_ptr"))hp0 v Hp Mkr)as(-> & ->).
refine(YjnG x(set_var(strlit "mark")(ValWord hp0)(set_locals(locals x)(empty_locals(set_locals ls(dec_clock x)))))z1 o R root e0 hp0 st pad _ _ Hp Hf Hlim St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- exact Cx.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- reflexivity.
- reflexivity.
Qed.


Import QjM.
 
Definition YqR:=Yh guestFn_op_keccak.
Lemma YdCj:Yj7 YaB1(effect_function Y8m 5)YqR=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.


 
Definition kkeys:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Lemma YaB6 {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->
panSem.code s=Yi ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key kkeys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name C(vs & _ & L & _)E key In;rewrite C in L.
refine(Ybw key 8 f _ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
 
Lemma YcPS {F}(s t:state 64 F)args p ls rt r:
panSem.code s=Yi ->QJ.entry_call s(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs & _ & L & _)E key In;rewrite C in L.
refine(Ybw key 8(strlit "extend_memory")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.


Import QbP Qm1 Qgb.
 
Lemma Yc22 {F}(s t:state 64 F)ret:mapped s ->Y7 s ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->Y7 t.
Proof. intros M A E;exact(YvL walk_helpers Ydej(Yh guestFn_stack_push)ltac:(vm_compute;reflexivity)s t _ M A E Logic.I). Qed.
 
Lemma Yc25 {F}(s t:state 64 F)args p ls rt r:
panSem.code s=Yi ->QJ.entry_call s(strlit "stack_push")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs & _ & L & _)E key In;rewrite C in L.
refine(Ybw key 8(strlit "stack_push")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.


Import Qd6 Qet QRW QHj Qxl Qon Qjf Qb8 QhS QZ QbQ Qxp Qer QjM Qab Qbv Qaa QB3 QBq Qkp Qaw.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YcVi {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start YqR e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,YcE f=true ->YJ site f args ->YcC YqR e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
Yaw x ev rec ->Yaw z ev rec ->P x ->P z) ->
Yo e hp0 ->w2n YF<=w2n hp0 ->w2n hp0<=w2n Yy ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YF ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(YqR,e)=(o,y) ->YaU o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0 & Roof & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec /\Yo x hp0 /\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx & Sx & Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YCq e x z ev rec D Bx)|]].
unfold Yo in *;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(Yzp YqR e Q T _(Yoq _ _ Q T Y8m _ M 5)M YaB1 _ YqR YdCj e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx & Sx & Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y8m in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(YaB6 x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI YqR e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold Yo in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YaB6 x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(YjI YqR e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold Yo in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YcPS x z args YcX ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in *;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px & Bx & Hx & Sx & Dx)Body Fl;apply YcVl in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yi2 e y' ev rec)by(apply(Y3v e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in *;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YPo YqR e Q(strlit "stack_push")).
{ unfold YPo;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YjI YqR e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(Yc25 y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs & _ & L & _);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybw(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YB4 y0 args b ls sh(proj1 My)Enter)as(-> & Width).
pose proof(proj1(proj1 Bk))as(Vy & _ & _ & Sty).
pose proof(Ya7y(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(Yc22(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in *;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base & sp & cap & fp & top & B8 & S16 & C232 & Le & (Pos & Le1024) & _).
destruct(YNP(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_ & _ & Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YPo YqR e Q(strlit "pc_add")).
{ unfold YPo;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YaB6 y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YjI YqR e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yio y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YFB y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YcVk x z r Q YqR e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QBF.

Module Q8s.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QsS QSr QeX Qf7 QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

 
Definition YaOb {F}(en:state 64 F)(hp0:word 64)bs tx msg owns a:=exists old fresh warm,
List.Forall2(YaP en bs)(block_rows++[YaC])old /\
List.Forall2(YaP en tx)tx_rows fresh /\List.Forall2(YaP en msg)message_access_rows warm /\
YcS en hp0 owns((old++fresh)++warm) /\YhQ bs tx msg((old++fresh)++warm)a.

Lemma Ybfc {F}(en:state 64 F)hp0 bs tx msg fence first owns:
YZ en bs tx msg fence first owns ->Yo en hp0 ->
forall a,YaOb en hp0 bs tx msg owns a ->w2n a+8<=w2n hp0.
Proof.
intros(h & old0 & fresh0 & warm0 & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr0 & Unique & Bounds)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
intros a(old & fresh & warm & B0 & T0 & W0 & Gr & [B|[T|[Msg|(r & b & n & I & Seg & Cell)]]]);unfold YA in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu en hp0 _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
Qed.

 
Lemma YfBr {F}(en x:state 64 F)hp0 stop bs tx msg fence first frames owns:
YZ en bs tx msg fence first owns ->
(forall p r,List.In(p,r)frames ->forall b len,Yef en p b len ->owns b len /\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->Ycp en p r) ->
Yo en hp0 ->Yo x stop ->aligned 3 stop ->w2n hp0<=w2n stop<=w2n Yy ->
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs x=memaddrs en ->be x=be en ->
(forall a,YaOb en hp0 bs tx msg owns a ->memory x a=memory en a) ->
(forall p r,List.In(p,r)frames ->forall tab,Yj en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w) ->
Ycn x bs tx msg fence first frames.
Proof.
intros Rt Res Full H0 Hx Al Span BG TG Dom Be Kl Five.
exists owns;split.
- apply(YaDG en x bs tx msg fence first hp0 stop owns Rt H0 Hx Al Span BG TG Dom Be).
intros o f w B T W G a A;apply Kl;exists o,f,w;auto.
- intros p r I b len Seg.
destruct(Full p r I)as(tab & keys & nodes & ord & cap & size & stride & P136 & _).
destruct(Five p r I tab P136)as(K136 & Kh).
exact(Res p r I b len(YAS en x p tab b len P136 K136 Kh Seg)).
Qed.
End Q8s.

Module QxX.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QQt QBl Qk5 Qt3 QMF QeJ Qbv QZq.
Import QsS QeX QnQ QCq QaR Qbo.
Import Qae QbL Qat Qiu QBF Qom.
Local Opaque Yi guestAst evaluate.

 
Lemma YlTH {F}(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->memory y=memory x ->memaddrs y=memaddrs x ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall low,YaG low(globals x) ->YaG low(globals y)) ->
xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Mem Dom Gk Grow(Sx & Px & Plx & L88).
destruct(YPz x ev rec tail Px)as(hp & Hp).
split;[|split;[apply(YQP x y root stack ev rec tail hp N Px Hp Dom Grow);intros;rewrite Mem;reflexivity|]].
- unfold Yaw,YZm,Ya0,YD,Ybd,Yge,YtW,Yj in *.
rewrite !Gk by(intro E;discriminate E);rewrite ?Mem;exact Sx.
- unfold YBC,Yj in *;rewrite ?Mem;exact(conj Plx L88).
Qed.

 




Import Qd9 Qbe Qon Qet QsG Qaw.
Import QRW QHj Qxl Qjf Qb8 QhS QZ QbQ Qxp Qer QjM Qab Qaa QB3 QBq Qkp.
Local Opaque Yi guestAst evaluate.
 
Lemma reader_invocation {F} root(start:state 64 F)(Q:state 64 F->Prop)f:
arithmetic_reader 5 f=true ->(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
mapped start ->forall site args,YJ site f args ->YcC root start Q site f args.
Proof.
intros Rd Same M site args Here x p ls rt r t At Qx Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YAp x t f args p ls rt r Rd(proj1 Mx)Enter Body)as(Mt & Gt).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
apply(Same x t);[unfold Yx;rewrite Mt,Gt;reflexivity|exact Dom|exact Be|exact Qx].
Qed.
Lemma YbJz:arithmetic_reader 5(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YuX {F} root(start:state 64 F)ev rec:
mapped start ->YG ev ->forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->YJ site f args ->
YcC root start(fun x=>Yaw x ev rec /\Yab x ev /\Y7 x)site f args.
Proof.
intros M Fr site f args Name Here x p ls rt r t At(Sx & Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Se:YcE f=true)by(destruct Name as[->|[->| ->]];reflexivity).
pose proof(Ybri root start ev rec M Fr site f args Se Here x p ls rt r t At Sx Enter Body Fl)as St.
pose proof(copy_keys x t f args p ls rt r Name Mx Enter Body)as K.
pose proof(proj1(proj1 Sx))as Vx.
split;[exact St|split].
- apply(Yio x t ev);[apply K;cbn;tauto| |exact Bf].
destruct Name as[->|[->| ->]].
+ pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))t ev r Mx Fr Vx Body Fl).
+ exact(YFB x t(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
+ exact(YFB x t(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
Qed.


Import Qfq.
Local Opaque Yi guestAst evaluate.
Lemma YbQP:arithmetic_reader 5(strlit "require_not_static")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfWx {F}(start e:state 64 F)body rootf stack ev rec tail l bs tx msg fence first:
panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->
forall site args,YJ site(strlit "extend_memory")args ->
YcC body e(fun x=>(xinv ev rec tail l x /\Ycn x bs tx msg fence first((ev,rec)::tail)) /\Yab x ev /\Y7 x)
site(strlit "extend_memory")args.
Proof.
intros Cs Root M N site args Here x p ls rt r t At((Lx & (owns & Rt & Res)) & Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx & Px & Plx & L88).
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & Asep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Ycz x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a /\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A & B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,YdW x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(YaL4 x ev rec hp a(Yev x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,YaG low(globals x) ->YaG low(globals t)).
{ intros low(h & H & B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(YQP x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(YF1 x pp q b len a(Yev x pp q(Tl pp q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb.
apply Keep;left;lia.
- unfold YBC,Yj in *;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
exists owns;split.
+ apply(YEO x t bs tx msg fence first h h owns Rt H);
[unfold Yo in *;rewrite(Kh _(or_introl eq_refl));exact H|exact Ah|lia
|exact(Kh _(or_intror(or_introl eq_refl)))|exact(Kh _(or_intror(or_intror(or_introl eq_refl))))|exact Dom|exact Be|].
intros a A;apply Lz;change(w2n Yy)with scratchStart in Hi;lia.
+ intros pp q[E|I]b len Seg.
* injection E as E1 E2;subst pp q.
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YAS x t ev tab b len P136);[|intros i Ii|exact Seg].
-- apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
-- apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
* destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(Yev x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YAS x t pp tab' b len Q136);[|intros i Ii|exact Seg].
-- apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
-- apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


 
Lemma Yfpv {F} root(start:state 64 F)ev:
mapped start ->forall site args,YJ site(strlit "alloc")args ->
YcC root start(fun x=>Yab x ev /\Y7 x)site(strlit "alloc")args.
Proof.
intros M site args Here x p ls rt r t At(Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YaRt _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & -> & Arg & ->).
destruct(YdK(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h & Orig & Room & Limit & _ & Mem & G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h))in Orig.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yaa h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split.
- apply(Yio x t ev);[apply Gk;intro E;discriminate E|intros i _;unfold Yj;rewrite Mem;reflexivity|exact Bf].
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & (O1 & O2 & O3 & O4 & O5 & A1 & A2 & A3)).
rewrite Orig in Hp;injection Hp as <-.
change(w2n Yy)with scratchStart in Room,Limit.
pose proof(Room O2)as Up.
exists(Yaa h bytes),fp,sp;split;[split;[exact Gq|split;[rewrite Gk by(intro E;discriminate E);exact Fp|rewrite Gk by(intro E;discriminate E);exact Spp]]|].
repeat split;try lia;[exact(Ymq h bytes)|exact A2|exact A3].
Qed.
End QxX.

Module Qab4.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QsS QSr QeX Qf7 QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QQt QBl Qk5 Qt3 QMF QeJ Qbv QnQ QCq.
Import Q8s QZq QxX.
Local Opaque Yi guestAst evaluate.

 
Definition YfZe {F}(en x:state 64 F)(frames:list(word 64*word 64)):=forall p r,List.In(p,r)frames ->forall tab,Yj en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w.
Definition Ybud {F}(en x:state 64 F)hp0 bs tx msg owns(frames:list(word 64*word 64)):=
(forall a,YaOb en hp0 bs tx msg owns a ->memory x a=memory en a) /\YfZe en x frames.

 
Lemma YiS4 {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->YZ en bs tx msg fence first owns ->Yo en hp0 ->
forall site f args,YcE f=true ->YJ site f args ->
YcC root start(fun x=>xinv ev rec tail l x /\Ybud en x hp0 bs tx msg owns((ev,rec)::tail))site f args.
Proof.
intros M N Ren H0 site f args Se Here x p ls rt r t At(Lx & (Fl & Ff))Enter Body Fl0.
split;[exact(YhsM root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl0)|].
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Lx as(Sx & Px & Plx & L88).
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & Stk) & Bank & Rx).
pose proof Stk as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YCm root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl0)as(_ & _ & Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->Ytw x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,Yls ev rec a ->Ytw x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YBk root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl0))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yls ev rec a).
{ intros a[X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
assert(Owned:forall a,YdW x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YP4 x ev rec base(w2n cap)hp(Yev x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YaL4 x ev rec hp a(Yev x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n Yy)with scratchStart in Hi0.
split.
- intros a A;rewrite(Words a ltac:(pose proof(Ybfc en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fl a A).
- intros pp q I tab T;destruct(Ff pp q I tab T)as(K136 & Kh).
assert(Tx:Yj x pp 136=panSem.Word tab)by(unfold Yj in *;rewrite K136;exact T).
destruct I as[E|I].
+ injection E as E1 E2;subst pp q.
pose proof Act as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
rewrite Tx in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(Yev x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
rewrite Tx in Q136;injection Q136 as <-.
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh i Ii);apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


Lemma Yf16 {F}(en x y:state 64 F)hp0 bs tx msg owns frames:
memory y=memory x ->Ybud en x hp0 bs tx msg owns frames ->Ybud en y hp0 bs tx msg owns frames.
Proof. intros Mem(Fl & Ff);split;[intros a A;rewrite Mem;exact(Fl a A)|intros p r I tab T;rewrite !Mem;exact(Ff p r I tab T)]. Qed.

 
Lemma frozen_frame {F}(en x y:state 64 F)hp0 bs tx msg fence first owns frames:
YZ en bs tx msg fence first owns ->Yo en hp0 ->
(forall p r,List.In(p,r)frames ->YG p /\Ycp en p r) ->
(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
Ybud en x hp0 bs tx msg owns frames ->Ybud en y hp0 bs tx msg owns frames.
Proof.
intros Ren H0 Fr Keep(Fl & Ff);split.
- intros a A;rewrite Keep by(left;exact(Ybfc en hp0 bs tx msg fence first owns Ren H0 a A));exact(Fl a A).
- intros p r I tab T;destruct(Ff p r I tab T)as(K136 & Kh).
destruct(Fr p r I)as(Fp & Pk).
pose proof Pk as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
rewrite T in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof Fp as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n p)in Pf.
split;[rewrite Keep by(right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact K136|].
intros i Ii;rewrite Keep by(right;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia);exact(Kh i Ii).
Qed.


Import Qd9 Qbe Qon Qet QRW QsG Qaw QHj Qxl Qjf Qb8 QhS QZ QbQ Qxp Qer QjM Qab Qaa QB3 QBq Qkp Qfq.
Import Qom QBF Qae QbL Qat Qiu Qbo.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
 
Lemma YiHg {F}(start e en:state 64 F)body rootf stack ev rec tail l hp0 bs tx msg fence first owns:
panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->
YZ en bs tx msg fence first owns ->Yo en hp0 ->
forall site args,YJ site(strlit "extend_memory")args ->
YcC body e(fun x=>(xinv ev rec tail l x /\Ybud en x hp0 bs tx msg owns((ev,rec)::tail)) /\Yab x ev /\Y7 x)
site(strlit "extend_memory")args.
Proof.
intros Cs Root M N Ren H0 site args Here x p ls rt r t At((Lx & (Fz & Ff)) & Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx & Px & Plx & L88).
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & Asep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Ycz x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a /\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A & B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,YdW x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(YaL4 x ev rec hp a(Yev x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,YaG low(globals x) ->YaG low(globals t)).
{ intros low(h & H & B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(YQP x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(YF1 x pp q b len a(Yev x pp q(Tl pp q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb.
apply Keep;left;lia.
- unfold YBC,Yj in *;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n Yy)with scratchStart in Hi0.
split.
+ intros a A;rewrite(Lz a ltac:(pose proof(Ybfc en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fz a A).
+ intros pp q I tab T;destruct(Ff pp q I tab T)as(K136 & Kh5).
assert(Tx:Yj x pp 136=panSem.Word tab)by(unfold Yj in *;rewrite K136;exact T).
destruct I as[E|I].
* injection E as E1 E2;subst pp q.
pose proof Act as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
rewrite Tx in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh5 i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
* destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(Yev x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
rewrite Tx in Q136;injection Q136 as <-.
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh5 i Ii);apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


Import QL4 QK1 QjA.
Local Opaque Yi guestAst evaluate.
 
Lemma YiQC {F}(en x y:state 64 F)root stack ev rec tail l hp0:
nested_frames root stack((ev,rec)::tail) ->Yo en hp0 ->YtC en ev rec tail ->
YfZe en x((ev,rec)::tail) ->globals y=globals x ->memaddrs y=memaddrs x ->
(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N H0 Pen Five G Dom Keep(Sx & Px & Plx & L88).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(Ycz x ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(KS:forall a,scratchStart<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
split;[exact(Ya30 x y ev rec Fe Gap G(fun a A=>KS a ltac:(lia))Sx)|split].
- destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Pen as(ActE & TlE & _).
pose proof Px as(Act & Tl & _).
apply(YQP x y root stack ev rec tail hp N Px Hp Dom).
+ intros low L;unfold YaG in *;rewrite G;exact L.
+ intros a A.
pose proof ActE as(tabE & ke & ne & oe & ce & se & ste & PE & _).
destruct(Five ev rec(or_introl eq_refl)tabE PE)as(K136 & Kh).
assert(Tx:Yj x ev 136=panSem.Word tabE)by(unfold Yj in *;rewrite K136;exact PE).
pose proof Act as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & Own & _).
rewrite Tx in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct A as[(tab & T & D)|(l0 & Lw & i & Ii & ->)].
* rewrite Tx in T;injection T as <-.
destruct D as[->|[->|[(Lo1 & Hi1)|(nds & cpp & Cb & N40 & C80 & Lo2 & Hi2)]]].
-- apply KS;rewrite Off by lia;lia.
-- apply KS;rewrite Off by lia;lia.
-- apply KS;lia.
-- assert(OwnE:YdW en ev a).
{ left;exists tabE;split;[exact PE|right;right;right;exists nds,cpp].
split;[exact Cb|split;[|split;[|split;[exact Lo2|exact Hi2]]]];unfold Yj in *.
- rewrite<-(Kh 40 ltac:(cbn;tauto));exact N40.
- rewrite<-(Kh 80 ltac:(cbn;tauto));exact C80. }
destruct(YxU en ev rec hp0 a(Yev en ev rec ActE)Fe H0 OwnE)as[X|[X|[->| ->]]].
++ apply Keep;left;exact X.
++ apply KS;lia.
++ apply KS;rewrite Off by lia;lia.
++ apply KS;rewrite Off by lia;lia.
* destruct Own as(l1 & data & count & c & L1 & _ & Sl & Lp & _).
rewrite Lw in L1;injection L1 as <-.
apply KS;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ intros a A;apply KS;lia.
+ intros pp q b len In Rs a Cw.
pose proof(TlE pp q In)as Pq.
pose proof Pq as(tq & kq & nq & oq & cq & sq & stq & Q136 & _).
destruct(Five pp q(or_intror In)tq Q136)as(K136 & Kh).
pose proof(YAS en x pp tq b len Q136 K136 Kh Rs)as RsE.
destruct(YF1 en pp q b len a(Yev en pp q Pq)RsE Cw)as(h & Hh & Lo & Hi).
unfold Yo in H0;rewrite H0 in Hh;injection Hh as <-.
apply Keep;left;lia.
- unfold YBC,Yj in *;rewrite !KS by(rewrite Off by lia;lia);exact(conj Plx L88).
Qed.

Lemma Ydwe {F}(x y:state 64 F)ev:
YG ev ->globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->
Yab x ev ->Y7 x ->Yab y ev /\Y7 y.
Proof.
intros Fe G KS Bf Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split;[apply(Yio x y ev);[rewrite G;reflexivity| |exact Bf]|unfold Y7,YaL in *;rewrite G;exact Ba].
intros i I;unfold Yj;apply KS;unfold Ymm in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qab4.

Module Q1w.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QsS QSr QeX Qf7 QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QQt QBl Qk5 Qt3 QMF QeJ Qbv QnQ QCq.
Import Q8s QZq QxX.
Local Opaque Yi guestAst evaluate.

Import Qab4 ProtectedGlobal.
Import QbA Qp2 Qfq.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

 
Lemma YcPP {F}(s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall i,i<=232 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) ->
(forall off,off<64 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w) ->
Yaw s ev rec ->Yaw t ev rec.
Proof.
intros(Lo & Roof & _)Gap Kg Mev Mrec((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i)by(intros i Small;unfold Yj;apply Mev;exact Small).
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Kg;cbn;tauto).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Kg;cbn;tauto).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Kg;cbn;tauto).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Kg;cbn;tauto).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Kg;cbn;tauto).
split;[|split].
- split;[unfold YD;now rewrite Gev|split;[now rewrite Gcur|split;[unfold Ybd in *;now rewrite Gemp|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gsp,Gfp;exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gsp;exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold YD in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold YD;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off)by(intros off Small;unfold Yj;apply Mrec;exact Small).
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in *.
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.

 
Definition YbTT:=map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr";"bs";"ts"].
Lemma YcHz {F}(s t:state 64 F)r key:panSem.code s=Yi ->List.In key YbTT ->
evaluate(Yh guestFn_log_append,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C In E.
assert(K:ProtectedGlobal.globals_check key(routine_keeps_global key 8)(Yh guestFn_log_append)=true)
by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(Yvk key 8)_ K s t r C E).
Qed.


Import QaiR QxN QKd QaL QBm QCq Qavb QdK QaxW Qb9E QfB Qf7 QDE QK1 QjA QnQ QL4.
Local Opaque Yi guestAst evaluate.

 
Definition Yac2 {F}(en:state 64 F)hp0 bs tx msg owns(tail:list(word 64*word 64))a:=
YaOb en hp0 bs tx msg owns a \/exists p r b len,List.In(p,r)tail /\Yef en p b len /\YA b len a.
 
Definition YcfG {F}(en s:state 64 F)ev hp0 bs tx msg owns tail:=forall l data count cap,
Yj s ev 88=panSem.Word l ->YfF s l data count cap ->w2n data+8*cap<=w2n l ->w2n data<scratchStart ->
w2n data+8*cap<=scratchStart /\forall a,Yac2 en hp0 bs tx msg owns tail a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a.

Lemma Yb0v {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail:
YZ en bs tx msg fence first owns ->Yo en hp0 ->YtC en ev rec tail ->
forall a,Yac2 en hp0 bs tx msg owns tail a ->w2n a+8<=w2n hp0.
Proof.
intros Ren H0 Pen a[A|(p & r & b & len & In & Rs & Cw)];[exact(Ybfc en hp0 bs tx msg fence first owns Ren H0 a A)|].
pose proof Pen as(_ & TlE & _).
destruct(YF1 en p r b len a(Yev en p r(TlE p r In))Rs Cw)as(h & Hh & Lo & Hi).
unfold Yo in H0;rewrite H0 in Hh;injection Hh as <-;exact Lo.
Qed.


 
Definition YeaJ {F}(en s:state 64 F)ev rec tab hp0 bs tx msg owns tail a:=
Yxm s tab ev a \/(exists off,off<64 /\a=(rec+n2w off)%w) \/Yac2 en hp0 bs tx msg owns tail a \/w2n ev<=w2n a.

Lemma Yfqr {F}(en s:state 64 F)ev rec tail hp0 bs tx msg fence first owns tab:
YG ev ->scratchStart<=w2n rec ->YZ en bs tx msg fence first owns ->Yo en hp0 ->YtC en ev rec tail ->
Ycp s ev rec ->Yj s ev 136=panSem.Word tab ->
YcfG en s ev hp0 bs tx msg owns tail ->
Yiy s ev(YeaJ en s ev rec tab hp0 bs tx msg owns tail).
Proof.
intros Fe Rlo Ren H0 Pen Pk T Apart.
pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n Yy)with scratchStart in Hi0.
pose proof(Yb0v en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
destruct Pk as(tab0 & keys & nodes & ord & cap & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
rewrite T in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yq;cbn in I;change(dimword 64)with 18446744073709551616 in *;intuition lia).
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Hd|Sd].
- destruct(Apart l data count c L88 Words Span Hd)as(DEnd & DSep).
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[D|[(off & Off & E)|[Hf|Hev]]].
+ exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+ apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+ pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+ rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+ exact(Disj a D(or_intror(conj Dlo Dhi))).
+ subst a;rewrite Ro in * by assumption;lia.
+ destruct(DSep a Hf)as[X|X];lia.
+ lia.
- assert(Small:c<dimword 64)by lia.
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1 & _).
pose proof(S1 Sd)as Td.
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[D|[(off & Off & E)|[Hf|Hev]]].
+ exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+ apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+ pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+ rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+ exact(Disj a D(or_intror(conj Dlo Dhi))).
+ subst a;rewrite Ro in * by assumption;lia.
+ pose proof(Below _ Hf);lia.
+ lia.
Qed.


Import QiZ Qet Qaw QZq.
Import QbQ QOF QeJ Qt3 QMF.
Local Opaque Yi guestAst evaluate.
 
Lemma YhCH {F}(en s t:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns entry cursor rv:
nested_frames root stack((ev,rec)::tail) ->YZ en bs tx msg fence first owns ->Yo en hp0 ->YtC en ev rec tail ->
mapped s ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yo s cursor ->w2n hp0<=w2n cursor ->w2n cursor<=w2n Yy ->aligned 3 cursor ->
xinv ev rec tail l s ->Yab s ev ->Y7 s ->Ybud en s hp0 bs tx msg owns((ev,rec)::tail) ->
YcfG en s ev hp0 bs tx msg owns tail ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
(forall a,(exists off,off<64 /\a=(rec+n2w off)%w) \/w2n ev<=w2n a ->memory t a=memory s a) /\
xinv ev rec tail l t /\Yab t ev /\Y7 t /\Ybud en t hp0 bs tx msg owns((ev,rec)::tail) /\
(forall k,List.In k YbTT ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s /\be t=be s /\
exists stop,Yo t stop /\aligned 3 stop /\w2n cursor<=w2n stop<=w2n Yy.
Proof.
intros N Ren H0 Pen M E Log Hc Hge Lim Ac(Sx & Px & Plx & L88)Bf Ba(Fz & Ff)Apart Run.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(Ycz s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act & Tl & Asep).
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n Yy)with scratchStart in Hi0,Lim.
pose proof(Yb0v en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
set(P:=YeaJ en s ev rec tab hp0 bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off & O & ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y28 s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:Yiy s ev P)by exact(Yfqr en s ev rec tail hp0 bs tx msg fence first owns tab Fe Rlo Ren H0 Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yy)in Lim.
destruct(YaMg s t ev entry cursor rv P M Fe Hc Lim Band P88 Hbig E Log Run)as(_ & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall k,List.In k YbTT ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YcHz s t _ k(proj1 M)I Run)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
 
assert(Al0:YaG(w2n cursor)(globals s))by(exists cursor;split;[exact Hc|lia]).
destruct(YdES(w2n cursor)s t _ M Al0 Run Logic.I)as(stop & Hst & Lo1 & Hi1).
destruct Own as(l0 & data & count & c & L0 & Words & Sl & Lp & Pos & Fit & Span & _).
assert(Fls:YFi s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[change scratchStart with(w2n Yy);exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YcHy s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop' & Fl' & _ & _ & Alg & _).
pose proof Fl' as(d' & n' & c' & Hst' & _).
unfold Yo in Hst';rewrite Hst in Hst';injection Hst' as <-.
pose proof(Alg Ac)as Ast.
assert(Grow:forall low,YaG low(globals s) ->YaG low(globals t)).
{ intros low(h & Hh & L1 & U1);exists stop;split;[exact Hst|unfold Yo in Hc;rewrite Hc in Hh;injection Hh as <-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,Yj s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as <-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(Yev s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _ & Oq & _ & Rq & _).
rewrite T in Q136;injection Q136 as <-.
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roofq & _);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[intros a[A|A];[apply Keep;right;left;exact A|exact(Kev a A)]|].
split;[split;[|split;[split;[|split]|split]]|].
- apply(YcPP s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact(Ydxa s t ev rec entry cursor rv Act M Fe Hc Lim E Log Run).
- intros pp q I;apply(YmX s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
destruct(YPz s ev rec tail Px)as(hps & Hps).
pose proof(Yev s pp q(Tl pp q I))as(tq0 & ok0 & on0 & oo0 & oc0 & sz0 & st0 & Q0 & _ & Oq0 & _ & Rq0 & _).
pose proof Oq0 as(Q01 & Q02 & Q03 & Q04 & Q05).
pose proof Hps as Hq;unfold Yo in Hq,Hc;rewrite Hc in Hq;injection Hq as <-.
destruct(YxU s pp q cursor a(Yev s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+ destruct(YIC s pp q cursor a(Yev s pp q(Tl pp q I))Frq Hps A X)as(b & len & Rs & Cw).
pose proof(Tl pp q I)as(tq & ok & on & oo & oc & sz & st & Q136 & _).
pose proof Pen as(_ & TlE & _).
pose proof(TlE pp q I)as(te & ke & ne & oe & ce & se & ste & QE & _).
destruct(Ff pp q(or_intror I)te QE)as(K136 & Kh).
apply Keep;right;right;left;right;exists pp,q,b,len;split;[exact I|split;[|exact Cw]].
apply(YAS en s pp te b len QE K136 Kh Rs).
+ apply Kev;lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:Yj s ev 136=panSem.Word tb)by(unfold Yj in *;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as <-.
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I0;unfold Yj;apply Keep;left;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YaTZ s t tab sd a Hdr).
assert(T8:Yj s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(Yev s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136 & Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(YAS s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold Yj in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold Yj in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(Yio s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yj;apply Kev;unfold Ymm in I;rewrite Off by lia;lia|exact Bf]|].
split.
+ destruct Ba as(hb & fb & sb & (Hb & Fb & Sb) & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8)).
rewrite Hc in Hb;injection Hb as <-.
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
change(w2n Yy)with scratchStart in Hi1;repeat split;try lia;assumption.
+ split;[split;[intros a A;rewrite Keep by(right;right;left;left;exact A);exact(Fz a A)|]|].
* intros pp q I tp T;destruct(Ff pp q I tp T)as(K136 & Kh).
assert(Ts:Yj s pp 136=panSem.Word tp)by(unfold Yj in *;rewrite K136;exact T).
destruct(Kfive pp q I tp Ts)as(J136 & Jh).
split;[rewrite J136;exact K136|intros i Ii;rewrite Jh by exact Ii;exact(Kh i Ii)].
* split;[exact Kg|split;[exact Dom|split;[exact Be|exists stop;split;[exact Hst|split;[exact Ast|lia]]]]].
Qed.
End Q1w.

Module Qaje.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QvL Qxk QT Qcw Qaz2 Qaf QJ QaS QaIk Qaa QN Qa3.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import finite_map.
Import Q95 QasH QRT Qoe Qax Qjb QbV QU.
Definition Yjx1:=Eval vm_compute in grow_preparation 16(source_callees log_body).
Definition YcWY:=Ydv Yjx1.
Definition YgkY:YbtS:=FEMPTY |+ (strlit "ntopics",One).
Lemma YjxC:
forallb(YaE Yadx YcWY)(functions guestAst)=true /\
scalar_store_scope Yadx YcWY YgkY log_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YjxT {F}(en st:state 64 F)nt addr rhs:
code en=Yi ->Ya en(strlit "ntopics")nt ->
reached log_body en(Store addr rhs)st ->Yadx(Store addr rhs)=true ->
forall v,eval st rhs=Some v ->exists w,v=ValWord w.
Proof.
intros C Nt R Mark;destruct YjxC as(Closed & Scopes).
apply(YKT _ _ Closed _ _ Scopes en st addr rhs C);[|exact R|exact Mark].
intros k sh Look;unfold YgkY in Look;rewrite FLOOKUP_UPDATE in Look.
destruct(decide _)as[E|N];[subst k;injection Look as <-;unfold YH3,Ya in *;rewrite Nt;reflexivity|discriminate Look].
Qed.



Import QdS.
Import Parameters.
Theorem Ygli {F}(en st z:state 64 F)nt floor off rhs r:
code en=Yi ->YaG floor(globals en) ->Ya en(strlit "ntopics")nt ->
lreach log_body en(Store(increment(strlit "log")off)rhs)st ->w2n off<=32 ->
evaluate(Store(increment(strlit "log")off)rhs,st)=(r,z) ->
globals z=globals st /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory st a.
Proof.
intros C A Nt At Off Run.
assert(Test:Yadx(Store(increment(strlit "log")off)rhs)=true).
{ change((true && (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Off. }
destruct(YeGZ en st floor _ C A At Test)as(base & Ptr & _).
pose proof(Ybc st _ base off Ptr)as Read.
destruct(YjxS en st floor off rhs _ C A At Off Read)as(Low & High).
destruct(YKr _ _ st z r _ 8 Read
ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Val;destruct(YjxT en st nt _ _ C Nt(Yac _ _ _ _ At)Test v Val)as(w & ->);cbn;lia)Run)as(G & W).
split;[exact G|intros a Side;apply W;unfold Ylg;lia].
Qed.
End Qaje.

Module Qahi.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QvL Qxk QT Qcw Qaz2 Qaf QJ QaS QaIk Qaa QN Qa3.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import Qaje Q95 Qxl Qax QbV.
Definition YaPf(p:prog 64):bool:=Yadx p ||match p with
|panLang.Call(Some(None,None))f[Var Local k;_;_]=>bool_decide(f=strlit "memcpy") && (bool_decide(k=strlit "log_address") ||bool_decide(k=strlit "data"))
|panLang.Call(Some(None,None))f[Var Local k;_]=>bool_decide(f=strlit "u256_to_be32") &&bool_decide(k=strlit "t")
|panLang.Call(Some(None,None))f[Var Global k;Var Local l]=>bool_decide(f=strlit "log_append") &&bool_decide(k=strlit "ev") &&bool_decide(l=strlit "log")
|_=>false end.
Definition YawE:=Ydv(List.map strlit["stack_pop";"extend_memory_cost1";"charge_gas";"alloc";"extend_memory";"require_not_static";"pc_add"]).
Example log_effects_checked:
Yj7 YaPf YawE log_body=true.
Proof. vm_compute;reflexivity. Qed.
Example log_evidence_lexical:
forallb(YaE YaPf YcWY)(functions guestAst)=true /\
forallb(YaE(fun _=>false)YcWY)(functions guestAst)=true /\excludes_site(fun _=>false)YcWY log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import QPx Qbv QQ QhG QU Qag Qbr Qao.
Import panProps.
Import Parameters.
Theorem Yjxf {F}(en:state 64 F)nt floor(P:state 64 F->Prop):
mapped en ->Ya en(strlit "ntopics")nt ->YaG floor(globals en) ->
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args,YawE f=true ->YJ site f args ->YcC log_body en P site f args) ->
(forall target f args x r y,YaPf(panLang.Call target f args)=true ->lreach log_body en(panLang.Call target f args)x ->
P x ->evaluate(panLang.Call target f args,x)=(r,y) ->YaU r ->P y) ->
YdX log_body en P log_body.
Proof.
intros M Nt A Same Frame Calls Special.
apply(Yzp log_body en P Same YawE Calls M YaPf);[|exact log_effects_checked].
intros p Hit x r y At Px Run Flow.
destruct log_evidence_lexical as(Closed & Helpers & Root).
pose proof(YOv _ _ _ _ _ _ Closed Helpers Root(proj1 M)At Hit)as Lex.
destruct p;try discriminate Hit;try solve[eapply Special;eassumption].
change(Yadx(Store e e0) || false=true)%bool in Hit;rewrite Bool.orb_false_r in Hit.
unfold Yadx in Hit;solve_mark_match Hit;apply andb_true_iff in Hit as(Key & Small).
apply bool_decide_spec in Key;subst;apply N.leb_le in Small.
destruct(Ygli en x y nt floor _ _ r(proj1 M)A Nt Lex Small Run)as(G & W).
apply(Frame x y G);[exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact W|exact Px].
Qed.
End Qahi.

Module Qdqv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QdP QT QU Qrr QaU QZ Qd9 Qaf Qao QJ QN Qa3.

Open Scope N_scope.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Local Opaque evaluate Yi.

Local Definition YbB8(p:prog 64):bool:=
match p with DecCall key One f _ _=>bool_decide(key=strlit "data") &&bool_decide(f=strlit "alloc")|_=>false end.

Definition YaIf:prog 64:=Eval vm_compute in
hd panLang.Skip(collect_sites YbB8 log_body).

Definition Ydoi(p:prog 64):bool:=
match p with
| panLang.Call _ f[Var Local key;_;Var Local bytes] =>
bool_decide(f=strlit "memcpy") &&bool_decide(key=strlit "data") &&bool_decide(bytes=strlit "n")
| _=>false end.

Local Definition YgkQ: list(exp 64):=
[Var Local(strlit "data");
Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 24)]);Var Local(strlit "s")];
Var Local(strlit "n")].

Local Example log_data_binding_shape:
exists tail,
YaIf =
DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]
(DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]
(Seq(panLang.Call(Some(None,None))(strlit "memcpy")YgkQ)tail)) /\
allcalls(strlit "memcpy")tail=[].
Proof. unfold YaIf;eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.

Corollary YgkP:
exists tail,YaIf =
DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]tail.
Proof.
destruct log_data_binding_shape as(tail & Binding & _).
eexists;exact Binding.
Qed.

Local Fixpoint log_data_phase(known:bool)(p:prog 64):bool:=
(negb(Ydoi p) ||known) &&
match p with
| Seq a b|If _ a b=>log_data_phase known a &&log_data_phase known b
| While _ b|Dec _ _ _ b=>log_data_phase known b
| DecCall _ _ _ _ b=>log_data_phase(known ||YbB8 p)b
| panLang.Call(Some(_,Some(_,(_,handler))))_ _=>log_data_phase known handler
| _=>true
end.

Local Example log_data_phase_checked:
log_data_phase false log_body=true /\
collect_sites YbB8 log_body=[YaIf].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Yjsv {F}(en site:state 64 F)p:
lreach log_body en p site ->YbB8 p=true ->p=YaIf.
Proof.
intros At Mark.
assert(Found:forall q,List.In q(collect_sites YbB8 p) ->
List.In q(collect_sites YbB8 log_body)).
{ clear Mark;induction At as[|a s b t Prefix IH Edge];[auto|].
intros q InSite;apply IH;destruct Edge;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
assert(I:List.In p(collect_sites YbB8 p)).
{ destruct p;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity. }
specialize(Found p I);rewrite(proj2 log_data_phase_checked)in Found;destruct Found as[<-|[]];reflexivity.
Qed.

Theorem Yjw3 {F}(en caller:state 64 F)q:
lreach log_body en q caller ->Ydoi q=true ->
exists before,lreach log_body en YaIf before /\lreach YaIf before q caller.
Proof.
intros At Copy.
assert(Track:exists known,log_data_phase known q=true /\
(known=true ->exists before,lreach log_body en YaIf before /\
lreach YaIf before q caller)).
{ clear Copy;induction At as[|p s q t Prefix(known & Check & Prior)Edge].
- exists false;split;[exact(proj1 log_data_phase_checked)|discriminate].
- pose proof Edge as Forward.
assert(Advance:known=true ->exists before,lreach log_body en YaIf before /\
lreach YaIf before q t).
{ intro On;destruct(Prior On)as(before & Bind & Path).
exists before;split;[exact Bind|exact(lrs _ _ _ _ _ _ Path Forward)]. }
destruct Edge;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Watch LocalCheck].
+ exists known;exact(conj LocalCheck Advance).
+ exists known;exact(conj(proj1(proj1(andb_true_iff _ _)LocalCheck))Advance).
+ exists known;exact(conj(proj2(proj1(andb_true_iff _ _)LocalCheck))Advance).
+ exists known;apply andb_true_iff in LocalCheck as(L & R).
destruct(negb(bool_decide(w=n2w 0)))in *;[exact(conj L Advance)|exact(conj R Advance)].
+ exists known;exact(conj LocalCheck Advance).
+ exists known;split;[cbn[log_data_phase];now rewrite Watch,LocalCheck|exact Advance].
+ exists known;exact(conj LocalCheck Advance).
+ exists(known ||YbB8(DecCall key sh f args q));split;[exact LocalCheck|].
intro Which;apply orb_true_iff in Which as[On|Binding].
* exact(Advance On).
* pose proof(Yjsv en s _ Prefix Binding)as Exact.
rewrite Exact in Prefix,Forward.
exists s;split;[exact Prefix|exact(lrs _ _ _ _ _ _(lr0 _ _)Forward)]. }
destruct Track as(known & Check & Origin).
destruct q;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Need _];
rewrite Copy in Need;exact(Origin Need).
Qed.

Import Qcq1.
Theorem Yjw7 {F}(en caller:state 64 F)q args(lower:N):
code en=Yi ->
(forall before,lreach log_body en YaIf before ->
exists n,Ya before(strlit "n")n /\w2n n<=25000000) ->
(forall before,lreach log_body en YaIf before ->
exists hp,FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord hp) /\lower<=w2n hp<=scratchStart) ->
lreach log_body en q caller ->Ydoi q=true ->YJ q(strlit "memcpy")args ->
forall dst src size,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord size] ->lower<=w2n dst /\w2n dst+w2n size<=scratchStart.
Proof.
intros Code Paid Heap At Copy Here.
destruct(Yjw3 en caller q At Copy)as(before & Bind & Path).
destruct(Paid before Bind)as(n & Bytes & Limit).
pose proof(Heap before Bind)as Ceiling.
pose proof(YcV _ _ _ _ Code Bind)as CodeBefore.
destruct log_data_binding_shape as(tail & Clause & Last).
rewrite Clause in Path.
destruct(Ynb _ _ _ _ _ _ _ _ Path)
as[(-> & _)|(body & ls & rt & value & last & Enter & Run & _ & Route)];[notsite Here|].
pose proof(Ybc before _ _(n2w 8)Bytes)as Read.
pose proof(Yq n 8 ltac:(change(dimword 64)with 18446744073709551616;lia))as Add.
assert(Operands:extra.OPT_MMAP(eval before)[increment(strlit "n")(n2w 8)]=Some[ValWord(n+n2w 8)%w])
by(cbn[extra.OPT_MMAP];now rewrite Read).
destruct(YdhE before last _ body ls rt(n+n2w 8)%w value lower CodeBefore Enter Operands Ceiling Run)
as(dst & -> & Lower & Room).
set(one:=set_var _ _ _)in Route.
assert(KeepN:Ya one(strlit "n")n)by(unfold one,Ya;rewrite Ylx by discriminate;exact Bytes).
assert(Own:Ya one(strlit "data")dst)by(unfold one;exact(Yr9 _ _ _ _)).
destruct(Ynb _ _ _ _ _ _ _ _ Route)
as[(-> & _)|(b & loc & sh & v & z & _ & _ & _ & R)];[notsite Here|].
set(ready:=set_var _ _ _)in R.
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Left|(mid & _ & Right)]];[notsite Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Right Here)as Impossible;now rewrite Last in Impossible. }
apply YGB in Left;destruct Left as(-> & ->).
cbn[YJ]in Here;destruct Here as[_ P];subst args.
assert(N:Ya ready(strlit "n")n)by(unfold ready,Ya;rewrite Ylx by discriminate;exact KeepN).
assert(Destination:Ya ready(strlit "data")dst)by(unfold ready,Ya;rewrite Ylx by discriminate;exact Own).
intros out src size EvalArgs;cbn[YgkQ extra.OPT_MMAP]in EvalArgs.
change(eval ready(Var Local(strlit "data")))with(FLOOKUP(locals ready)(strlit "data"))in EvalArgs.
change(eval ready(Var Local(strlit "n")))with(FLOOKUP(locals ready)(strlit "n"))in EvalArgs.
rewrite N,Destination in EvalArgs.
lazymatch type of EvalArgs with context[eval ready ?e]=>destruct(eval ready e)in EvalArgs end;
try discriminate EvalArgs.
injection EvalArgs as <- _ <-;rewrite Add in Room;lia.
Qed.
End Qdqv.

Module Qb9K.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdQ QaX QaF0 Q0v.

Open Scope N_scope.
Local Opaque evaluate.

Definition YZ6(a b:word 64):word 64*word 64:=
let alo:=(a && n2w 4294967295)%w in let ahi:=word_lsr a 32 in
let blo:=(b && n2w 4294967295)%w in let bhi:=word_lsr b 32 in
let middle:=word_add_carry(alo*bhi)%w(ahi*blo)%w(n2w 0)in
let low:=word_add_carry(alo*blo)%w(word_lsl(fst middle)32)(n2w 0)in
(fst low,(ahi*bhi+(word_lsr(fst middle)32+(word_lsl(snd middle)32+(snd low+n2w 0))))%w).

Theorem YfUV {F}(s t:state 64 F)a b value:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return value),t) ->
value=panSem.RStruct[ValWord(fst(YZ6 a b));ValWord(snd(YZ6 a b))].
Proof.
intros A B Run;unfold Yh in Run;cbn[guestFn_mul64x64 body]in Run;unfold Ya in A,B.
repeat lazymatch type of Run with
| evaluate(Dec _ _ _ _,_)=_ =>
let Read:=fresh "Read" in let v:=fresh "v" in let u:=fresh "u" in
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Rest & _);
clear Run;rename Rest into Run;Ya6u Read A B;injection Read as <-
| evaluate(Seq(Primitive _ _ _)_,_)=_ =>
let Args:=fresh "Args" in let vs:=fresh "vs" in let v:=fresh "v" in
destruct(Yc6i _ _ _ _ _ _ _ Run)as(vs & v & Args & Op & Rest);
clear Run;rename Rest into Run;Ya6u Args A B;injection Args as <-;injection Op as <-
end.
apply YbOt in Run;Ya6u Run A B;injection Run as <-;reflexivity.
Qed.

Local Lemma Yhw8(a b:word 64):
w2n(fst(word_add_carry a b(n2w 0)))+dimword 64*w2n(snd(word_add_carry a b(n2w 0)))=w2n a+w2n b.
Proof.
pose proof(w2n_lt a)as A;pose proof(w2n_lt b)as B.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
rewrite N.add_0_r;destruct(N.leb_spec(dimword 64)(w2n a+w2n b));cbn[fst snd].
- rewrite w2n_n2w,mod_range by lia.
change(w2n(n2w 1:word 64))with 1;lia.
- rewrite w2n_n2w,N.mod_small by lia.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.

Local Lemma YhVR(a:word 64):word_add_carry a(n2w 0)(n2w 0)=(a,n2w 0).
Proof.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r,n2w_w2n.
destruct(N.leb_spec(dimword 64)(w2n a));[pose proof(w2n_lt a);lia|reflexivity].
Qed.

Local Lemma Ylbg(x:word 64):
w2n(word_lsl x 32)=4294967296*(w2n x mod 4294967296).
Proof.
change(w2n(n2w(w2n x*4294967296):word 64)=4294967296*(w2n x mod 4294967296)).
rewrite w2n_n2w;change(dimword 64)with(4294967296*4294967296).
pose proof(N.div_mod(w2n x)4294967296 ltac:(discriminate))as Split.
pose proof(N.mod_lt(w2n x)4294967296 ltac:(discriminate))as Bound.
replace(w2n x*4294967296)with
(4294967296*(w2n x mod 4294967296)+(w2n x/4294967296)*(4294967296*4294967296))by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.

Theorem YkhX(w:word 64):
w2n(fst(YZ6(n2w 8)w))+dimword 64*w2n(snd(YZ6(n2w 8)w))=8*w2n w.
Proof.
set(upper:=word_lsr w 32);set(lower:=(w && n2w 4294967295)%w).
set(high:=(n2w 8*upper)%w);set(low:=(n2w 8*lower)%w).
assert(U:w2n upper=w2n w/4294967296)by(unfold upper;rewrite w2n_lsr;reflexivity).
assert(L:w2n lower=w2n w mod 4294967296).
{ unfold lower,word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);
rewrite N.land_ones,w2n_n2w;change(2^32)with 4294967296.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));change(dimword 64)with 18446744073709551616;
apply N.mod_small;lia. }
assert(W:w2n w=4294967296*w2n upper+w2n lower)by(rewrite U,L;apply N.div_mod;discriminate).
pose proof(w2n_lt w)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate))as Residue.
assert(H:w2n high=8*w2n upper).
{ unfold high,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
assert(P:w2n low=8*w2n lower).
{ unfold low,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
unfold YZ6.
change((n2w 8 && n2w 4294967295)%w:word 64)with(n2w 8:word 64).
change(word_lsr(n2w 8:word 64)32)with(n2w 0:word 64).
fold lower upper low high;rewrite !YcYt,YhVR.
cbn[fst snd].
set(last:=word_add_carry low(word_lsl high 32)(n2w 0)).
change(word_lsl(n2w 0:word 64)32)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0),(proj2 WORD_ADD_0),(proj2 WORD_ADD_0).
pose proof(Yhw8 low(word_lsl high 32))as Carry;fold last in Carry.
rewrite Ylbg,P in Carry.
assert(Shift:w2n(word_lsr high 32)=w2n high/4294967296)by(rewrite w2n_lsr;reflexivity).
pose proof(N.div_mod(w2n high)4294967296 ltac:(discriminate))as Parts.
assert(Bit:w2n(snd last)<=1).
{ unfold last,word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
cbn[snd];destruct(_ <=? _);[change(1<=1)|change(0<=1)];lia. }
unfold word_add;rewrite w2n_n2w,Shift;change(dimword 64)with 18446744073709551616 in *.
rewrite N.mod_small by lia;lia.
Qed.

Corollary Yjw8(w:word 64):
snd(YZ6(n2w 8)w)=n2w 0 ->w2n(fst(YZ6(n2w 8)w))=8*w2n w.
Proof.
intro Zero;pose proof(YkhX w)as Product;rewrite Zero in Product.
change(w2n(n2w 0:word 64))with 0 in Product;now rewrite N.mul_0_r,N.add_0_r in Product.
Qed.
End Qb9K.

Module Qdqw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QhI QU Qak Qrm Qb9K QqL Qql QN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Example add_sat_decl:
FLOOKUP Yi(strlit "add_sat")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YlqC {F}(s t:state 64 F)bytes initial fee:
code s=Yi ->Ya s(strlit "cost")initial ->
FLOOKUP(locals s)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(YZ6(n2w 8)bytes));ValWord(snd(YZ6(n2w 8)bytes))]) ->
evaluate(YbYb,s)=(None,t) ->Ya t(strlit "cost")fee ->
w2n fee<=200000000 ->
w2n fee=w2n initial+8*w2n bytes /\w2n bytes<=25000000.
Proof.
intros Code Initial Dc Run Final Limit.
set(low:=fst(YZ6(n2w 8)bytes))in *;set(high:=snd(YZ6(n2w 8)bytes))in *.
rewrite evaluate_eqn in Run;cbn[YbYb evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g] =>
assert(Test:eval s g=Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1)))
end.
{ cbn[eval];rewrite Dc.
change(Some(ValWord(if negb(bool_decide(high=n2w 0))then n2w 1 else n2w 0):panSem.v 64)=
Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1):panSem.v 64));
destruct(bool_decide(high=n2w 0));reflexivity. }
rewrite Test in Run;destruct(bool_decide(high=n2w 0))eqn:High.
2:{ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
unfold Ya in Final;cbn[set_kvar set_var set_locals locals]in Final.
rewrite FLOOKUP_UPDATE in Final;destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as <-;change(18446744073709551615<=200000000)in Limit;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run.
cbn iota in Run.
destruct(Yauf _ _ _ _ _ Run)as(vs & body & ls & sh & value & mid & Args & Lookup & Add & Loc).
cbn[extra.OPT_MMAP]in Args.
assert(Arg:eval s(RField 0(Var Local(strlit "dc")))=Some(ValWord low))by(cbn[eval];rewrite Dc;reflexivity).
change(eval s(Var Local(strlit "cost")))with(FLOOKUP(locals s)(strlit "cost"))in Args.
rewrite Initial,Arg in Args;injection Args as <-.
unfold Ya in Final;rewrite Loc,FLOOKUP_UPDATE in Final.
destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as ->.
unfold lookup_code in Lookup;rewrite Code,add_sat_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
assert(Start:Ya(set_locals(FEMPTY |+ (strlit "a",ValWord initial) |+ (strlit "b",ValWord low))
(dec_clock s))(strlit "a")initial).
{ unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Finite:ValWord fee<>ValWord Yjz).
{ intros Eq;injection Eq as ->;change(18446744073709551615<=200000000)in Limit;lia. }
destruct(Y8g _ mid initial low(ValWord fee)Start eq_refl Add Finite)
as(sum & Same & Exact).
injection Same as <-.
apply bool_decide_spec in High.
pose proof(Yjw8 bytes High)as Data.
unfold low in Exact;rewrite Data in Exact;lia.
Qed.
End Qdqw.

Module Qdqx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8c Qbe QdP QlG QY QT QU QgM Qap Qak Qcw Qrm Qdqw Qb9K QQ Qbq Qd9 QbD Qag Qaf Qao QJ Qbs QN Qa3 QcZ.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YgkL:prog 64:=
panLang.Call(Some(None,None))(strlit "charge_gas")[Var Local(strlit "cost")].

Local Example log_charging_decl:
FLOOKUP Yi(strlit "charge_gas")=
Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YgrB {F}(s t:state 64 F)root q args:
allcalls(strlit "alloc")root=[] ->lreach root s q t ->YJ q(strlit "alloc")args ->False.
Proof.
intros Absent At Here;pose proof(Yfo _ _ _ _ _ _ At Here)as Present;now rewrite Absent in Present.
Qed.

Local Lemma YiyQ {F}(s t:state 64 F):
code s=Yi ->evaluate(YbYb,s)=(None,t) ->
Yx t=Yx s.
Proof.
intros Code Run;rewrite evaluate_eqn in Run;cbn[YbYb evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;reflexivity|discriminate Run].
- destruct(YcW s t(Some(strlit "cost"))(strlit "add_sat")_ Run)
as(body & ls & rt & value & last & Enter & Add & Frame & _).
destruct(YAp s last(strlit "add_sat")_ body ls rt _ ltac:(vm_compute;reflexivity)Code Enter Add)
as(Memory & Globals).
pose proof(f_equal(@Yx F)Frame)as Same.
change(Yx t=Yx last)in Same.
unfold Yx in *;now rewrite Same,Memory,Globals.
Qed.

Theorem Yjw1 {F}(en caller:state 64 F)q args ev gas n:
mapped en ->YG ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
Yj en ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Ya en(strlit "n")n ->
FLOOKUP(locals en)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(YZ6(n2w 8)n));ValWord(snd(YZ6(n2w 8)n))]) ->
lreach(YgkT YeGW)en q caller ->YJ q(strlit "alloc")args ->
Ya caller(strlit "n")n /\w2n n<=25000000.
Proof.
intros Map Record Ev Gas Bound NBytes Dc At Here.
unfold YgkT in At.
destruct(Ynb _ _ _ _ _ _ _ _ At)
as[(-> & _)|(b1 & ls1 & rt1 & val & z1 & Enter1 & Add & Shape & Tail)];[notsite Here|].
destruct(Ye4 val Shape)as(initial & ->).
pose proof(YAp en z1(strlit "add_sat")_ b1 ls1 rt1 _ ltac:(vm_compute;reflexivity)
(proj1 Map)Enter1 Add)as(Mem1 & Globals1).
set(beg:=set_var(strlit "cost")(ValWord initial)(set_locals(locals en)z1))in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[During|(priced & Dynamic & AfterFee)]].
{ contradiction. }
{ exact(False_rect _(YgrB _ _ YbYb q args eq_refl During Here)). }
assert(CodeBeg:code beg=Yi).
{ unfold beg;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Add);exact(proj1 Map). }
pose proof(YiyQ beg priced CodeBeg Dynamic)as Keep.
assert(PriceCode:code priced=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Dynamic);exact CodeBeg).
assert(PriceMap:mapped priced).
{ assert(MapBeg:mapped beg)by exact(YP _ _ _ _ Add Map).
exact(YP _ _ _ _ Dynamic MapBeg). }
change(lreach(Seq YgkL YeGW)priced q caller)in AfterFee.
destruct(lreach_seq _ _ _ _ _ AfterFee)as[(-> & _)|[During|(paid & Pay & AfterPay)]].
{ contradiction. }
{ exact(False_rect _(YgrB _ _ YgkL q args eq_refl During Here)). }
destruct(call_none _ _ _ _ Pay)as(body & ls & rt & value & last & Enter & Charge & ->).
destruct(Ydi priced(strlit "charge_gas")[Var Local(strlit "cost")]
body ls rt _ _ _ 0%nat(strlit "amount")(Var Local(strlit "cost"))PriceCode Enter
log_charging_decl eq_refl eq_refl)as(fee & -> & LocalCost & Amount).
set(ready:=set_locals ls(dec_clock priced))in *.
assert(Active:FLOOKUP(globals ready)(strlit "ev")=Some(ValWord ev)).
{ change(FLOOKUP(globals priced)(strlit "ev")=Some(ValWord ev)).
rewrite(f_equal snd Keep:globals priced=globals beg);unfold beg;cbn[globals set_var set_locals];now rewrite Globals1. }
assert(Reading:eval ready(Ya7(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeC ready ev 64 gas Active).
- exact(Yca ready ev 64 PriceMap Record ltac:(lia)eq_refl).
- unfold Yj,ready;cbn[memory set_locals dec_clock set_clock].
rewrite(f_equal fst Keep:memory priced=memory beg);unfold beg;cbn[memory set_var set_locals];now rewrite Mem1. }
destruct(Y45 ready last ev gas fee value Active Amount Reading Charge)as(gas_after & _ & Debit).
assert(BegCost:Ya beg(strlit "cost")initial)by(unfold beg;exact(Yr9 _ _ _ _)).
assert(BegProduct:FLOOKUP(locals beg)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(YZ6(n2w 8)n));ValWord(snd(YZ6(n2w 8)n))])).
{ unfold beg;rewrite Ylx by discriminate;exact Dc. }
split.
- unfold Ya in *.
rewrite(YiQ(strlit "n")YeGW _ q caller ltac:(vm_compute;reflexivity)AfterPay).
change(FLOOKUP(locals priced)(strlit "n")=Some(ValWord n)).
pose proof(YeV(strlit "n")(YbYb,beg)ltac:(vm_compute;reflexivity)None priced Dynamic
(or_introl eq_refl))as Preserved.
cbn[snd]in Preserved;rewrite Preserved;unfold beg;rewrite Ylx by discriminate;exact NBytes.
- exact(proj2(YlqC beg priced n initial fee CodeBeg BegCost BegProduct Dynamic LocalCost ltac:(lia))).
Qed.
End Qdqx.

Module Qa6S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QdP QY QT QU Qap Qak Qdqx Qrm Qb9K QQ Qd9 QbD Qaf Qao QJ QN Qa3 QaF0.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Local Definition YcWS {F}(s:state 64 F)ev gas:Prop:=
mapped s /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 64=panSem.Word gas.

Local Lemma YgGy {F}(s z:state 64 F)ev gas sp k value body ls rt:
YcWS s ev gas ->YG ev ->Yj s ev 16=panSem.Word sp ->
QJ.entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
let next:=set_var k value(set_locals(locals s)z)in
YcWS next ev gas /\Yj next ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros(Map & Ev & Gas)Record Stack Enter Run next.
destruct(YgD6 s z ev sp body ls rt value Map Record Ev Stack Enter Run)as(Globals & Cells & SP).
split;[|exact SP].
split;[exact(YP _ _ _ _ Run Map)|split;[cbn[next set_var set_locals globals];now rewrite Globals|]].
unfold Yj,next;cbn[memory set_var set_locals];rewrite Cells.
- exact Gas.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.

Local Lemma YeS6 {F}(s z:state 64 F)ev gas k value f args body ls rt:
YcWS s ev gas ->arithmetic_reader 5 f=true ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
YcWS(set_var k value(set_locals(locals s)z))ev gas.
Proof.
intros(Map & Ev & Gas)Check Enter Run.
destruct(YAp s z f args body ls rt _ Check(proj1 Map)Enter Run)as(Mem & Globals).
split;[exact(YP _ _ _ _ Run Map)|split].
- cbn[globals set_var set_locals];now rewrite Globals.
- unfold Yj;cbn[memory set_var set_locals];now rewrite Mem.
Qed.

Theorem YgkV {F}(en caller:state 64 F)q args ev gas sp:
mapped en ->YG ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
Yj en ev 16=panSem.Word sp ->Yj en ev 64=panSem.Word gas ->w2n gas<=200000000 ->
lreach log_body en q caller ->YJ q(strlit "alloc")args ->
exists n,Ya caller(strlit "n")n /\w2n n<=25000000.
Proof.
intros Map Record Ev SP Gas Bound At Here.
pose proof(conj Map(conj Ev Gas):YcWS en ev gas)as Frame.
cbn[Yh guestFn_op_log body]in At.
destruct(Ynb _ _ _ _ _ _ _ _ At)
as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & Enter1 & Run1 & _ & Route1)];[notsite Here|].
destruct(YgGy en z1 ev gas sp(strlit "start")v1 b1 ls1 rt1
Frame Record SP Enter1 Run1)as(F1 & SP1).
set(s1:=set_var _ _ _)in Route1,F1,SP1.
destruct(Ynb _ _ _ _ _ _ _ _ Route1)
as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & Enter2 & Run2 & _ & Route2)];[notsite Here|].
destruct(YgGy s1 z2 ev gas _(strlit "size")v2 b2 ls2 rt2
F1 Record SP1 Enter2 Run2)as(F2 & _).
set(s2:=set_var _ _ _)in Route2,F2.
destruct(lreach_seq _ _ _ _ _ Route2)as[(-> & _)|[Guard|(s3 & Guard & Route3)]];[notsite Here| |].
{ pose proof(Yfo _ _ _ _ _ _ Guard Here)as Impossible;vm_compute in Impossible;contradiction. }
pose proof(YcTK _ _ _ s2 s3 Guard)as ->.
destruct(Ynb _ _ _ _ _ _ _ _ Route3)
as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & Enter3 & Run3 & Sh3 & Route4)];[notsite Here|].
destruct(Ye4 v3 Sh3)as(n & ->).
pose proof(YeS6 s2 z3 ev gas(strlit "n")(ValWord n)(strlit "sat_word")_ b3 ls3 rt3
F2 ltac:(vm_compute;reflexivity)Enter3 Run3)as F3.
set(s4:=set_var _ _ _)in Route4,F3.
destruct(Ynb _ _ _ _ _ _ _ _ Route4)
as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & Enter4 & Run4 & _ & Route5)];[notsite Here|].
pose proof(YeS6 s4 z4 ev gas(strlit "x")v4(strlit "extend_memory_cost1")_ b4 ls4 rt4
F3 ltac:(vm_compute;reflexivity)Enter4 Run4)as F4.
set(s5:=set_var _ _ _)in Route5,F4.
assert(N5:Ya s5(strlit "n")n).
{ unfold s5,Ya;rewrite Ylx by discriminate;unfold s4;exact(Yr9 _ _ _ _). }
destruct(Ynb _ _ _ _ _ _ _ _ Route5)
as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & Enter5 & Run5 & Shape5 & FeeRoute)];[notsite Here|].
pose proof(YeS6 s5 z5 ev gas(strlit "dc")v5(strlit "mul64x64")_ b5 ls5 rt5
F4 ltac:(vm_compute;reflexivity)Enter5 Run5)as F5.
destruct(YpR s5 _ _ b5 ls5 rt5 _ _ _[ValWord(n2w 8:word 64);ValWord n]
(proj1(proj1 F4))YcYr Enter5 ltac:(cbn[extra.OPT_MMAP eval];rewrite N5;reflexivity))
as(-> & ->).
lazymatch type of Run5 with evaluate(_,?state)=_=>set(entry:=state)in Run5 end.
assert(Eight:Ya entry(strlit "a")(n2w 8)).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Bytes:Ya entry(strlit "b")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
pose proof(YfUV entry z5(n2w 8)n v5 Eight Bytes Run5)as ->.
set(s6:=set_var _ _ _)in FeeRoute,F5.
assert(N6:Ya s6(strlit "n")n)by(unfold s6,Ya;rewrite Ylx by discriminate;exact N5).
destruct F5 as(Map6 & Ev6 & Gas6).
exists n.
refine(Yjw1 s6 caller q args ev gas n Map6 Record Ev6 Gas6 Bound N6
_ FeeRoute Here).
unfold s6;exact(Yr9 _ _ _ _).
Qed.
End Qa6S.

Module QcX0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QvL Qxk QT Qcw Qaz2 Qaf QJ QaS QaIk Qaa QN Qa3.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao Qdy.
Import Q95 Qdqv QQ Qa6S Qr8 Qap QaE QY Qae QU QaIk QpD.
Import Parameters.
Theorem Yjxy {F}(en caller:state 64 F)q args ev gas height floor:
mapped en ->YG ev ->YD en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->
w2n gas<=200000000 ->YaG floor(globals en) ->
lreach log_body en q caller ->Ydoi q=true ->YJ q(strlit "memcpy")args ->
forall dst src n,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord n] ->
floor<=w2n dst /\w2n dst+w2n n<=scratchStart.
Proof.
intros M Fr Ev H G Gas Floor At Site Here;apply(Yjw7 en caller q args floor(proj1 M));try assumption.
- intros before Bind;destruct YgkP as(tail & E).
refine(YgkV en before YaIf _ ev gas height M Fr Ev H G Gas Bind _);rewrite E;split;reflexivity.
- intros before Bind;apply(YeGN en before floor _(proj1 M)Floor(Yac _ _ _ _ Bind)).
destruct YgkP as(tail & ->);reflexivity.
Qed.



Import QdP.
Theorem Yjw2 {F}(en caller:state 64 F)args ev gas height floor addr:
mapped en ->YG ev ->YD en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->
w2n gas<=200000000 ->YaG floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")args)caller ->
w2n addr+8<=floor \/scratchStart<=w2n addr ->YaaK caller args addr.
Proof.
intros M Fr Ev H G Gas Floor At Side dst src n Args.
pose proof(Yfo _ _ _ _ _ _ At(conj eq_refl eq_refl))as Sites.

assert(Window:floor<=w2n dst /\w2n dst+w2n n<=scratchStart).
{ cbv[log_body Yh guestFn_op_log allcalls]in Sites;cbn in Sites.
destruct Sites as[<-|[<-|[]]].
- exact(YjwQ en caller floor _ dst src n(proj1 M)Floor At Args).
- exact(Yjxy en caller _ _ ev gas height floor M Fr Ev H G Gas Floor At eq_refl(conj eq_refl eq_refl)dst src n Args). }
change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QcX0.

Module QcX1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import Q95 Qr8 QaS QaIk.
Theorem YjxY {F}(en caller z:state 64 F)q args body ls rt r nt floor:
code en=Yi ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaG floor(globals en) ->
lreach(Yh guestFn_op_log)en q caller ->YJ q(strlit "u256_to_be32")args ->
entry_call caller(strlit "u256_to_be32")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return r),z) ->
globals z=globals caller /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory caller a.
Proof.
intros C Ln Nt Floor R Here En Run.
assert(HA:forall y sh args tl(s:state 64 F),lreach(Yh guestFn_op_log)en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart).
{ intros y sh es tl s At;exact(YeGN en s floor _ C Floor(Yac _ _ _ _ At)eq_refl). }
assert(Cu:code caller=Yi)by exact(YcV _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YjxX en caller q args nt floor C Ln Nt HA R Here v1 o Av)as Bo.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord o]))(dec_clock caller))=Yi)by exact Cu.
change scratchStart with 2952790016 in Bo.
destruct(YaSo _ z o r Ce ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(G & W).
split;[exact G|intros a Side;apply W;change scratchStart with 2952790016 in Side;lia].
Qed.
End QcX1.

Module QabM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QvL Qxk QT Qcw Qaz2 Qaf QJ QaS QaIk Qaa QN Qa3.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import Qaje Q95 Qxl Qax QbV.

Import Qahi QcX0 QcX1 Qbr QgM Qav Qom Qcrc Qbw QpD Qdl QU QQ Qap QaE QY Qao Qam.
Import Parameters.
Definition YeG6 f:=List.In f[strlit "memcpy";strlit "u256_to_be32";strlit "log_append"].
Lemma YcWZ {F}(x z:state 64 F)f args r:
code x=Yi ->YeG6 f ->evaluate(panLang.Call(Some(None,None))f args,x)=(r,z) ->YaU r ->
exists body ls rt v y,QJ.entry_call x f args body ls rt /\evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) /\z=set_locals(locals x)y.
Proof.
intros C Names Run Flow.
assert(Safe:primitive_evm_safe_callee 6 f=true).
{ destruct Names as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP _(Yju 6) (panLang.Call(Some(None,None))f args)Safe x z ex C Run). }
destruct(YbI _ _ _ _ _ Run Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
exact(call_none _ _ _ _ Run).
Qed.

Theorem YgkN {F}(en x z:state 64 F)args ev gas height floor r:
mapped en ->YG ev ->YD en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->
w2n gas<=200000000 ->YaG floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,x)=(r,z) ->YaU r ->
globals z=globals x /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M Fr Ev H G Gas Floor At Run Flow;pose proof(YcV _ _ _ _(proj1 M)At)as C.
destruct(YcWZ x z _ _ r C(or_introl eq_refl)Run Flow)as(body & ls & rt & v & y & En & Copy & ->).
pose proof En as(vs & Args & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YaCq Found)as ->.
split;[exact(YMn(set_locals ls(dec_clock x))y _ C Copy)|intros a Side].
pose proof(Yjw2 en x args ev gas height floor a M Fr Ev H G Gas Floor At Side)as Avoid.
exact(Qbw.YgH _(set_locals ls(dec_clock x))a C(YaPp x args _ ls rt a C En Avoid)
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _ C En)_ y Copy).
Qed.


Theorem Yglk {F}(en x z:state 64 F)args nt floor r:
code en=Yi ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaG floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "u256_to_be32")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")args,x)=(r,z) ->YaU r ->
globals z=globals x /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros C Nt Bound Floor At Run Flow.
destruct(YcWZ x z _ _ r(YcV _ _ _ _ C At) (or_intror(or_introl eq_refl))Run Flow)
as(body & ls & rt & v & y & En & Write & ->).
exact(YjxY en x y _ args body ls rt v nt floor C Nt Bound Floor At(conj eq_refl eq_refl)En Write).
Qed.
End QabM.

Module QakF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QvL Qxk QT Qcw Qaz2 Qaf QJ QaS QaIk Qaa QN Qa3.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import Qaje Q95 Qxl Qax QbV.

Import Qahi QabM QQ Qap QaE QY Qao Qbv Qag Qbr QU.
Import panProps.
Import Parameters.
Lemma Yglh target f args:YaPf(panLang.Call target f args)=true ->
target=Some(None,None) /\ YeG6 f.
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;split;[reflexivity|];unfold YaPf in Hit;cbn[Yadx]in Hit;rewrite Bool.orb_false_l in Hit.
unfold YeG6;cbn[List.In].
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;
repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.
End QakF.

Module Q19.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QsS QSr QeX Qf7 QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QQt QBl Qk5 Qt3 QMF QeJ Qbv QnQ QCq.
Import Q8s QZq QxX.
Local Opaque Yi guestAst evaluate.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX.
Import QiZ Qet Qaw QbQ QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi.
Local Opaque Yi guestAst evaluate.

 
Definition YawF {F}(en:state 64 F)hp0 bs tx msg owns ev rec tail l(x:state 64 F):=
xinv ev rec tail l x /\Yab x ev /\Y7 x /\Ybud en x hp0 bs tx msg owns((ev,rec)::tail) /\
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs x=memaddrs en /\be x=be en /\exists h,Yo x h /\aligned 3 h /\w2n hp0<=w2n h<=w2n Yy.

Lemma YdEW {F}(en x y:state 64 F)root stack hp0 bs tx msg owns ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
YawF en hp0 bs tx msg owns ev rec tail l x ->YawF en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Eq D B(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh).
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as G.
split;[exact(Yhz x y root stack ev rec tail l N Eq D Lx)|].
split;[exact(Yej x y ev Eq Bf)|].
split;[unfold Y7,YaL in *;rewrite G;exact Ba|].
split;[exact(Yf16 en x y hp0 bs tx msg owns _ Mem Fz)|].
rewrite G,D,B;unfold Yo;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.

 
Lemma YgkZ {F}(en x y:state 64 F)root stack hp0 bs tx msg fence first owns ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->YZ en bs tx msg fence first owns ->Yo en hp0 ->
YtC en ev rec tail ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
YawF en hp0 bs tx msg owns ev rec tail l x ->YawF en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Ren H0 Pen G D B Keep(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Fr:forall p r,List.In(p,r)((ev,rec)::tail) ->YG p /\Ycp en p r).
{ pose proof Pen as(ActE & TlE & _).
intros p r[E|I];[injection E as <- <-;exact(conj Fe ActE)|split;[exact(proj2(Ylf _ _ _ _ _ N p r I))|exact(TlE p r I)]]. }
split;[exact(YiQC en x y root stack ev rec tail l hp0 N H0 Pen(proj2 Fz)G D Keep Lx)|].
split;[|split;[|split;[exact(frozen_frame en x y hp0 bs tx msg fence first owns _ Ren H0 Fr Keep Fz)|]]].
- exact(proj1(Ydwe x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- exact(proj2(Ydwe x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- rewrite G,D,B;unfold Yo;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.


Import Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.

Definition Yex6:=map strlit["heap_ptr";"bs";"ts"].
Lemma Yjnr {F}(x t:state 64 F)f args p ls rt r:
(forall key,List.In key Yex6 ->preserves_key key 8 f=true) ->panSem.code x=Yi ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->
forall key,List.In key Yex6 ->FLOOKUP(globals t)key=FLOOKUP(globals x)key.
Proof.
intros K C(vs & _ & L & _)E key In;rewrite C in L.
exact(Ybw key 8 f(K key In)vs p ls rt L(set_locals ls(dec_clock x))t r C E).
Qed.

 
Lemma YhAE {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg owns:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site args,YJ site(strlit "alloc")args ->
YcC root start(YawF en hp0 bs tx msg owns ev rec tail l)site(strlit "alloc")args.
Proof.
intros M N site args Here x p ls rt r t At(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yfpv root start ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft & Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YaRt _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & -> & Arg & ->).
destruct(YdK(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & Orig & Room & Limit & _ & Mem & G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h1))in Orig.
unfold Yo in Hh;rewrite Hh in Orig;injection Orig as <-.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yaa h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
pose proof(Room(proj2 Sh))as Up.
assert(Grow:forall low,YaG low(globals x) ->YaG low(globals t)).
{ intros low(h2 & H2 & L2 & U2);rewrite Hh in H2;injection H2 as <-;exists(Yaa h bytes);split;[exact Gq|lia]. }
split;[exact(YlTH x t rootf stack ev rec tail l N Mem Dom Gk Grow Lx)|].
split;[exact Bft|split;[exact Bat|split;[exact(Yf16 en x t hp0 bs tx msg owns _ Mem Fz)|]]].
rewrite !Gk by(intro E;discriminate E).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists(Yaa h bytes);split;[exact Gq|split;[exact(Ymq h bytes)|lia]].
Qed.

 
Lemma log_calls {F}(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->
nested_frames rootf stack((ev,rec)::tail) ->YZ en bs tx msg fence first owns ->Yo en hp0 ->
forall site f args,YawE f=true ->YJ site f args ->
YcC(Yh guestFn_op_log)en(YawF en hp0 bs tx msg owns ev rec tail l)site f args.
Proof.
intros Cs Root M N Ren H0 site f args B Here.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
apply Ymf in B;cbn in B.
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->
YcC(Yh guestFn_op_log)en(YawF en hp0 bs tx msg owns ev rec tail l)site f args).
{ intros Name x p ls rt r t At(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh)Enter Body Fl.
assert(Se:YcE f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct(YiS4 _ en en rootf stack ev rec tail l hp0 bs tx msg fence first owns M N Ren H0 site f args Se Here x p ls rt r t At(conj Lx Fz)Enter Body Fl)as(Lt & Fzt).
destruct(YuX _ en ev rec M Fe site f args Name Here x p ls rt r t At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_ & Bft & Bat).
destruct(YCm _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1(proj1 Lx))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & _).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YOW)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YOW YaOk Yie Ylu];cbn;auto 12).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(Kin _(or_intror(or_introl eq_refl)))),(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl))))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yo in *;rewrite(Keys _(Kin _(or_introl eq_refl)));exact Hh|exact(conj Ah Sh)]. }
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
YawF en hp0 bs tx msg owns ev rec tail l x ->YawF en hp0 bs tx msg owns ev rec tail l y)
by(intros x y E D Be;exact(YdEW en x y rootf stack hp0 bs tx msg owns ev rec tail l N E D Be)).
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- exact(Stack(or_introl eq_refl)).
- exact(reader_invocation _ en _ _ YbJz Same M site args Here).
- exact(Stack(or_intror(or_introl eq_refl))).
- exact(YhAE _ en en rootf stack ev rec tail l hp0 bs tx msg owns M N site args Here).
- intros x p ls rt r t At(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh)Enter Body Fl.
destruct(YiHg start en en _ rootf stack ev rec tail l hp0 bs tx msg fence first owns Cs Root M N Ren H0 site args Here
x p ls rt r t At(conj(conj Lx Fz)(conj Bf Ba))Enter Body Fl)as((Lt & Fzt) & Bft & Bat).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(KK:forall key,List.In key Yex6 ->preserves_key key 8(strlit "extend_memory")=true)
by(intros key I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
pose proof(Yjnr x t _ args p ls rt r KK(proj1 Mx)Enter Body)as Keys.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(or_intror(or_introl eq_refl))),(Keys _(or_intror(or_intror(or_introl eq_refl)))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yo in *;rewrite(Keys _(or_introl eq_refl));exact Hh|exact(conj Ah Sh)].
- exact(reader_invocation _ en _ _ YbQP Same M site args Here).
- exact(Stack(or_intror(or_intror eq_refl))).
Qed.


Import QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag.
Local Opaque Yi guestAst evaluate.

Lemma YgkG target args:YaPf(panLang.Call target(strlit "log_append")args)=true ->
args=[Var Global(strlit "ev");Var Local(strlit "log")].
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;unfold YaPf in Hit;cbn[Yadx]in Hit;rewrite Bool.orb_false_l in Hit.
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;
repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.

 
Theorem YcrE {F}(en:state 64 F)nt floor ev gas height(P:state 64 F->Prop):
mapped en ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaG floor(globals en) ->
YG ev ->YD en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->w2n gas<=200000000 ->
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args,YawE f=true ->YJ site f args ->YcC(Yh guestFn_op_log)en P site f args) ->
(forall x r y,lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->
P x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaU r ->P y) ->
YdX(Yh guestFn_op_log)en P(Yh guestFn_op_log).
Proof.
intros M Nt Bound Alloc Fr Ev H G Gas Same Frame Calls Append.
refine(Yjxf en nt floor P M Nt Alloc Same Frame Calls _).
intros target f args x r y Mark At Px Run Flow;destruct(Yglh _ _ _ Mark)as(-> & Names).
destruct Names as[<-|[<-|[<-|[]]]].
- destruct(YgkN en x y args ev gas height floor r M Fr Ev H G Gas Alloc At Run Flow)as(Keys & Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- destruct(Yglk en x y args nt floor r(proj1 M)Nt Bound Alloc At Run Flow)as(Keys & Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- pose proof(YgkG _ _ Mark)as ->.
exact(Append x r y At Px Run Flow).
Qed.

Lemma YgkE:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

 
Lemma YgkF {F}(en x y:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns r:
mapped en ->nested_frames root stack((ev,rec)::tail) ->YZ en bs tx msg fence first owns ->Yo en hp0 ->
YtC en ev rec tail ->
lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->
YawF en hp0 bs tx msg owns ev rec tail l x ->YcfG en x ev hp0 bs tx msg owns tail ->
evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaU r ->
YawF en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros M N Ren H0 Pen R Lx Ap E Fl.
pose proof Lx as(Xx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh).
assert(Cx:panSem.code x=Yi)by exact(YcV _ _ _ _(proj1 M)R).
assert(Mx:mapped x)by(split;[exact Cx|rewrite Dx;exact(proj2 M)]).
destruct r as[rr|].
- exfalso.
assert(Normal:normal_or_return(Some rr)).
{ destruct rr as[| | | |rv|tag ex|evt];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 6)(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])
ltac:(vm_compute;reflexivity)x y _ Cx E). }
destruct(YbI _ _ _ _ _ E Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Er & _);discriminate Er.
- destruct(call_none _ _ x y E)as(b & ls & rt & v & z & Enter & Body & ->).
destruct(Ydi x(strlit "log_append")_ b ls rt _ _ _ 0%nat(strlit "e")(Var Global(strlit "ev"))Cx Enter YgkE eq_refl eq_refl)as(w & -> & Ew & He).
destruct(Ydi x(strlit "log_append")_ _ ls rt _ _ _ 1%nat(strlit "log")(Var Local(strlit "log"))Cx Enter YgkE eq_refl eq_refl)as(lg & _ & _ & Hl).
pose proof Xx as(((Ev & _) & _) & _).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Ew;unfold YD in Ev;rewrite Ev in Ew;injection Ew as <-.
destruct(YhCH en(set_locals ls(dec_clock x))z root stack ev rec tail l hp0 bs tx msg fence first owns lg h v
N Ren H0 Pen Mx He Hl Hh(proj1 Sh)(proj2 Sh)Ah Xx Bf Ba Fz Ap Body)as(_ & Xz & Bfz & Baz & Fzz & Kz & Dz & Bez & stop & Hst & Ast & Sst).
assert(Lz:YawF en hp0 bs tx msg owns ev rec tail l z).
{ split;[exact Xz|split;[exact Bfz|split;[exact Baz|split;[exact Fzz|]]]].
rewrite(Kz(strlit "bs")ltac:(cbn;tauto)),(Kz(strlit "ts")ltac:(cbn;tauto)).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs z=memaddrs en);rewrite Dz;exact Dx|split;[change(be z=be en);rewrite Bez;exact Bx|]]]].
exists stop;split;[exact Hst|split;[exact Ast|lia]]. }
exact(YdEW en z _ root stack hp0 bs tx msg owns ev rec tail l N eq_refl eq_refl eq_refl Lz).
Qed.


 
Lemma YeGP {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail l:
xinv ev rec tail l en ->Yab en ev ->Y7 en ->YZ en bs tx msg fence first owns ->Yo en hp0 ->
YawF en hp0 bs tx msg owns ev rec tail l en.
Proof.
intros Lx Bf Ba Ren H0.
pose proof Ren as(h & _ & _ & _ & H & Ah & Hi & _).
unfold Yo in H0,H;rewrite H0 in H;injection H as <-.
split;[exact Lx|split;[exact Bf|split;[exact Ba|split;[split;[intros;reflexivity|intros p r I tab T;split;[reflexivity|intros;reflexivity]]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists hp0;split;[exact H0|split;[exact Ah|lia]]]]]].
Qed.

 
End Q19.

Module Qac6.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QsS QSr QeX Qf7 QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QQt QBl Qk5 Qt3 QMF QeJ Qbv QnQ QCq.
Import Q8s QZq QxX.
Local Opaque Yi guestAst evaluate.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.

 






 
Lemma YgkJ {F}(start en:state 64 F)rootf stack ev rec tail:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->
nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,YawE f=true ->YJ site f args ->
YcC(Yh guestFn_op_log)en(fun x=>Yaw x ev rec /\Yab x ev /\Y7 x /\YdV en x ev rec)site f args.
Proof.
intros Cs Root M N site f args B Here x p ls rt r t At(Sx & Bf & Ba & Ox)Enter Body Fl.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ymf in B;cbn in B.
assert(ByMem:memory t=memory x ->globals t=globals x ->Yaw t ev rec /\Yab t ev /\Y7 t /\YdV en t ev rec).
{ intros Mt Gt;assert(D:Yx t=Yx x)by(unfold Yx;rewrite Mt,Gt;reflexivity).
split;[exact(Yei x t ev rec D Sx)|split;[exact(Yej x t ev D Bf)|split;[unfold Y7,YaL in *;rewrite Gt;exact Ba|]]].
intros a A;rewrite Mt;exact(Ox a A). }
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- destruct(YuX _ en ev rec M Fe site _ args(or_introl eq_refl)Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St & Bft & Bat).
destruct(YjI _ en en ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_ & Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YAp x t _ args p ls rt r YbJz(proj1 Mx)Enter Body)as(Mt & Gt);exact(ByMem Mt Gt).
- destruct(YuX _ en ev rec M Fe site _ args(or_intror(or_introl eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St & Bft & Bat).
destruct(YjI _ en en ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_ & Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(Yfpv _ en ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft & Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YaRt _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & -> & Arg & ->).
destruct(YdK(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & _ & _ & _ & _ & Mem & G).
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
split;[|split;[exact Bft|split;[exact Bat|intros a A;rewrite Mem;exact(Ox a A)]]].
apply(YcPP x t ev rec Fe Gap);[intros k I;apply Gk;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];intro Eq;discriminate Eq|intros i _;rewrite Mem;reflexivity|intros off _;rewrite Mem;reflexivity|exact Sx].
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
split;[exact Sz|split;[exact Bz|split;[exact Az|]]].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(Ycz x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YAp x t _ args p ls rt r YbQP(proj1 Mx)Enter Body)as(Mt & Gt);exact(ByMem Mt Gt).
- destruct(YuX _ en ev rec M Fe site _ args(or_intror(or_intror eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St & Bft & Bat).
destruct(YjI _ en en ev rec site(strlit "pc_add")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_ & Ot).
exact(conj St(conj Bft(conj Bat Ot))).
Qed.

 
End Qac6.

Module QcFI.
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
Definition Yjxb : prog 64 :=Seq
(Call(Some(None,None)) (strlit "op_log") [Op Sub[Var Local(strlit "op");Const(n2w 160)]])
(panLang.Return(Const(n2w 0))).
Lemma YgkR(op:N) : 160<=op<=164 ->
exists n,YfR(n2w op)dispatcher=Some(n,Some Yjxb).
Proof.
intros Range;assert(op=160 \/ op=161 \/ op=162 \/ op=163 \/ op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];eexists;vm_compute;reflexivity.
Qed.
End QcFI.

Module Qaco.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import QcFI QCW QJ Qao.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Theorem YbgV {F}(s t:state 64 F) (op:N)r(P:state 64 F->Prop):
(forall x y,Yl y=Yl x ->P x ->P y) ->
160<=op<=164 ->Ya s(strlit "op")(n2w op) ->mapped s ->
(forall en z out,reached dispatcher s log_body en ->Yl en=Yl s ->
Ya en(strlit "ntopics")(n2w(op-160)) ->evaluate(log_body,en)=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Frame Range Op M Body Run Flow;destruct(YgkR op Range)as(cost & Route).
pose proof(YEN _ _ _ _ _ _ _ Route Op(reached_root dispatcher s))as Leaf.
destruct(YkK _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w op-n2w 160:word 64)%w).
assert(Tval:w2n topics=op-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w op:word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(ls:=(FEMPTY |+ (strlit "ntopics",ValWord topics)) : fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some(log_body,(ls,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],(log_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs : mlstring*shape => eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "op_log")args)(panLang.Return(panLang.Const(n2w 0))),s)=(r,t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
rewrite A,(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in *.
assert(Inside:reached dispatcher s log_body en).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exists[ValWord topics];split;[exact A|split;[rewrite(proj1 M);exact Look|exact Tick]]]. }
assert(Nt:Ya en(strlit "ntopics")(n2w(op-160)))by(rewrite <-Tval,n2w_w2n;reflexivity).
destruct(evaluate(log_body,en))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Flow)].
Qed.
End Qaco.

Module QaaQ.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbw.
Open Scope N_scope.
Import QN QJ Qaf Qbw.
Open Scope N_scope.
Import Qcw Qdc QnV.
Open Scope N_scope.
 
Import QeV.
 
Fixpoint evm_caught(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag))
| Dec _ _ _ b|While _ b=>evm_caught allow b
| DecCall _ _ f _ b=>allow f && evm_caught allow b
| Seq a b|If _ a b=>evm_caught allow a && evm_caught allow b
| Call c f _=>match c with Some(_,Some(label,(_,b)))=>(allow f ||bool_decide(label=evm_tag)) && evm_caught allow b | _=>allow f end
| _=>true end.
End QaaQ.

Module Q79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qv2 QR7 QQm QG7 QMn QZe QPa QIp Qbv Qbr QaV QaE QbF QU QN QT QJ Qaf Qab QQ Qni QdO Qah QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qc5 Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
 
Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
Fixpoint exc_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
| Dec _ _ _ b=>exc_target mark b
| Seq a b=>if evm_caught Yeu a then exc_target mark b else None
| _=>None end.










Definition Yd0L(p:prog 64):bool:=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ev")|_=>false end.
Definition Yfcq:=match exc_target Yd0L(Yh guestFn_finish_child)with Some(Seq _(Seq _ t))=>t|_=>panLang.Skip end.
Definition parent_load:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 8)]).
Definition Yd0M:=Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))(Seq(Assign Global(strlit "cur_cont")parent_load)Yfcq).


Definition tail_names:=Eval vm_compute in call_closure 5000[] (Qcr.callees Yfcq).




Local Opaque evaluate Yi guestAst.
End Q79.

Module Q43.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QZn Qex.
Open Scope N_scope.


Import QaP.
 
Definition dst_ok key(d:option(varkind*varname)):bool:=match d with Some(Local,name)=>negb(bool_decide(key=name))|_=>true end.
Fixpoint framed_h key(p:prog 64):bool:=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>framed_h key b
| Seq a b | If _ a b=>framed_h key a && framed_h key b
| Call(Some(d,None))_ _=>dst_ok key d
| Call(Some(d,Some(_,(var,h))))_ _=>dst_ok key d && negb(bool_decide(key=var)) && framed_h key h
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma YfSb {F} key d(s t:state 64 F)rv:dst_ok key d=true ->
FLOOKUP(locals(match d with Some(rk,rt)=>set_kvar rk rt rv(set_locals(locals s)t)|None=>set_locals(locals s)t end))key=FLOOKUP(locals s)key.
Proof.
intros D;destruct d as[[[]name]|];cbn[dst_ok]in D;cbn[set_kvar set_var set_locals set_global locals];try reflexivity.
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in D;discriminate D|reflexivity].
Qed.
Lemma YajK {F} key:forall p,framed_h key p=true ->@Ya5E F key p.
Proof.
fix IH 1;intros p C.
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[framed_h]in C;try discriminate C;try solve[apply YbA9;exact(IH p C)].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(Ya8x key x st u);[exact(IH p C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct vk;[|reflexivity];cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[rewrite(proj2(bool_decide_spec _)eq_refl)in C;discriminate C|reflexivity].
- destruct(eval st ea)as[[[w]|xs|nm xs]|],(eval st eb);try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IH p1 A _ _ _ U ok).
+ rewrite(IH p2 B _ _ _ E ok);exact(IH p1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IH p1 A _ _ _ E ok)|exact(IH p2 B _ _ _ E ok)].
- destruct o as[[d h]|];[|discriminate C].
destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
assert(Dk:dst_ok key d=true)by(destruct h as[[eid'[evar hp]]|];[apply Bool.andb_true_iff in C as[C _];apply Bool.andb_true_iff in C as[C _];exact C|exact C]).
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as <- <-;contradiction].
+ destruct(negb _);[injection E as <- <-;contradiction|].
destruct d as[[rk rt]|].
* destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
exact(YfSb key(Some(rk,rt))st u v Dk).
* injection E as <- <-;exact(YfSb key None st u v Dk).
+ destruct h as[[eid'[evar hp]]|];[|injection E as <- <-;contradiction].
apply Bool.andb_true_iff in C as[C Ch];apply Bool.andb_true_iff in C as[_ Cv].
destruct(bool_decide(m=eid'));[|injection E as <- <-;contradiction].
destruct(FLOOKUP(eshapes st)m);[|injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction].
rewrite(IH hp Ch _ _ _ E ok);cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Cv;discriminate Cv|reflexivity].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
eapply(Ya8x key x st u);[exact(IH p C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;contradiction];destruct(_ && _)%bool;injection E as <- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Q43.

Module Q44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qv2 QR7 QQm QG7 QMn QZe QPa QIp Qbv Qbr QaV QaE QbF QU QN QT QJ Qaf Qab QQ Qni QdO Qah QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qc5 Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
 
Import Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
 
Fixpoint decl_names(n:nat)(p:prog 64):list mlstring:=match n,p with S n',Dec k _ _ b=>k::decl_names n' b|_,_=>[]end.
Fixpoint unmarked_decls(mark:prog 64->bool)(n:nat)(p:prog 64):bool:=match n,p with
|O,_=>true |S n',Dec _ _ _ b=>negb(mark p) && unmarked_decls mark n' b |S _,_=>false end.


Lemma YS3 {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->
exists v,eval s e=Some v /\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.


Lemma hw_same {F}(s:state 64 F)k r:Ya(set_var k(ValWord r)s)k r.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Lemma Ygj7 {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(locals(set_var k2 v s))k=FLOOKUP(locals s)k.
Proof.
intros N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Definition Yj5P:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 0)]).
Definition Yjnw:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 16)]).
Example body_head:Yh guestFn_finish_child=
Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev"))
(Dec(strlit "parent")One Yj5P(Dec(strlit "kind")One Yjnw(Qow.drop_declarations 4(Yh guestFn_finish_child))))).
Proof. vm_compute;reflexivity. Qed.
Example body_rest:Qow.drop_declarations 7(Qow.drop_declarations 4(Yh guestFn_finish_child))=Seq Yco Yd0M /\
unmarked_decls Yd0L 7(Qow.drop_declarations 4(Yh guestFn_finish_child))=true /\
existsb(fun x=>bool_decide(x=strlit "parent"))(decl_names 7(Qow.drop_declarations 4(Yh guestFn_finish_child)))=false /\
existsb(fun x=>bool_decide(x=strlit "rec"))(decl_names 7(Qow.drop_declarations 4(Yh guestFn_finish_child)))=false /\
Yd0L(Seq Yco Yd0M)=false /\Yd0L Yd0M=true /\
framed_h(strlit "parent")Yco=true /\framed_h(strlit "rec")Yco=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

 


Lemma YaMJ {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma Ybt7 {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Definition create_branch:=match Yco with If _ a _=>a|q=>q end.
Example creation_shape:Yco=If(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))create_branch panLang.Skip /\
existsb(fun x=>bool_decide(x=strlit "kind"))(decl_names 7(Qow.drop_declarations 4(Yh guestFn_finish_child)))=false /\
existsb(fun x=>bool_decide(x=strlit "child"))(decl_names 7(Qow.drop_declarations 4(Yh guestFn_finish_child)))=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc9S {F}(s mid:state 64 F)v:FLOOKUP(locals s)(strlit "kind")=Some v ->v<>ValWord(n2w 2) ->
evaluate(Yco,s)=(None,mid) ->mid=s.
Proof.
intros Lk Ne E;destruct creation_shape as(Sh & _ & _);rewrite Sh in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Lk in E.
destruct v as[[w]|xs|nm xs];cbn in E;try discriminate E.
destruct(bool_decide(w=n2w 2))eqn:Cw.
- exfalso;apply Ne;apply bool_decide_spec in Cw;now subst.
- assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Z in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;now injection E as <-.
Qed.
End Q44.

Module QBT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qv2 QR7 QQm QG7 QMn QZe QPa QIp Qbv Qbr QaV QaE QbF QU QN QT QJ Qaf Qab QQ Qni QdO Qah QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qc5 Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
 
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
 
 
Lemma YbJT {F} root(start:state 64 F)q u:lreach root start q u ->
(q=root /\u=start) \/exists p1 s1,lchild root start p1 s1 /\lreach p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply lr0].
- exists p1,s1;split;[exact S1|exact(lrs _ _ _ _ _ _ R1 Step)].
Qed.
Lemma YcXm {F} k sh e b(s u:state 64 F)q:lreach(Dec k sh e b)s q u ->
u=s \/exists v,eval s e=Some v /\lreach b(set_var k v s)q u.
Proof.
intros R;destruct(YbJT _ _ _ _ R)as[[_ ->]|(p1 & s1 & S1 & R1)];[now left|right].
inversion S1;subst;eauto.
Qed.
Lemma YeH5 {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->
u=s \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YbJT _ _ _ _ R)as[[_ ->]|(p1 & s1 & S1 & R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma Ygmv {F} vk k e(s u:state 64 F)q:lreach(Assign vk k e)s q u ->u=s.
Proof. intros R;destruct(YbJT _ _ _ _ R)as[[_ ->]|(p1 & s1 & S1 & R1)];[reflexivity|inversion S1]. Qed.
Section KeepsLexical.
Variable key:mlstring.
Variable allow:funname->bool.
Hypothesis closed:forallb(entry_ok key allow)(functions guestAst)=true.
Lemma YpJ {F} p(s u:state 64 F)q:code s=Yi ->keeps_key key allow p=true ->lreach p s q u ->
keeps_key key allow q=true /\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C K R;induction R as[|p' s' q u R IH L];[split;[exact K|reflexivity]|].
destruct IH as(Kp & Gs).
assert(Cs:code s'=Yi)by exact(YcV _ _ _ _ C R).
destruct L;cbn[keeps_key]in Kp.
- split;[exact Kp|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka _];split;[exact Ka|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[exact Kb|].
match goal with E:evaluate(?a,?st)=(None,_) |- _=>rewrite(Yao key allow closed(a,st)Cs Ka _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[destruct(negb _);assumption|exact Gs].
- split;[exact Kp|exact Gs].
- split;[exact Kp|].
match goal with E:evaluate(?a,dec_clock ?st)=_ |- _=>rewrite(Yao key allow closed(a,dec_clock st)Cs Kp _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Kf Kd];apply Bool.andb_true_iff in Kd as[_ Kh].
split;[exact Kh|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_ |- _=>
pose proof(Yzm key allow closed st _ _ bd l r Cs En Kf)as Kb;
rewrite<-Gs;exact(Yao key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
- apply Bool.andb_true_iff in Kp as[Kf Kq];split;[exact Kq|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_ |- _=>
pose proof(Yzm key allow closed st _ _ bd l r Cs En Kf)as Kb;
rewrite<-Gs;exact(Yao key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
Qed.
End KeepsLexical.
Lemma YjAC {F} n:forall p(s u:state 64 F)q,unmarked_decls(fun _=>false)n p=true ->lreach p s q u ->
globals u=globals s \/exists sn,lreach(Qow.drop_declarations n p)sn q u /\Yl sn=Yl s /\
forall k,existsb(fun x=>bool_decide(x=k))(decl_names n p)=false ->FLOOKUP(locals sn)k=FLOOKUP(locals s)k.
Proof.
induction n as[|n IH];intros p s u q U R.
- right;exists s;split;[exact R|split;[reflexivity|reflexivity]].
- destruct p;cbn in U;try discriminate U.
destruct(YcXm _ _ _ _ _ _ _ R)as[->|(v & Ev & R1)];[now left|].
destruct(IH p(set_var m v s)u q U R1)as[G|(sn & Rn & Fn & Ln)];[now left|right].
exists sn;split;[exact Rn|split;[exact Fn|]].
intros k N;cbn[decl_names existsb]in N;apply Bool.orb_false_iff in N as[N1 N2].
rewrite(Ln k N2);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N1;discriminate N1.
Qed.
Definition YiKm:=Eval vm_compute in call_closure 5000[] (Qcr.callees(Yh guestFn_finish_child)).
Definition Yetl f:=existsb(fun g=>bool_decide(g=f))YiKm.
Example finish_ev_checks:keeps_key(strlit "ev")Yetl Yco=true /\keeps_key(strlit "ev")Yetl Yfcq=true /\
forallb(entry_ok(strlit "ev")Yetl)(functions guestAst)=true /\
unmarked_decls(fun _=>false)7(Qow.drop_declarations 4(Yh guestFn_finish_child))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiWp {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(globals(set_global k2 v s))k=FLOOKUP(globals s)k.
Proof.
intros N;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Lemma YiWq {F}(s:state 64 F)k v:FLOOKUP(globals(set_global k v s))k=Some v.
Proof. cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YbYz {F}(fin u:state 64 F)q child old parent:
code fin=Yi ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->
lreach(Yh guestFn_finish_child)fin q u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) \/FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent).
Proof.
intros Cf Ev Cur Par R.
destruct finish_ev_checks as(K1 & KT & Cl & Un).
destruct body_rest as(Rest & _ & Np & _ & _ & _ & Fpar & _).
rewrite body_head in R.
destruct(YcXm _ _ _ _ _ _ _ R)as[->|(v1 & E1 & R1)];[now left|].
assert(V1:v1=ValWord old).
{ cbn[eval]in E1;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v1)in E1;rewrite Cur in E1;now injection E1. }
subst v1.
destruct(YcXm _ _ _ _ _ _ _ R1)as[->|(v2 & E2 & R2)];[now left|].
destruct(YcXm _ _ _ _ _ _ _ R2)as[->|(v3 & E3 & R3)];[now left|].
set(s1:=set_var(strlit "rec")(ValWord old)fin)in *.
set(s2:=set_var(strlit "child")v2 s1)in *.
assert(H2:Ya s2(strlit "rec")old).
{ unfold Ya,s2;rewrite Ygj7 by(vm_compute;reflexivity);exact(hw_same fin _ old). }
pose proof(Yb2S s2 _ _ _ _ H2 E3)as V3.
rewrite(proj1 WORD_ADD_0(n2w 0)),(proj1 WORD_ADD_0 old)in V3.
change(v3=Val(memory fin old))in V3;rewrite Par in V3;subst v3.
destruct(YcXm _ _ _ _ _ _ _ R3)as[->|(v4 & E4 & R4)];[now left|].
set(s3:=set_var(strlit "parent")(ValWord parent)s2)in *.
set(s4:=set_var(strlit "kind")v4 s3)in *.
destruct(YjAC 7 _ s4 u q Un R4)as[G|(s11 & R11 & SF & L11)];[left;rewrite G;exact Ev|].
rewrite Rest in R11.
assert(Ev11:FLOOKUP(globals s11)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl s11))(strlit "ev")=Some(ValWord child));rewrite SF;exact Ev).
assert(C11:code s11=Yi)by(change(code(Yl s11)=Yi);rewrite SF;exact Cf).
assert(Lp11:FLOOKUP(locals s11)(strlit "parent")=Some(ValWord parent)).
{ rewrite(L11 _ Np);unfold s4;rewrite Ygj7 by(vm_compute;reflexivity);exact(hw_same s2 _ parent). }
destruct(YeH5 _ _ _ _ _ R11)as[->|[Ri|(mid & Emid & Rm)]];[now left| |].
{ left;rewrite(proj2(YpJ _ _ Cl _ _ _ _ C11 K1 Ri));exact Ev11. }
assert(EvM:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))
by(rewrite(Yao _ _ Cl(Yco,s11)C11 K1 _ _ Emid);exact Ev11).
assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emid)C11).
assert(LpM:FLOOKUP(locals mid)(strlit "parent")=Some(ValWord parent))
by(rewrite(YajK _ _ Fpar s11 mid None Emid Logic.I);exact Lp11).
unfold Yd0M in Rm.
destruct(YeH5 _ _ _ _ _ Rm)as[->|[Ra|(w1 & A1 & Rw)]];[now left|left;rewrite(Ygmv _ _ _ _ _ _ Ra);exact EvM|].
rewrite evaluate_eqn in A1;cbn[evaluate_body eval]in A1;rewrite LpM in A1.
destruct(is_valid_value _ _ _ _)in A1;[injection A1 as <-|discriminate A1].
set(w:=set_global(strlit "ev")(ValWord parent)mid)in *.
assert(EvW:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by exact(YiWq mid _ _).
destruct(YeH5 _ _ _ _ _ Rw)as[->|[Rc|(w2 & A2 & Rt)]];[now right|right;rewrite(Ygmv _ _ _ _ _ _ Rc);exact EvW|].
rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2.
destruct(eval w parent_load)as[val|];[|discriminate A2].
destruct(is_valid_value _ _ _ _)in A2;[injection A2 as <-|discriminate A2].
assert(Ew2:FLOOKUP(globals(set_global(strlit "cur_cont")val w))(strlit "ev")=Some(ValWord parent))
by(rewrite YiWp by(vm_compute;reflexivity);exact EvW).
right;rewrite(proj2(YpJ _ _ Cl _(set_global(strlit "cur_cont")val w)_ _ CM KT Rt));exact Ew2.
Qed.
Corollary YamQ {F}(fin u:state 64 F)q child old parent:
code fin=Yi ->YD fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->
YG child ->YG parent ->
lreach(Yh guestFn_finish_child)fin q u ->exists ev,YD u ev /\YG ev.
Proof.
intros Cf Ev Cur Par Fc Fp R.
destruct(YbYz fin u q child old parent Cf Ev Cur Par R)as[E|E];[exists child|exists parent];split;assumption.
Qed.
End QBT.

Module Q3t.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qa3.
Import Qch Qax Qcr QaU Qkr Qm5 Qjb QaVd QKb QY QaF Qak Qav QlG QBT QsJ Qag QaL Qaq QN.
Import QU Qaf QaE Qap QZ QQ.
Import Parameters.
Open Scope N_scope.

 
Local Abbreviation root:=Yc0.
Definition YlwJ(q:prog 64):bool:=match q with Seq(While _(Seq(Call _ f _)_))_=>bool_decide(f=strlit "log_append")|_=>false end.
Definition Y7r(q:prog 64):bool:=List.existsb YlwJ(subs q).
Definition Yeg0(f:funname):bool:=bool_decide(f=strlit "incorporate_child_on_success").
Definition YblC:=Eval vm_compute in grow_preparation 20(source_callees root).
Definition Yerm(c:word 64):bool:=bool_decide(c=n2w 64) || bool_decide(c=n2w 72) || bool_decide(c=n2w 184) || bool_decide(c=n2w 192).
Definition Ye32(a:prog 64):bool:=match a with
|Store(Op asm.Add[Var Global k;Const c])(Op _ _)=>bool_decide(k=strlit "ev") && Yerm c
|Call(Some(None,None))f[Var Local x]=>bool_decide(f=strlit "incorporate_child_on_error") && bool_decide(x=strlit "child")
|If _(Assign Local k _)Skip=>negb(bool_decide(k=strlit "child"))
|_=>false end.
Definition YdW4(p:prog 64):bool:=match p with
|Seq a b=>if Y7r b then Ye32 a else true
|Dec k _ _ _=>negb(bool_decide(k=strlit "child"))
|_=>false end.
Definition Yef4(q:prog 64):bool:=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "incorporate_child_on_success")|_=>false end.
Example prefix_checks:
forallb(YqF Y7r Yeg0)(functions guestAst)=true /\
forallb(YaE(YhI Y7r Y7r)(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI Y7r Y7r)(fun _=>true)root=true /\Y7r root=false /\
forallb(fun q=>if Y7r q then YdW4 q else true)(subs(Yh guestFn_incorporate_child_on_success))=true /\
forallb(fun g=>forallb(fun q=>negb(Yef4 q))(subs(bodyof g)))YblC=true /\
forallb(fun g=>bool_decide(g=strlit "incorporate_child_on_success") || forallb(fun q=>negb(Y7r q))(subs(bodyof g)))YblC=true /\
forallb(fun f=>existsb(fun g=>bool_decide(g=f))YblC)(callees root)=true /\
forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))YblC)(callees(bodyof g)))YblC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.
Definition YeSt {F}(s0 x:state 64 F)parent child:=
(forall a,YzZ parent a ->memory x a=memory s0 a) /\globals x=globals s0 /\
FLOOKUP(locals x)(strlit "child")=Some(ValWord child) /\code x=Yi.

Lemma op_word {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;
intros E;try discriminate E;
match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[injection E as <-;eexists;reflexivity|discriminate E]end.
Qed.

Lemma store_keeps {F}(u x:state 64 F)e v:evaluate(Store e v,u)=(None,x) ->globals x=globals u /\locals x=locals u /\code x=code u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;
intros E;try discriminate E;injection E as <-;cbn;auto.
Qed.

Lemma YjQj parent a c:Yerm c=true ->YzZ parent a ->a<>(parent+c)%w.
Proof.
intros Ok Out;unfold Yerm in Ok.
repeat rewrite orb_true_iff in Ok;repeat rewrite bool_decide_spec in Ok.
destruct Ok as[[[->| ->]| ->]| ->];apply Out;cbn;tauto.
Qed.

Example on_error_decl:FLOOKUP Yi(strlit "incorporate_child_on_error")=
Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YkXO {F}(s0 u x:state 64 F)parent child a:
Ye32 a=true ->YeSt s0 u parent child ->Yali parent child ->
FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->evaluate(a,u)=(None,x) ->YeSt s0 x parent child.
Proof.
intros S(Mu & Gu & Cu & Ku)Sep Ev E.
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite Gu;exact Ev).
destruct a;cbn[Ye32]in S;try discriminate S;
repeat match type of S with context[match ?c with _=>_ end]=>destruct c;try discriminate S end.
-  
apply andb_true_iff in S as(Ek & Ok);apply bool_decide_spec in Ek;subst.
assert(A:eval u(Op asm.Add[Var Global(strlit "ev");Const w])=Some(ValWord(parent+w)%w)).
{ cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Evu;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yuk _ _ _ _ E)as(v & V);destruct(op_word _ _ _ _ V)as(wv & ->).
destruct(YbE _ _ _ _ _ _ A V E)as(_ & _ & Fr).
destruct(store_keeps _ _ _ _ E)as(Gx & Lx & Cx).
split;[intros a Out;rewrite(Fr a(YjQj parent a w Ok Out));exact(Mu a Out)|].
split;[rewrite Gx;exact Gu|split;[rewrite Lx;exact Cu|rewrite Cx;exact Ku]].
-  
revert E;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval u _)as[[[w]|vs|nm fs]|];try(intros E;discriminate E).
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end.
+ rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|-context[match eval u ?ex with _=>_ end]=>destruct(eval u ex)as[val|]end;[|intros E;discriminate E].
destruct(is_valid_value _ _ _ _);intros E;[injection E as <-|discriminate E].
split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
apply negb_true_iff in S;destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in S;discriminate S|exact Cu].
+ rewrite evaluate_eqn;cbn[evaluate_body];intros E;inversion E;subst;exact(conj Mu(conj Gu(conj Cu Ku))).
-  
apply andb_true_iff in S as(Ef & Ex);apply bool_decide_spec in Ef,Ex;subst.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & rt & v & z & Args & Look & Run & _ & ->).
assert(Tick:clock u<>0).
{ intro Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Z in E;discriminate. }
assert(Enter:QJ.entry_call u(strlit "incorporate_child_on_error")[Var Local(strlit "child")]p ls rt)by(exists vs;auto).
destruct(Ydi u _ _ p ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))Ku Enter on_error_decl eq_refl eq_refl)
as(wc & -> & Ec & Hc).
cbn[eval lookup_kvar]in Ec;rewrite Cu in Ec;injection Ec as <-.
destruct(YcLh(set_locals ls(dec_clock u))z parent child v Evu Hc Sep Run)as(Gz & _ & Fz).
split;[|split;[exact(eq_trans Gz Gu)|split;[exact Cu|]]].
+ intros a Out;change(memory z a=memory s0 a);rewrite Fz;[exact(Mu a Out)|].
intros i Ii;apply Out;cbn in Ii|-*;tauto.
+ change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Ku.
Qed.

Lemma Ygn9(l:list funname)f:existsb(fun g=>bool_decide(g=f))l=true ->In f l.
Proof. intros E;apply existsb_exists in E as(g & I & B);apply bool_decide_spec in B;subst;exact I. Qed.
Example success_decl:FLOOKUP Yi(strlit "incorporate_child_on_success")=
Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)).
Proof. vm_compute;reflexivity. Qed.
Example success_bodyof:bodyof(strlit "incorporate_child_on_success")=Yh guestFn_incorporate_child_on_success.
Proof. vm_compute;reflexivity. Qed.

Theorem Yccd {F}(s0 x:state 64 F)parent child q:
code s0=Yi ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->
Ya s0(strlit "child")child ->Yali parent child ->
reached root s0 q x ->Y7r q=true ->YeSt s0 x parent child.
Proof.
intros C Ev Ch Sep R.
destruct prefix_checks as(Decl & Parents & RootSafe & RootOff & Shapes & NoCall & OnlySucc & Croot & Cclosed).
assert(CrootP:forall f,In f(callees root) ->In f YblC)
by(intros f I;exact(Ygn9 _ _((proj1(forallb_forall _ _)Croot)f I))).
assert(CclosedP:forall g f,In g YblC ->In f(callees(bodyof g)) ->In f YblC)
by(intros g f Ig If;exact(Ygn9 _ _((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)Cclosed)g Ig))f If))).
assert(Where:forall p u,reached root s0 p u ->(p=root /\u=s0) \/exists g,In g YblC /\In p(subs(bodyof g))).
{ intros p u At;destruct(YaDn root s0 YblC C CrootP CclosedP p u At)as[L|G];[left|right;exact G].
destruct(YbJT _ _ _ _ L)as[(-> & ->)|(p1 & u1 & S1 & _)];[split;reflexivity|inversion S1]. }
assert(Loc:forall p u,reached root s0 p u ->Y7r p=true ->YdW4 p=true).
{ intros p u At Mp;destruct(Where p u At)as[(-> & _)|(g & Ig & Ip)];[rewrite RootOff in Mp;discriminate Mp|].
pose proof((proj1(forallb_forall _ _)OnlySucc)g Ig)as Og;apply orb_true_iff in Og as[Eg|Ng].
- apply bool_decide_spec in Eg;subst g;rewrite success_bodyof in Ip.
pose proof((proj1(forallb_forall _ _)Shapes)p Ip)as Sh;cbv beta in Sh;rewrite Mp in Sh;exact Sh.
- pose proof((proj1(forallb_forall _ _)Ng)p Ip)as Np;cbv beta in Np;rewrite Mp in Np;discriminate Np. }
induction R as[|p u q x At IH Edge].
- intro M;rewrite RootOff in M;discriminate M.
- intro Mq.
pose proof(YaT _ _ Parents root s0 p u C RootSafe At)as Safe.
assert(Parent:Yi6 Y7r p=true ->Y7r p=true).
{ intro K;unfold YhI in Safe;rewrite K in Safe;destruct(Y7r p);[reflexivity|discriminate Safe]. }
pose proof(YN _ _ C _ _ At)as Cu.
destruct Edge.
+  
match type of At with reached _ _ ?P _=>assert(Mp:Y7r P=true)by(apply Parent;cbn[Yi6];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;cbn[YdW4]in Sh;apply negb_true_iff in Sh.
destruct(IH Mp)as(Mu & Gu & Cu' & Ku);split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in Sh;discriminate Sh|exact Cu'].
+  
apply IH;apply Parent;cbn[Yi6];rewrite Mq;reflexivity.
+  
match type of At with reached _ _ ?P _=>assert(Mp:Y7r P=true)by(apply Parent;cbn[Yi6];rewrite Mq;apply orb_true_r)end.
pose proof(Loc _ _ At Mp)as Sh;cbn[YdW4]in Sh;rewrite Mq in Sh.
match goal with E:evaluate(?a,_)=(None,_)|-_=>exact(YkXO s0 _ _ parent child a Sh(IH Mp)Sep Ev E)end.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y7r P=true)end.
{ apply Parent;cbn[Yi6];destruct(negb _)in Mq;rewrite Mq;[reflexivity|apply orb_true_r]. }
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:Yeg0 f=true)by(eapply(Yakc Y7r);[exact Decl|exact Cu|exact E|exact Mq]);rename E into H end.
apply bool_decide_spec in Af;subst.
destruct(Where _ _ At)as[(Er & ->)|(g & Ig & Ip)].
* injection Er;intros;subst.
destruct(Ydi s0 _ _ body ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))C H success_decl eq_refl eq_refl)
as(wc & -> & Ec & Hc).
cbn[eval lookup_kvar]in Ec;rewrite Ch in Ec;injection Ec as <-.
split;[intros a _;reflexivity|split;[reflexivity|split;[exact Hc|exact C]]].
* exfalso;pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[Yef4]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+  
match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:Yeg0 f=true)by(eapply(Yakc Y7r);[exact Decl|exact Cu|exact E|exact Mq])end.
apply bool_decide_spec in Af;subst.
exfalso;destruct(Where _ _ At)as[(Er & _)|(g & Ig & Ip)];[discriminate Er|].
pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[Yef4]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y7r P=true)by(apply Parent;cbn[Yi6];rewrite Mq;reflexivity)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
exfalso;pose proof(Loc _ _ At Mq)as Sh;discriminate Sh.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y7r P=true)by(apply Parent;cbn[Yi6];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y7r P=true)by(apply Parent;cbn[Yi6];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
Qed.

 
Theorem YkdS {F}(s0 entry:state 64 F)parent child:
code s0=Yi ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->
Ya s0(strlit "child")child ->Yali parent child ->
reached Yc0 s0(Seq Yrt Ywg)entry ->
forall a,YzZ parent a ->memory entry a=memory s0 a.
Proof.
intros C Ev Ch Sep R.
assert(M:Y7r(Seq Yrt Ywg)=true)by(vm_compute;reflexivity).
exact(proj1(Yccd s0 entry parent child _ C Ev Ch Sep R M)).
Qed.

 
Lemma Yg4t parent child:w2n child+280<=w2n parent ->YG parent ->Yali parent child.
Proof.
intros Le(_ & Hi & _)i j Ii Ij E;apply(f_equal w2n)in E.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Bi:i<=184)by(cbn in Ii;intuition subst;lia).
assert(Bj:j<=184)by(cbn in Ij;intuition subst;lia).
unfold scratchEnd in Hi;rewrite !Yq in E by lia;lia.
Qed.

Theorem Yas1 {F}(u:state 64 F)parent child:
mapped u ->YD u parent ->Ya u(strlit "child")child ->w2n child+280<=w2n parent ->YG parent ->
forall entry,reached Yc0 u(Seq Yrt Ywg)entry ->
forall a,YzZ parent a ->memory entry a=memory u a.
Proof.
intros M Ev Ch Le Fr entry R.
exact(YkdS u entry parent child(proj1 M)Ev Ch(Yg4t parent child Le Fr)R).
Qed.
End Q3t.

Module QacI.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QO9 Qac.
Import QoB QRm QkT.
Import Qaky.

 
Theorem YgWH {F}(s t:state 64 F)ev rec tail empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yi9 ev rec tail ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybm s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168 /\Yj site m 160=Yj s ev 176 /\
Yl t=Yl last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(YlW s ->YiL site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(Yf3a s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qsy.child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YIp(dec_clock v)vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(YaTX(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(YOX(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa7.Ydg in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YUk(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbN _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(YiL endc m);eapply YbEu;[exact Cv|exact(YaxE s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.

Import Qjz Qf7 QqM QBm QCq QwF QDE Qad Qae QZ Qap QeX Q61 QnQ Qov Qaw Qbl Qr1 QR8 QbS.
 
Lemma YaI9 {F}(s:state 64 F)ev rec hp a:
YAO s ev rec ->YG ev ->Yo s hp ->YdW s ev a ->
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp A.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[left;reflexivity|right;left;reflexivity|right;right].
destruct(Y28 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[lia|].
destruct(YbXy s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Theorem YhJi {F}(s t:state 64 F)ev rec tail empty root stack bs tx msg fence first:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yi9 ev rec tail ->Y7 s ->nested_frames root stack((ev,rec)::tail) ->
YCj s bs tx msg fence first((ev,rec)::tail) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybm s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168 /\Yj site m 160=Yj s ev 176 /\
Yl t=Yl last /\(YlW s ->YiL site m) /\
YCj site bs tx msg fence first((ev,rec)::tail).
Proof.
intros C Ev Empty Arena Geo Ga N(Cs & Full)Run.
destruct(YgWH s t ev rec tail empty C Ev Empty Arena Geo Run)
as(site & last & m & fp & sp & Reach & Rest & Cm & Valid & Sp & Fp & B1 & B2 & G & A1 & A2 & St & Keep & Q).
exists site,last,m,fp,sp;repeat(split;[assumption|]).
destruct Ga as(hp & fp' & sp' & (Hpg & Fpg & Spg) & (HpLo & HpHi & FpLo & FS & SpHi & _)).
rewrite Fp in Fpg;injection Fpg as <-;rewrite Sp in Spg;injection Spg as <-.
destruct Arena as(fp2 & sp2 & Fp2 & Sp2 & Ord2);rewrite Fp in Fp2;injection Fp2 as <-;rewrite Sp in Sp2;injection Sp2 as <-.
assert(Hp:Yo s hp)by exact Hpg.
pose proof(proj1(proj2 Geo))as GapG.
assert(Kc:forall p r,List.In(p,r)((ev,rec)::tail) ->forall a,YdW s p a ->memory site a=memory s a).
{ intros p r I a A;apply Keep.
destruct(YaXP s p r hp(Yev s p r(Full p r I))Hp
ltac:(destruct I as[E|I];[injection E as <- <-;exact((proj1 Geo))|exact(proj2(Ylf _ _ _ _ _ N p r I))])a A)as[Lo|Hi];
[left;lia|right;split;[|]].
- destruct I as[E|I];[injection E as E1 E2;subst p r;lia|pose proof(proj1(Ylf _ _ _ _ _ N p r I));lia].
- intros off In E;subst a.
pose proof((proj1 Geo))as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia).
destruct I as[E|I].
+ injection E as <- <-.
destruct(YaI9 s ev rec hp _(Yev s ev rec(Full ev rec(or_introl eq_refl)))((proj1 Geo))Hp A)as[E|[E|E]];
try(apply(f_equal(@w2n 64))in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia));
cbn in In;rewrite ?Off in E;intuition lia.
+ pose proof(proj1(Ylf _ _ _ _ _ N p r I));rewrite Off in Hi;cbn in In;intuition lia. }
split.
- apply(Y8R s site bs tx msg fence first _ Cs Full(YbN _ _ _ _ Reach)(reached_byte_order _ _ _ _ Reach));[| |exact Kc].
+ intros k In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst k;cbn in In;intuition discriminate|reflexivity].
+ intros a A;apply Keep;left;lia.
- intros p r I;apply(YmX s site p r(Full p r I));[exact(YbN _ _ _ _ Reach)| |exact(Kc p r I)].
intros low(h & H & L);exists h;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact(conj H L)].
Qed.
End QacI.

Module Qbpo.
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
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz QgS.
Import QcS2 QJ Qaa.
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
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY.
Import QcZ Qbh QgS QaF.
Import QbRA QJ Qaa.
Import QbRB QKb.

 
Theorem YkG0 {F} tail(s t:state 64 F)ev reg reservoir spill ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Yf3 64)=Some(ValWord reg) ->
eval s(Yf3 72)=Some(ValWord reservoir) -> eval s(Yf3 192)=Some(ValWord spill) ->
evaluate(YbjJ tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\
globals last=globals t /\memaddrs last=memaddrs t /\be last=be t /\ code u=code t /\
memory u(ev+n2w 64)%w=panSem.Word regular' /\
memory u(ev+n2w 72)%w=panSem.Word reservoir' /\
memory u(ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir /\
w2n regular'+w2n spill'<=w2n reg+w2n spill /\reached(YbjJ tail)s tail u /\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x & last & Init & Body & ->).
change(eval s(Yf3 72)=Some x)in Init;rewrite B in Init;injection Init as <-.
set(entry:=set_var Y6r(ValWord reservoir)s)in *.
assert(Rep:Ya entry Y6r reservoir)by
(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Yf3 192)YaJ7)=
Some(ValWord(if w2n spill <? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Yf3 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaJ7)with(FLOOKUP(locals entry)Y6r);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Yf3 192)YaJ7) (Assign Local Y6r(Yf3 192))panLang.Skip).
assert(At:reached(YbjJ tail)s(Seq test(YbxA tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with |- ?conclusion=>assert(Post:forall(st:state 64 F)v,
FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->
Ya st Y6r v -> w2n v=N.min(w2n reservoir) (w2n spill) ->
eval st(Yf3 64)=Some(ValWord reg) -> eval st(Yf3 72)=Some(ValWord reservoir) ->
eval st(Yf3 192)=Some(ValWord spill) ->
evaluate(YbxA tail,st)=(Some(panSem.Return ret),last) -> evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YgSy _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u & Tail & C & D & Z & Cut & Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YbjJ tail)s tail u)by(eapply Yn;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(YaE0 reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill <? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Yf3 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var Y6r(ValWord spill)entry)spill);try eassumption;try lia.
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local Y6r(Yf3 192),entry)=(None,set_var Y6r(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+ reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+ unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ reflexivity.
Qed.

Theorem YdbN {F} (s t:state 64 F)parent child ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
Ya s(strlit "child")child ->Yali parent child ->
(forall i,List.In i Ycsz ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(YSV,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\
globals t=globals last /\memaddrs t=memaddrs last /\be t=be last /\code u=Yi /\
spendable u parent<=spendable s parent+spendable s child /\
reached(Yh guestFn_incorporate_child_on_success)s YSV u /\
(forall a,YzZ parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YeI7 _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YcLh _ _ _ _ _ G Kid Sep Merge)as(Gl & Merged & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr & cr & P & Ch & Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb & cb & _ & _ & Bank).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(YcsB _ _ _ _ 192 Parent KidMid Add)as(ps & cs & PS & CS & Debt & Other).
destruct(Ybi _ _ _ _ Add)as(_ & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite <-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YkG0 YSV w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)
as(u & last & rr & rb & rs & R & Mem & Gm & Dm & Bm & Cu & Rr & _ & Rs & _ & _ & Credit & Reach & Prefix).
- apply(YeC _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(YeC _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(YeC _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yj in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[symmetry;exact Gm|split;[symmetry;exact Dm|split;[symmetry;exact Bm|split;[congruence|]]]]]].
split;[|split].
+ unfold spendable,Ybh,Yj;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(YaE0 pr cr);pose proof(YaE0 ps cs);lia.
+ rewrite success_merge_site;eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+ intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
* apply Dist;cbn;auto.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End Qbpo.

Module Qbf9.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QzM QgW Qcj QAo Qqk.
Import Qcf Qap QQd QbW.
Import QA6 QakC Q6q QaR QaH Qay QdL QbjD Qah Qa2.
Theorem YagV {F}(s t:state 64 F)bs tx msg fence first owns child floor account storage rv k:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s floor child account storage ->Ybf s child msg ->
YZ s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_rollback_child_access)s=Some k ->
k<=Ybib(memory s)child /\YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
Yva(fun a=>YCM account a \/YCM storage a)(memory s)(memory t) /\
exists hp old fresh,YFq s bs tx msg fence first hp old fresh[account;storage]owns /\
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros M Ch(Low & Roof & _)Access Links(hp & old & fresh & warm & L)Bs Tx Msg Run Work.
pose proof L as(H & Al & Hi & BL & TL & MF & Fst & Limit & BG & TG & B & T & Warm & Gr & ND & Bounds).
destruct(YSu s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & S & A20 & S52 & _ & _ & Sep & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(Ycwl s t child hp account storage rv k M Ch ltac:(lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)A S A20 S52 AR SR Sep Run Work)as(Price & AT & ST & Write).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YgX4 s t bs tx msg fence first hp old fresh account storage owns L Bs Tx Msg Keys Dom Byte Write AT ST)as(Post & Cold).
split;[exact Price|split;[exists hp,old,fresh,[account;storage];exact Post|]].
split;[|split;[exact Write|exists hp,old,fresh;auto]].
refine(proj2(YgXZ s t hp owns _ account storage Gr ND _ _ Dom Byte Write AT ST));
apply in_or_app;right;cbn;auto.
Qed.
End Qbf9.

Module Qsl.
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

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import Q9D.
Import Q3h QXo.
Import QjA Qjz QbS Qaq QhU Qxo.
Import QjT QLZ QTi QDE QbA.
Import QK1 QeX Q6O QnQ Qf7.
Open Scope N_scope.

Import Qac QmP.






 



Import QaiR Q9B Q8r QdL QME QSr QxN QaG QaE Qm5 QaVd Qkr.
 



Import QKd QaL QBm QCq Qjz QbS QwF Qad Qae QZ Qap QY.
 



Import QaxV QbP Qbb4 Q5U QbSO Qah QG Qaa Qab.







 






 



Import QKb Qov.
 



Import Qak QbU QoZ.
 



 



 
Lemma Yk0 {F}(s t:state 64 F)bs tx msg fence first frames:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Ycn s bs tx msg fence first frames ->Ycn t bs tx msg fence first frames.
Proof.
intros Mem G Dom Be(owns & Rt & Res);exists owns;split.
- apply(Yiz s t bs tx msg fence first owns Rt Dom Be);[intros k _;rewrite G;reflexivity|intros a _;rewrite Mem;reflexivity].
- intros p r I b len Seg;apply(Res p r I b len).
destruct Seg as(tab & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
unfold Yj in *;rewrite Mem in T136,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold Yj;auto 10.
Qed.

Import extra.
Import alist.
Import Qnr QaSl QaH Qay QjT QLZ QoZ Q82 QbA QCq.





 



 



Import QaX Q21 Qhz Qav QaB.
 
Lemma Ybqa {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\
memory t=memory u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u.
Proof.
intros At E;destruct(Yacx _ _ _ _ _ _ _ _ _ At E)as(x' & u' & X' & A' & B' & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & ->).
rewrite X in X';injection X' as <-;rewrite B in B';injection B' as <-.
exists x,u;repeat split;assumption.
Qed.

Import QXO Qdf QaVd QdL Qce QR8 Qag Q61.
 



Import Q3t QacI Q8r Q9B Qbl Qr1 QqM.



 



Import Qbpo QbaU QY QyE Qm5 Qbq.
 



Import Qbf9 QX0 QV2 QFK Qqk Qcd Qcj Qpb Qm4 QQd QaA Qa1 Qow QRe QbQ QgW.
 



Import QBk.
 
End Qsl.

Module Qamt.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import Qag QU QQ QY Qhz QcZ Qbq Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qac Qaa Qj3.
Theorem Yb8H {F}(s t:state 64 F)ev empty flag:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,reached Ybm s YOy u /\
evaluate(YOy,u)=(Some(panSem.Return flag),last) /\Yl t=Yl last /\globals u=globals s /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydl _ _ _ _ _(YlT YDS eq_refl)Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(YeEp _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YcOb _ _ _ Guard)|].
unfold YTe in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst Yw8)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
exists u,last;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst Yw8))YOy panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qamt.

Module QWz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qm4 Ql3.
Definition Yjf:list N:=[64;72;144;152;192;216].
Lemma YdAm {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
YG ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Gl Dom Byte Keep((V & C & B & Stack) & Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr Low;apply Keep;intros i I;apply Ypy;try exact Fr;cbn[Yjf List.In]in I;intuition lia.
Qed.
End QWz.

Module Qb21.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qm4 Ql3.
Import QaF QWz.
Lemma YdAn {F}(s t:state 64 F)ev rec a e bs pl rows n bo arr tx log builder msg fence first:
YuS Yjf a e=true ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(panLang.Store a e,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ s ev dst v Safe(proj1(proj1 Live))A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YdAm s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr(proj2(Ybi _ _ _ _ Run))D B);[|exact Live].
intros addr Away;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
End Qb21.

Module Qb22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qm4 Ql3.
Import Qbq QWz QFK Qqk Qae0 QcK Qb1 Qah ProtectedGlobal QiN.
Lemma Yf9G {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yo2,s)=(None,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 3) (Yo2)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YdAm s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[Yjf List.In];auto 8.
Qed.
End Qb22.

Module Qaim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qqs Qv6 Qqk QaB Qm4.
Definition YHU:=match snd(fst Yw8)with Seq _ tail=>tail|_=>panLang.Skip end.
Example reject_refund_shape:YOy=Seq(Yt5 64 "gas")(Seq(Yt5 72 "reservoir")(Seq Yo2 YHU)).
Proof. reflexivity. Qed.
Example reject_push_effect:Yd9(effect_function YcE 2)YHU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yjat {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YOy,s)=(Some(panSem.Return rv),t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(YdAn s u ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YdAn u v ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yf9G v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(Yqa YHU w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YP _ _ _ _ Cond Mv)Fr Iw Push Logic.I).
Qed.
End Qaim.

Module Qaot.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qqs Qv6 Qqk QaB Qm4.
Import Qamt Qaim Qbg Qj3.
Theorem YkFs {F}(s t:state 64 F)ev rec flag bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(Yb8H s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YdAm s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
exact(Yjw last t ev rec bs pl rows n bo arr tx log builder msg fence first End(Yjat u last ev rec flag bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch)).
Qed.
End Qaot.

Module QagM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qm4 Ql3.
Import QaF Qbq QWz QFK Qqk Qae0 QcK Qb1 Qah ProtectedGlobal QiN.
 
Import QoH QBE Qet.
Lemma Ycg4 {F}(s t:state 64 F)ev rec:
YG ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Yik s ev rec ->Yik t ev rec.
Proof.
intros Fr Gl Dom Byte Keep((V & C & B & Stack) & Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(Yio s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydg in Eq;
cbn[Yjf List.In]in I;unfold Ymm in J;change(dimword 64)with 18446744073709551616 in *;intuition lia.
Qed.
Lemma YaMD {F}(s t:state 64 F)ev rec a e:
YuS Yjf a e=true ->YG ev ->Yik s ev rec ->
evaluate(panLang.Store a e,s)=(None,t) ->Yik t ev rec.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ s ev dst v Safe(proj1(proj1 Live))A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Ycg4 s t ev rec Fr(proj2(Ybi _ _ _ _ Run))D B);[|exact Live].
intros addr Away;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
Lemma YdkS {F}(s t:state 64 F)ev rec:
mapped s ->YG ev ->Yik s ev rec ->
evaluate(Yo2,s)=(None,t) ->
Yik t ev rec.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 3) (Yo2)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(Ycg4 s t ev rec Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[Yjf List.In];auto 8.
Qed.
End QagM.

Module Qafx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qqs Qv6 Qqk QaB Qm4.
Import QagM Qaim Qamt Qbg Qj3.
Import QoH QBE Qet.
Lemma YhQr {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Yik s ev rec ->
evaluate(YOy,s)=(Some(panSem.Return rv),t) ->Yik t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(YaMD s u ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YaMD u v ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(YdkS v w ev rec Mv Fr Iv Cond)as Iw.
exact(Yr8 YHU w t ev rec 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr Iw Push Logic.I).
Qed.
Theorem Ya8c {F}(s t:state 64 F)ev rec flag:
mapped s ->YG ev ->Yik s ev rec ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\Yik t ev rec.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(Yb8H s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yik u ev rec).
{ apply(Ycg4 s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
exact(YL1 last t ev rec End(YhQr u last ev rec flag Mu Fr Iu Branch)).
Qed.
End Qafx.

Module QCD.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.
Import finite_map.
Import QN QkZ QJ Qa8 Qbl.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QG2 QjN Qat Qac QcQ QU.
Definition after_started:prog 64:=Seq
(If(Cmp Equal(Var Local(strlit "started")) (panLang.Const(n2w 0)))
(panLang.Call(Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)])panLang.Skip)
(panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:
Ya s(strlit "started")(n2w 1) ->
evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E.
change(word_cmp Equal(n2w 1)(n2w 0:word 64))with false in E.
cbn[ValWord]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_ <=? _)%N in E;congruence.
Qed.

Import QTA QeT QbCw QJw.
Import QoB.
Import Qci QjR Qag.
Import Qab Qap Qm4 Qer QeL Qd6 Qbr Qaa.
Example started_tail_checked:Yd9(effect_function YcE 1)after_started=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi9n {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(Yj9 p)=fst(Yj9(YnY op)) ->
prefix_target Yhe[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(YdN p,s)=(None,pre) /\Yx pre=Yx en /\
reached p s(Yh guestFn_generic_call)en /\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
YlW en /\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(forall ev rec bs pl rows n bo arr tx log builder msg fence first,YG ev ->Yd0 mid ev rec bs pl rows n bo arr tx log builder msg fence first ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros Kind Actual Cut M Run.
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
rewrite Actual in Args;pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec bs pl rows n bo arr tx log builder msg fence first Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(Yjw fin t ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(Yqa after_started post fin ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first started_tail_checked Mp Fr(Yjw mid post ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QCD.

Module QRJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Open Scope N_scope.

Import QaM Qbu.
Local Opaque evaluate.

 
Theorem YCt {F} mark p target:
prefix_target mark[]p=Some target ->
forall root(start s t:state 64 F)tag err,reached root start p s ->
evaluate(p,s)=(Some(Exception tag err),t) ->
evaluate(before_mark mark p,s)=(Some(Exception tag err),t) \/
exists u last,caller_path mark target u p s /\reached root start target u /\
evaluate(target,u)=(Some(Exception tag err),last).
Proof.
induction p;intros Q root start st t tag err Reach E;cbn[prefix_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;right;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u & last & Path & T & Run)].
+ left;unfold set_var,upd_locals in Early;rewrite Early;reflexivity.
+ right;exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(_ && _)%bool in Q;[|discriminate Q].
cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(p1,st))as[[r|]z]eqn:A;[left;exact E|].
pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ _ R E)as[Early|(u & last & Path & T & Run)].
+ left;exact Early.
+ right;exists u,last;split;[eapply after_seq;eassumption|auto].
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ left;exact E. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u & last & Path & Target & Run)].
+ left;rewrite Early;reflexivity.
+ right;exists u,last;split;[eapply after_bind;eassumption|auto].
Qed.
End QRJ.

Module Q4k.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.
Import finite_map.
Import QN QkZ QJ Qa8 Qbl.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QG2 QjN Qat Qac QcQ QU.
Import QCD QTA QeT QbCw QJw.
Import QoB.
Import Qci QjR Qag.
Import Qab Qap Qm4 Qer QeL Qd6 Qbr Qaa.

Import Qeg.

 
Theorem Yafs {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(Yj9 p)=fst(Yj9(YnY op)) ->
prefix_target Yhe[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(YdN p,s)=(None,pre) /\Yx pre=Yx en /\
reached p s(Yh guestFn_generic_call)en /\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
YlW en /\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
Yl post=Yl mid /\mapped post /\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Kind Actual Cut M Run.
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
rewrite Actual in Args;pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|split]]]]].
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.


Import QeV QRJ.
Local Opaque evaluate source_work Yi Yh.
Local Example tail_quiet_c:evm_free Yeu after_started=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yacn {F} op(p:prog 64)(s t:state 64 F)err:
(op=244 \/op=250) ->fst(Yj9 p)=fst(Yj9(YnY op)) ->
prefix_target Yhe[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 p))after_started) ->mapped s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(YdN p,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(YdN p,s)=(None,pre) /\Yx pre=Yx en /\
reached p s(Yh guestFn_generic_call)en /\
YlW en /\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
Yl t=Yl mid.
Proof.
intros Kind Actual Cut M Run.
destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(site & last & Path & Site & Bind)];[left;exact Early|right].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
rewrite Actual in Args;pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Yj9 p))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(Yjh(after_started,_)_ tail_quiet_c _ _ Tail err eq_refl).
exact(proj1(YP _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End Q4k.

Module Qajf.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import Qag QU QQ QY Qhz QcZ Qbq Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qac Qaa Qj3.
Import QeV Qjn.
Local Opaque evaluate Yi.
Lemma YEM {F} p q(s t:state 64 F)err:
code s=Yi ->evm_free Yeu p=true ->
evaluate(Seq p q,s)=(Some(Exception evm_tag err),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(Exception evm_tag err),t).
Proof.
intros C Free E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:A.
- injection E as -> <-;exfalso;exact(Yjh(p,s)C Free _ _ A err eq_refl).
- exists u;auto.
Qed.
Local Example clear_quiet:evm_free Yeu YDS=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ybz9 {F}(s t:state 64 F)ev empty err:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->
exists u last branch,(branch=YOy \/branch=snd Yw8) /\
reached Ybm s branch u /\
evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last /\globals u=globals s /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(Yara true _ _ _ _ _ _ err Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YEM YDS _ x z err Code clear_quiet Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yara true _ _ _ _ _ _ err Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
2:{ destruct(YblD _ _ Guard)as(-> & _).
exists u,last,(snd Yw8);split;[now right|split].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YTe in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst Yw8)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YOy;split;[now left|split].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst Yw8))YOy panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qajf.

Module Qaou.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import QdN Qeg.
Local Opaque evaluate Yi.
Import QoH QBE Qet.
Lemma YhQg {F}(s t:state 64 F)ev rec gas bank val:
code s=Yi ->YG ev ->
Yik s ev rec ->
Yake s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ Yik t ev rec.
Proof.
intros C Fr((Ev & Cur & (empty & Empty) & Stack) & Ix)Args Run.
pose proof Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Floor & Ord & Top).
destruct(YOX s t fp sp val C Sp Fp Ord Run)as(m & V & Low & High & Globals).
destruct(YUk s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region & Above & End & Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with |-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya0,YD;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+ exists empty;rewrite Key by discriminate;exact Empty.
+ apply(YaC0 s t ev Stack).
* intros a(i & In & ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- apply(Yio s t ev);[apply Key;discriminate| |exact Ix].
intros i I;unfold Yj;apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
unfold Ymm in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qaou.

Module QanE.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qvf QzR.
Import Qmj Qid QaF Qa7 QaY QaP.
Import Qn9 Qqs QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7.
Import Qsy QgB QbF QZ QcW QZK QaJ QbRw Qmo Qbh.
Import QaM Qci Qbu QdQ.
Import QBe Qri Ql4 Qdr Qap.
Import QxT Qgg QbA QuE.
Import Qac.
Import QKj QCP QeV QGE Qjn Qks Qajf.
Local Opaque evaluate Yi.
Lemma YjVN {F}(s t:state 64 F)err:
code s=Yi ->Ya s(strlit "kind")(n2w 1) ->
evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->
Yx t=Yx s.
Proof.
intros C Kind Run;rewrite start_child_exn_shape in Run.
destruct(Yara true _ _ _ _ _ _ err Run)as(v & u & [= <-] & B & ->).
lazymatch type of B with evaluate(?q,_) = _ =>change(evaluate(q,YjA s)=(Some(Exception evm_tag err),u))in B end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,(proj1(Ya9K s Kind))in B.
destruct(YIP _ _ _ _ _ B)as[(r & _ & Guard)|(v & Guard & Rest)].
- destruct(Ycoe _ _ _ _ _ _ Guard)as(M & G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
change(code v=code s)in Cv;rewrite C in Cv.
destruct(YEM panLang.Skip _ v u err Cv eq_refl Rest)as(w & Skip & Start).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(YEM Ya89 _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(z & Open & After).
exact(YcHc z u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.

Lemma YcVR {F}(s t:state 64 F)m err:
code s=Yi ->Ya s(strlit "cm")m ->
evaluate(launch_tail,s)=(Some(Exception evm_tag err),t) ->
Yx t=Yx s.
Proof.
intros C Cm E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(Exception evm_tag err),t))in E.
unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
- injection E as -> -> <-.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdaA,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
exact(YjVN entry z err C eq_refl Body).
Qed.
End QanE.

Module Qkv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.

Import QN4 QoK QAC Q8F QGr Qgb.

Import Qk5 QajH Q06 QOF QDE.








Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QhH Qel.

Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ QJ Qac.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import QeJ Qbc QQ QjA Qaq Qt3 Qf7 Qjz QK1 QbS QaS Qad Qb8.

Import QR8 QDb Qku Qgw Qaw Qa1 Qdi Qjf Qfq Qcc Qbh Qia QyZ QcW.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma Ykad {F}(s t:state 64 F)root stack ev rec tail l k:
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y7 s ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YabV s t k \/xinv ev rec tail l t.
Proof.
intros M N Live(hp & fp & sp & (Hp & _) & _ & Hi & _)Run Work.
destruct(Ynt s t k(proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[left;now left|].
destruct(Ypr(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybj(Ya2 s)pc)in *.
pose proof(YlTG en u root stack ev rec tail l hp(w2n b)C Fetch M N Hp Hi Live Call)as Lu.
right;apply(Yhz u t root stack ev rec tail l N(f_equal(@Yx _)End));[|exact Lu].
apply Yzc;[exact(YP _ _ _ _ Call M)|exact(YP _ _ _ _ Run M)].
Qed.




Lemma Yim {F}(s t:state 64 F)ev rec xs:memory t=memory s ->spill_chain s ev rec xs ->spill_chain t ev rec xs.
Proof.
intros Mem C;induction C as[ev rec R|ev rec parent prev kind msg tail K L C IH].
- apply spill_root;unfold Yj in *;rewrite Mem;exact R.
- apply(spill_child t ev rec parent prev kind msg tail K);[|exact IH].
unfold Yiq,Yj in *;rewrite Mem;exact L.
Qed.







Import QbE QcL Qai QG Qaa Qaj QQ QaH.
Import SourceSemantics.
 
End Qkv.

Module Q96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.

Import QN4 QoK QAC Q8F QGr Qgb.

Import Qk5 QajH Q06 QDE.








Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QhH Qel.

Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ QJ Qac.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import Qbc QQ QK1 QaS Qad Qb8.

Import QR8 QDb Qku Qgw Qaw Qa1 Qdi Qjf Qfq Qcc Qbh Qia QyZ QcW.

Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Fixpoint parked_packets {F}(s:state 64 F)(tail:list(word 64*word 64)):Prop:=
match tail with[]=>True |(p,r)::older=>(exists l,YBC s p r l /\Yj s p 88=panSem.Word l) /\Yba8 s p older /\parked_packets s older end.

Lemma YhwJ {F}(s t:state 64 F)root stack p r older:
nested_frames root stack((p,r)::older) ->Ycp s p r ->YxP s older ->Yba8 s p older ->
(forall a,w2n r+104<=w2n a ->memory t a=memory s a) ->Yba8 t p older.
Proof.
intros N Act Tl Sep High tab stride T136 T8 Sb q u b len In Rt a Cw.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(Ylf _ _ _ _ _ N q u In)as(Above & Fq).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i)
by(intros i I;unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(Yev s q u(Tl q u In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i /\Yj t q i=Yj s q i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yef s q b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YaTZ s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb q u b len In Rs a Cw)).
Qed.

Theorem YbvQ {F}(s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->YxP s tail ->parked_packets s tail ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->parked_packets t tail.
Proof.
revert root stack ev rec;induction tail as[|(p,r)older IH];intros root stack ev rec N Tl Pk High;[exact I|].
inversion N as[|root' stack' parent prev tail' child rec' Old Frame Below Gap];subst.
destruct Pk as((l & Pl & L88) & Sep & Rest).
destruct(YaJ _ _ _ Old)as((Fp & Gp & _) & _).
pose proof Fp as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Tl':YxP s older)by(intros q u In;exact(Tl q u(or_intror In))).
assert(Off:forall i,i<=232 ->w2n(p+n2w i)%w=w2n p+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall i,i<=232 ->memory t(p+n2w i)%w=memory s(p+n2w i)%w)by(intros i I;apply High;rewrite Off by lia;lia).
split;[|split].
- exists l;split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite Kp in Bb,Cc by lia;exact(Pl b c Bb Cc)|unfold Yj;rewrite Kp by lia;exact L88].
- apply(YhwJ s t root stack' p r older Old(Tl p r(or_introl eq_refl))Tl' Sep).
intros a A;apply High;lia.
- apply(IH root stack' p r Old Tl' Rest);intros a A;apply High;lia.
Qed.
End Q96.

Module Qxg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.

Import QN4 QoK QAC Q8F QGr Qgb.

Import Qk5 QajH Q06 QDE.








Import QzF.
Import QE6.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qau Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QhH Qel.

Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ QJ Qac.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.

Import Qbc QK1 QaS Qad Qb8.

Import QR8 Qa1 Qdi Qjf Qfq QyZ QcW.

Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.

Import Q96 QDb Qku Qgw Qaw Qcc Qbh Qia QpG QbE QcL Qai QG Qaa Qaj QQ QaH.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yt4 {F}(start s:state 64 F):=YRD start s /\
forall ev rec tail,YaK s ev rec tail ->(exists l,xinv ev rec tail l s) /\parked_packets s tail.

Lemma YdLb {F}(s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->YxP s tail ->memory t=memory s ->parked_packets s tail ->parked_packets t tail.
Proof. intros N Tl Mem Pk;exact(YbvQ s t root stack ev rec tail N Tl Pk(fun a _=>f_equal(fun m=>m a)Mem)). Qed.

Lemma Yj55 {F}(s:state 64 F)tail:parked_packets s tail ->parked_packets(dec_clock s)tail.
Proof. induction tail as[|(p,r)older IH];[auto|intros(A & B & C);exact(conj A(conj B(IH C)))]. Qed.

Lemma YiTO {F}(start s:state 64 F):Yt4 start s ->Yt4 start(dec_clock s).
Proof.
intros(B & X);split;[exact(Ycga start s B)|].
intros ev rec tail(E & R & C);destruct(X ev rec tail(conj E(conj R(Yim(dec_clock s)s ev rec _ eq_refl C))))as(Xl & Pk).
exact(conj Xl(Yj55 s tail Pk)).
Qed.

Theorem YiTz {F}(start s t:state 64 F)k:
mapped s ->Yt4 start s ->Y7 s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
(YabV s t k ->Yt4 start t) ->Yt4 start t.
Proof.
intros M(B & X)Arena Run Work Rest.
pose proof B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & Pk).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Ykad s t root stack ev rec tail l k M Nest Xs Arena Run Work)as[Other|Xt];[exact(Rest Other)|].
destruct(Ybv1 s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(YTB start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
pose proof Xs as(_ & (_ & Tl & _) & _).
assert(Pt:parked_packets t tail).
{ apply(YbvQ s t root stack ev rec tail Nest Tl Pk).
intros a A;apply Keep;split;[right;exact A|].
intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi;lia);lia. }
split.
- exact(Ykac start s t k M B Arena Run Work(fun O=>proj1(Rest O))).
- intros ev' rec' tail'(E & R & C).
pose proof(proj1 Next)as(Et & Ct & _).
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ C)as Eq;injection Eq as <-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.




Import QcY.
 
Theorem Ye2T {F}(start s:state 64 F):
YmQ s ->YRD start s ->
(forall ev rec,YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->exists l,xinv ev rec[]l s) ->
Yt4 start s.
Proof.
intros(p & r & E & R & Tag)B X;split;[exact B|].
intros ev rec tail(E' & R' & C).
rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(Ylb s p r _ C _(spill_root s p r Tag))as Eq;injection Eq as ->.
split;[exact(X p r E R)|exact I].
Qed.
End Qxg.

Module QakS.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall off,off=168 \/off=176 ->w2n(Y8(memory s)ev off)+32<=scratchStart.
Proof.
intros(G & (h & Rows) & A & B).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & _).
assert(Bound:forall r,YaM s hp r ->w2n(Yv r)+88<=w2n hp).
{ intros r((Base & Width & Wide & Rep) & _);exact(proj2(proj2(Ycu s hp _ _ _ _ Rep Base Wide _ _(or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite <-Pa;pose proof(Bound _ Ra)|rewrite <-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import QPe QkT QoB Qac Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Theorem Yi9U input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached Ybm s(Yh guestFn_frame_open)en /\reached QG.entry_call start(Yh guestFn_frame_open)en /\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YG child /\w2n child+280<=w2n ev /\
YOB opened child 168 264 /\YOB opened child 176 272 /\(exists childrec,scratchStart<=w2n childrec /\w2n childrec+104<=w2n child /\Ya0 opened child childrec) /\(Yee opened bs pl rows n bo arr tx log builder rootmsg fence first /\YcZ opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\
exists ready endcall rv,reached Ybm s Qgg.Ymh ready /\Yl ready=Yl opened /\Qgg.YiE ready(strlit "csnap"::Qgg.Yfw) /\evaluate(Qgg.Ymh,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yj ready child 112=panSem.Word cm /\w2n child+280<=w2n cm /\w2n cm+176<=dimword 64 /\(YlW s ->YiL ready cm).
Proof.
intros D start Site Ev(hp & fp & sp & (Hp & Fp & Sp) & Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeD input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty & Empty).
destruct(Ye1Q s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & Keep & Qmsg).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
destruct(YcVN Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:Y8(memory en)msg 152=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;unfold Yj in Addr;rewrite Addr;reflexivity. }
assert(B:Y8(memory en)msg 160=Y8(memory s)ev 176).
{ unfold Y8;rewrite Mem;unfold Yj in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_ & Limit & Floor & _).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbN _ _ _ _ Reach),(YbN _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(exact(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:YpE en)by(exact(YeD input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YTy en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend & Old & _).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child & -> & Fr & End & SeparatedRanges).
destruct(YbKK input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M
ltac:(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)
as(child2 & [= <-] & Active & (H1 & H2) & S1 & S2).
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40) (Ybo en msg 48)Open)as(other & Far & [= <-] & _ & _ & Ptr & _).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Stack & _).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(YsF _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yx _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yj(Yl ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiL(Yl ready)msg);rewrite AF;change(YiL opened msg).
apply(YalH site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbN _ _ _ _ LocalOpen),(YbN _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yx _)AF)as Frozen;change(Yx ready=Yx opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_ & Bound);rewrite(YbD key _(Ybw key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do & _ & By & _).
split.
{ apply(YeHm s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YctK s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yo in H;rewrite Hp in H;injection H as <-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End QakS.

Module Qdqy.
Import QZf.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.

Import QbXA Qwe Qb9H QaNh Qbe QfI Qag Qln Qat Qac Qav QaB Qnr Qay QaH Qbrl Qj7 Qct Qcu QbO QfC QaIk QbJG QbOb.
Import QU.



Import QaEB QbaV Qf7 QR8 Qavb QqM QQ Qa4d QaS QaiR QxN QKd QaL Qjz QZ QY QBm QCq QfB Qad Qae Qap QaE QG Qah Qaf Qab Qlb Qf1 Qax QN QT QlG Qce.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YjwX {F}(s t:state 64 F)ev rec entry cursor rv a:
Ycp s ev rec ->mapped s ->YG ev ->Yo s cursor ->w2n cursor<=w2n Yy ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->w2n ev+280<=w2n a ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl)M Fr Hp Lim E Log Hi Run.
set(P:=fun x=>x=(ev+n2w 88)%w \/x=a).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall x,P x ->w2n x+8<=w2n cursor \/scratchStart<=w2n x)by(intros x[->| ->];right;[rewrite Off by lia|];lia).
assert(OwnP:Yiy s ev P).
{ destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[->| ->]W;[exact(Disj _(or_introl eq_refl)W)|].
destruct W as[(j & J & E2)|(Lo & Hi2)];[|lia].
apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Yq in E2 by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YaMg s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)OwnP E Log Run)as(_ & Keep).
exact(Keep a(or_intror eq_refl)).
Qed.

 
Theorem YizT input ctxt s0 k en t ev rec hp rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->
Ycp en ev rec ->(forall a,YdW en ev a ->scratchStart<=w2n a) ->w2n ev+280<=w2n a ->
evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Ha Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n a)by lia.
destruct(Ybef en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QaEB.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached(Yh guestFn_emit_transfer_log)en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 _ en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QaEB.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QaEB.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:Ycp x ev rec).
{ apply(YmX en x ev rec Pk(Yzc en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as <-;lia.
- intros c A;exact(YaNE input ctxt s0 k en x ProofBatch0082.QaEB.log_site ProofBatch0082.QaEB.log_args c D(proj1 M)Enter(Scr c A)At(conj eq_refl eq_refl)). }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YjwX(set_locals ls(dec_clock x))z ev rec entry h v a Px Mx Fr Ptr(proj2 Bound)Name Log Ha Ex).
exact(YaNE input ctxt s0 k en x ProofBatch0082.QaEB.log_site ProofBatch0082.QaEB.log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.
End Qdqy.

Module QXv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qv5 QdW QacF Qko Qj7 Qap Qaq6 QN5 Qbv Qbe QaV Qag QJ Qao Qaf Qaa QG QN QT Qax Qdc.

Open Scope N_scope.
Local Opaque evaluate.

Import QkG QaW Qc5 QeV Qd7.
Local Definition Ydti(p:prog 64):bool:=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Example emitter_prefix_checked:
forallb(YaE Ydti ProofBatch0081.QkG.YcD4)(functions guestAst)=true /\
reached_prefix_check Ydti ProofBatch0081.QkG.YcD4
(arithmetic_read_only prologue_reads)ProofBatch0081.QkG.YcD7 prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YYA input ctxt initial k en s site a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->
lower<=clock(snd(evaluate(prologue,en))) ->
(forall p u args body ls rt r z,reached prologue en p u ->YJ p(strlit "move_ether")args ->
QJ.entry_call u(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,z) ->Yaf r ->lower<=clock z ->memory z a=memory u a) ->
reached prologue en site s ->(exists args,YJ site(strlit "emit_transfer_log")args) ->
memory s a=memory en a.
Proof.
intros D start Root Time Transfer Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YN _ _ C0 _ _ Root)as C.
assert(Mark:Ydti site=true).
{ destruct Here as(args & H);destruct site;cbn in H|-*;try contradiction;destruct H as[-> _];reflexivity. }
pose proof(emitter_prefix_checked)as(Closed & Prefix).
refine(reached_prefix_sound Ydti ProofBatch0081.QkG.YcD4
(arithmetic_read_only prologue_reads)ProofBatch0081.QkG.YcD7 prologue en
(Yl7 a(memory en a))(Yws a(memory en a))_ _ Closed prologue Prefix
en site s C(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
apply(Yws _ _ u t);[|exact Prior].
exact(Ydf prologue_reads Yaos p Pure u t outcome
(YN _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold ProofBatch0081.QkG.YcD7 in Summary;apply orb_true_iff in Summary as[Pure|Move].
+ pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(YN _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(Yws _ _ u t);[|exact Prior].
exact(Yaos f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+ apply bool_decide_spec in Move;subst f;unfold Yl7 in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Called Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Run in Cut;cbn[snd]in Cut.
exact(eq_trans(Transfer p u args body ls rt outcome t At Called Enter Run Flow ltac:(lia))Prior).
Qed.
End QXv.

Module Qamu.
Import QZf.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.

Import QbXA Qwe Qb9H QaNh Qbe QfI Qag Qln Qat Qac Qav QaB Qnr Qay QaH Qbrl Qj7 Qa4d Qax Qlb Qct Qcu QbO QfC QaIk Qf1 QaS QbJG QbOb.
Import QaEB QbaV Qf7 QR8 Qavb QqM Qjz QBm QCq QQN QaZ2 QQs QaNn QY QwF.
Import QJ Qaa Qah QlK QdW Qv5 QkG Qab Qaf QeV QhN Qcsx QaE QG Qo6 Qcr QaV QQ QZ.
Import Q07 QeX Qdqy Qarc QbK Qr1 Q61 QDE Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.

Definition YdNL {F}(p:state 64 F)ev rec bs tx msg fence first frames(x:state 64 F):=
Ybwo p ev rec x /\YCj x bs tx msg fence first frames.

Lemma Yc5N {F}(x y:state 64 F)bs tx msg fence first frames:
Yx y=Yx x ->mapped x ->mapped y ->be y=be x ->
YCj x bs tx msg fence first frames ->YCj y bs tx msg fence first frames.
Proof.
intros E Mx My B(C & Full).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split.
- apply(Y8R x y bs tx msg fence first frames C Full(Yzc x y Mx My)B);
[intros k _;rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(Yaxc x y p r E Mx My(Full p r I))).
Qed.

 
Theorem YkiL input ctxt s0 k p z rr ev rec bs tx msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YD p ev ->YG ev ->Ycp p ev rec ->
(forall a,YdW p ev a ->scratchStart<=w2n a) ->
(forall a,YdW p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,YdW p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yw2 p a) ->
YCj p bs tx msg fence first frames ->
(forall q r,List.In(q,r)frames ->YG q /\w2n ev+280<=w2n r+104) ->
(forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue p site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
YCj u bs tx msg fence first frames ->YCj t bs tx msg fence first frames) ->
(forall site u args body ls rt,reached prologue p site u ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call u(strlit "emit_transfer_log")args body ls rt ->
Yhq(set_locals ls(dec_clock u))(strlit "vm_system_address") /\YcQA(set_locals ls(dec_clock u))) ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->YdNL p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut EmitF Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(L:=fun x:state 64 HostMemory.HostMemory=>forall y,Yx y=Yx x ->mapped y ->be y=be p ->
YdNL p ev rec bs tx msg fence first frames y).
pose proof(YP _ _ _ _ Run Mp)as Mz.
assert(Bz:be z=be p)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
enough(Lz:L z)by exact(Lz z eq_refl Mz Bz).
apply(Yb7c p z L 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E Lu y Ey My By;exact(Lu y(eq_trans Ey E)My By).
- intros y E My By;split.
+ apply(YaDf p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
+ exact(Yc5N p y bs tx msg fence first frames E Mp My By C0).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My By.
pose proof(Yn _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YN _ _ Cp _ _ At)as Cu.
assert(Bu:be u=be p)by exact(reached_byte_order _ _ _ _ At).
destruct(Pu u eq_refl Mu Bu)as(Qu & Cq).
set(en:=set_locals ls(dec_clock u))in *.
assert(Child:child_run site u body en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YP _ _ _ _ Ex Men)as Mt.
assert(Bt:be t=be u)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ex)))).
assert(Bty:be y=be t)by(rewrite By,Bt,Bu;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaG low(globals u) ->YaG low(globals t))
by(intros low Lw;exact(YWn u t f args body ls rt r low Cu(Y1u f Wr)Enter Lw Ex Fl)).
pose proof Qu as(Pk & Ow & K8 & K232 & K88).
assert(Sub:forall a,YdW u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YdW p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
assert(Cen:YCj en bs tx msg fence first frames)
by exact(Yc5N u en bs tx msg fence first frames eq_refl Mu Men eq_refl Cq).
enough(Qt:YdNL p ev rec bs tx msg fence first frames t).
{ destruct Qt as(Qt & Ct);split;[exact(YaDf p t y ev rec E Mt My Qt)|exact(Yc5N t y bs tx msg fence first frames E Mt My Bty Ct)]. }
destruct(Y1u f Wr)as[->|[->| ->]].
+ split;[|exact(Mut site _ u args body ls rt r t(or_introl eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+ split;[|exact(Mut site _ u args body ls rt r t(or_intror eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 ProofBatch0082.Q07.writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qo6.YZQ HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
* destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(Ya5f input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(Ya5f input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YarB input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
* refine(YarB input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
* refine(YarB input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+ destruct(EmitF site u args body ls rt At Here Enter)as(Sys & Layout).
pose proof(Yrw u _ args body ls rt Cu Enter(proj2(proj2 ProofBatch0082.Q07.writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.Q07.writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(Yjh(_,en)(YN _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yo u hp /\w2n hp<=w2n Yy)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp & H & Hi).
assert(Pen:Ycp en ev rec)by(apply(YmX u en ev rec Pk eq_refl);[intros low Lw;exact Lw|intros;reflexivity]).
assert(Sen:forall a,YdW en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(Y30 u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split.
* split;[|split;[|split;[|split]]].
-- exact(Yeqj input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
-- intros a A;apply Ow;apply(YeOg u t ev rec a Pk);[|exact A].
intros tab T b B;exact(Ydtg input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
-- rewrite(YbqW input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
-- rewrite(YbqW input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
-- rewrite(YbqW input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
* pose proof Cen as((owns & Rt & _) & _).
pose proof Rt as(h2 & _ & _ & _ & H2 & Al2 & Lim2 & _).
apply(YizZ en t h2 _ bs tx msg fence first frames Men Sys H2 Al2 Lim2 Layout Ex Cen(fun q r I=>proj1(Frs q r I))).
intros q r I a A B;pose proof(proj2(Frs q r I))as G.
exact(YizT input ctxt s0 k en t ev rec hp _ a D M Ren Fr EvU H Hi Pen Sen ltac:(lia)Ex).
Qed.

Import QXv Qa4d Qj7 QkG.
 
Theorem YkiM input ctxt s0 k p z rr ev rec bs tx msg fence first frames cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YD p ev ->YG ev ->Ycp p ev rec ->
(forall a,YdW p ev a ->scratchStart<=w2n a) ->
(forall a,YdW p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,YdW p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yw2 p a) ->
YCj p bs tx msg fence first frames ->
(forall q r,List.In(q,r)frames ->YG q /\w2n ev+280<=w2n r+104) ->
(forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue p site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
YCj u bs tx msg fence first frames ->YCj t bs tx msg fence first frames) ->
YgE p ev cut ->scratchStart<=w2n cut ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->YdNL p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut Fresh Low Run Flow.
apply(YkiL input ctxt s0 k p z rr ev rec bs tx msg fence first frames D M Root Act Fr Pk0 Scr Out Move C0 Frs Mut);[|exact Run|exact Flow].
intros site u args body ls rt At Here Enter.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as Cu.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.Q07.writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u)).
assert(Child:child_run site u(Yh guestFn_emit_transfer_log)en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ At Child)as To.
pose proof(Yn _ _ _ _ _ _ Root To)as Ren.
split.
- apply(Yqg _ _ _ _ _ Ren);change(Yhq s0(strlit "vm_system_address")).
exact(YZA _ guestAst _ s0 false ltac:(discriminate)D ProofBatch0082.Qa4d.system_word).
- destruct Fresh as(l & data & Lt & Ld & Le & L88 & L0 & L8 & L16).
assert(Kc:forall a,YdW p ev a ->memory u a=memory p a).
{ intros a Oa.
refine(YYA input ctxt s0 k p u site a 0 D Root(N.le_0_l _)_ At(ex_intro _ args Here)).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move a(or_introl Oa)q w args' b' ls' rt' At' Here' Enter' r' z' E' F'). }
destruct Pk0 as(tab & keys & nodes & ord & cap & size & stride & P136 & _).
assert(O88:YdW p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->YdW p ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact L88|exists i;split;[exact I|reflexivity]]).
apply(Yeqi input ctxt s0 k p en ev cut D(proj1 M)Root To Act Fr);[|exact Low].
exists l,data;split;[exact Lt|split;[exact Ld|split;[exact Le|]]].
unfold Yj in *;change(memory en)with(memory u).
rewrite(Kc _ O88),(Kc _(Ol 0 ltac:(cbn;auto))),(Kc _(Ol 8 ltac:(cbn;auto))),(Kc _(Ol 16 ltac:(cbn;auto))).
split;[exact L88|split;[exact L0|split;[exact L8|exact L16]]].
Qed.
End Qamu.

Module Q9s.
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
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Import Qap.
Import QcW QXi Qkw Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Import Qa2 ProtectedGlobal QXC Q0x Qmc QSA QRS.
Import QIe QJm QwF.
Import Q2M Qyr QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import Parameters.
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
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Import Qap.
Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Import Qa2 ProtectedGlobal QXC Q0x Qmc QSA QRS.
Import QIe QJm QwF.
Import QXZ Qyr.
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
Import QBa QbV QvX.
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
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import QaF QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw QaS QlZ.
Import QXZ Q3i QCq Qyr QwF QZf QbA.

Import Q3C Q1j QXO QLw QSA QBm QxN QKd QaL QfB Qad.

Import QqM Q1k.
Open Scope N_scope.
Local Opaque evaluate.

 

Import Qjz Q1k QqM QBm QCq QJm QwF QxN.

 
Theorem YbG9 input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y7 t ->Ybd t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
forall a,YdW t child a ->
a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n child).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YN _ _ Code _ _ At)|rewrite(YbN _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:YpE s)by(apply(YeD input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(YeD input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent & Ev).
destruct(Yf0o s t parent kind msg ret M Ev Prev Kind Msg Run)
as(child & rec & tab & f & -> & _ & Cur & Gap & Cells & Key & Ext & Pub & Fresh).
destruct(YeuK s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
rewrite(Pub Empty)in L136;injection L136 as <-.
destruct(YeuL s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as <-.
destruct(Fresh Low)as(keys & nodes & ord & Al & An & Order & Fields & Rb).
pose proof(proj1 Cells)as Room.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
exists child,rec;split;[reflexivity|split;[exact Cur|]].
intros a[(t' & T' & Dl)|(l & L & i & I & ->)].
- rewrite(Pub Empty)in T';injection T' as <-.
destruct Dl as[->|[->|[(Hl & Hh)|(nodes' & cap & Cap & N40 & N80 & Hl & Hh)]]];[left;reflexivity|right;left;reflexivity| |].
+ right;right;lia.
+ rewrite(Fields 40 nodes ltac:(cbn;tauto))in N40;injection N40 as <-.
rewrite(Fields 80(n2w 4)ltac:(cbn;tauto))in N80;injection N80 as N80.
rewrite !N.mod_small in N80 by(change(dimword 64)with 18446744073709551616;lia);subst cap.
right;right;lia.
- rewrite G88 in L;injection L as <-;pose proof(w2n_lt child)as Wc.
right;right;rewrite Yq by(destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616 in *;lia).
destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
End Q9s.

Module QadB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQs Q9U Qwc QtL Qap Qeq QkO QdW QhN Qd7 QG Qam QJ Qao Qaf Qaa QY QaL QaV QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Local Example dispatch_declaration:
FLOOKUP Yi(strlit "run_precompile")=
Some([(strlit "idx",One)],(YgL,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YkiI input ctxt initial k en ev rec site s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
reached prologue en site s ->YJ site(strlit "run_precompile")args ->
QJ.entry_call s(strlit "run_precompile")args body ls rt ->
Ypc s ev rec ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let a:=(rec+n2w 16)%w in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
holds(Yij a(panSem.Word(n2w 0)))(memory t).
Proof.
intros Decls Visit At Here Entry(Active & Cur & Tag)Record Floor Gap a Exp Run Flow.
assert(C0:code(set_clock k initial)=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ _ _ Decls). }
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(YN _ _ C0 _ _ Site)as Cs.
pose proof Entry as(vs & Operands & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs dispatch_declaration Lookup)as ->.
assert(Addr:w2n a=w2n rec+16).
{ unfold a;apply YvO.
destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by(rewrite Addr;lia).
assert(Below:w2n a<w2n ev)by(rewrite Addr;lia).
change(memory t a=panSem.Word(n2w 0)).
rewrite(YjcK input ctxt initial k site s args ls rt ev a r t
Decls Site Here Entry Active Record Above(or_introl Below)Exp Run Flow).
exact Tag.
Qed.
End QadB.

Module Qsu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd7 QadB Qaai Qj7 QacF Qwc Qap Qeq Qv5 QdW QkO QtL QeV Qah Qce Ql1 Qdc Qax QJ Qaf Qaa QG Qao Qac QN QT QkD Qacl QkG Qai QdC Qcl QrV Qdd Qko QcY.


Open Scope N_scope.
Local Opaque evaluate.

Local Definition YeaL(xs:list(exp 64)):bool:=
match xs with Var Global x::[_]=>bool_decide(x=strlit "ev")|_=>false end.
Local Definition YebD(p:prog 64):bool:=
match p with
| Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "log_append") && negb(YeaL xs)
| _=>false end.
Local Definition YeTK:=
let fs:=call_closure 5000[] [strlit "frame_prologue"]in fun f=>memb f fs.

Local Example prologue_append_operands:
forallb(YaE YebD YeTK)(functions guestAst)=true /\
excludes_site YebD YeTK prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_preserves_ev:
keeps_key(strlit "ev")Yme prologue=true.
Proof. vm_compute;reflexivity. Qed.

Local Example append_quiet:Yeu(strlit "log_append")=true.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[YeTK].
Local Lemma YeaH {F}(en s:state 64 F)site xs:
code en=Yi ->reached prologue en site s ->YJ site(strlit "log_append")xs ->
exists value,xs=[Var Global(strlit "ev");value].
Proof.
intros Code Visit Called.
pose proof(YaT _ _(proj1 prologue_append_operands)_ _ _ _ Code
(proj2 prologue_append_operands)Visit)as Valid.
assert(Args:YeaL xs=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];
cbn[YebD]in Valid;rewrite(proj2(bool_decide_spec(strlit "log_append"=strlit "log_append"))eq_refl)in Valid;
apply Bool.negb_false_iff;exact Valid. }
destruct xs as[|owner[|value[|extra xs]]];try discriminate Args.
all:destruct owner;cbn[YeaL]in Args;try discriminate Args.
all:destruct v;try discriminate Args.
apply bool_decide_spec in Args;subst;exists value;reflexivity.
Qed.

Definition YkQO {F}(en:state 64 F)ev a:Prop:=
forall site s xs,reached prologue en site s ->YJ site(strlit "log_append")xs ->
YgE s ev a.

Theorem YkT7 input ctxt initial k en ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->Ypc en ev rec ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let a:=(rec+n2w 16)%w in
Yw2 en a ->YkQO en ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
YeTL en ev rec.
Proof.
intros D start Pro Initial Record Floor Gap a Transfer LogLayout Modexp.
assert(StartCode:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YN _ _ StartCode _ _ Pro)as Code.
assert(Above:scratchStart<=w2n a).
{ unfold a;rewrite YvO;[lia|].
destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
intros site f xs Mut Called s body ls rt outcome t At Entry Root Run Flow.
pose proof(YN _ _ Code _ _ At)as Cs.
pose proof(Yn _ _ _ _ _ _ Pro At)as All.
unfold YFt,YbMz in Mut;apply existsb_exists in Mut as(name & Seen & Same).
apply bool_decide_spec in Same;subst f;destruct Seen as[<-|[<-|[<-|[]]]].
- change(memory t a=panSem.Word(n2w 0)).
rewrite(Transfer site s xs body ls rt At Called Entry outcome t Run Flow).
exact(proj2(proj2 Root)).
- change(memory t a=panSem.Word(n2w 0)).
refine(eq_trans(YeAZ input ctxt initial k prologue en site s xs body ls rt a
D Pro At Called Cs Entry Above _ outcome t Run Flow)(proj2(proj2 Root))).
intros p u actual bd als art Visit Append Cu Enter r last Eval Good.
destruct(YcG u last(strlit "log_append")actual bd als art r
Cu append_quiet Enter Eval Good)as(rv & ->).
destruct(YeaH en u p actual Code Visit Append)as(value & ->).
pose proof(proj2(Yam _ _(proj1 active_writer_table)prologue en p u
Code prologue_preserves_ev Visit))as Current.
rewrite(proj1 Initial)in Current.
exact(YiMV u last _ bd als art ev a rv Cu Enter
(ex_intro _(Var Global(strlit "ev"))(ex_intro _ value(conj eq_refl Current)))
Record(LogLayout p u _ Visit Append)Eval).
- exact(YkiI input ctxt initial k en ev rec site s xs body ls rt outcome t
D Pro At Called Entry Root Record Floor Gap Modexp Run Flow).
Qed.







Theorem YeTP input ctxt initial k lower x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
YgE en ev(rec+n2w 16)%w ->
lower<=clock x ->reached QG.entry_call start Ycq x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypc x ev rec ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->YasC r ->lower<=clock fin ->
(forall a,scratchStart<=w2n a ->YdS(w2n a)(globals en) ->Yw2 en a) ->
@modular_division_memory_frame HostMemory.HostMemory(rec+n2w 16)%w ->
Ypc fin ev rec.
Proof.
intros D start Earlier Saved Logs Low Origin Visit Frame Root Record Floor Gap Whole End Time Scopes Modexp.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YN _ _ Code _ _ Visit)as Ce.
destruct(Ybau start x Code Origin)as(saved & Current & Scratch).
rewrite(proj1(proj2 Root))in Current;injection Current as <-.
set(a:=(rec+n2w 16)%w)in *.
assert(Tag:w2n a=w2n rec+16).
{ unfold a;apply YvO.
destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by lia.
assert(SameRoot:Ypc en ev rec)by(change(Ypc(Yl en)ev rec);rewrite Frame;exact Root).
assert(Transfer:forall cell,w2n a<=w2n cell ->Yw2 en cell).
{ intros cell Later.
apply(Scopes cell ltac:(lia)).
change(YdS(w2n cell)(globals(Yl en)));rewrite Frame.
destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Tags:YeTL en ev rec).
{ exact(YkT7 input ctxt initial k en ev rec D Visit SameRoot
Record Floor Gap(Transfer a(N.le_refl _))
(YlBF input ctxt initial k en ev a
D Code Visit Record Logs Above(fun cell Later=>Transfer cell ltac:(lia)))Modexp). }
apply(YaEf fin ev rec),(YkiN en fin ev rec YSQ r Ce).
- exact(proj1(YaEf en ev rec)SameRoot).
- exact(Ykit en ev rec Ce Tags).
- exact Whole.
- exact End.
Qed.
End Qsu.

Module QZ4.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import Qa4d Qch5 QXv QaE QZ Qc5 QtL Qd7 Qsu Qqq Qko QeV Qah.
Import lemmas.

Theorem YbEY input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start prologue p ->YD p ev ->
YG ev ->scratchStart<=w2n floor ->w2n ev<=w2n addr ->
(forall site caller actual,reached prologue p site caller ->YJ site(strlit "emit_transfer_log")actual ->
YgE caller ev floor) ->
reached prologue p q x ->YJ q(strlit "emit_transfer_log")args ->
entry_call x(strlit "emit_transfer_log")args b ls rt ->YnE addr x b ls.
Proof.
intros D start C Root Ev Fr Low Above Live At Here Enter.
pose proof(YN _ _ C _ _ Root)as Cp.
assert(Scratch:scratchStart<=w2n addr)by(destruct Fr as(L & _);lia).
refine(YeAZ input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YN _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcG u t _ _ _ _ _ r Cu Qsu.append_quiet Entry Run Flow)as(value & ->).
destruct(YeTJ p u site xs Cp Visit Called)as(pr & caller & actual & locs & sh & Before & _ & Call & E & Inner).
set(en:=set_locals locs(dec_clock caller))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:YgE en ev floor)by exact(Live pr caller actual Before Call).
destruct(Ydtf input ctxt s0 k en u site xs ev floor D C(Yn _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)
as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
destruct(Qsu.YeaH p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(Ydi u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.Qa4d.decl eq_refl eq_refl)as(w & -> & Read & Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(Ydi u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.Qa4d.decl eq_refl eq_refl)as(log & _ & _ & Log).
apply(YcfH(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
End QZ4.

Module QsB.
Import Qac QbZ.
Import QaV Qj7 Qa3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q41 QZ4 QXv Qv5 QdW Qko Qap QZ QG Qaf QJ Qao Qaa QkG QaE QN QT QQ Qbv.
Open Scope N_scope.

 
Theorem YhaB input ctxt s0 k p z outcome child floor a lower :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst = Some s0 ->
let start := set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child -> YG child -> YgE p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> w2n child <= w2n a ->
evaluate(prologue,p) = (outcome,z) -> Yaf outcome -> lower <= clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->
YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) -> Yaf r -> lower <= clock y ->
forall w,w2n floor < w2n w -> memory y w = memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) -> Yaf r -> lower <= clock y ->
memory y a = memory x a) ->
memory z a = memory p a.
Proof.
intros D start Root Active Record Fresh Low Before High Run Flow Clock Move Precompile.
assert(Code : code start = Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter : forall site x args,reached prologue p site x ->
YJ site(strlit "emit_transfer_log")args -> YgE x child floor).
{ intros site x args At Call.
apply(YtZ p x child floor Record Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;eassumption. }
apply(YgHq p z a lower outcome(YN _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YFt,YbMz in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W | [W | [W | W]]];try discriminate W;
apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a ltac:(lia)).
- exact(YbEY input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.

Import finite_map.
Import QmS Qel QbF Qcw QY QaF QaW Qay.

Lemma Yexd child rec off :
YG child -> w2n rec+104 <= w2n child -> (off=168 \/ off=176) ->
Yen child rec(child+n2w off)%w /\ w2n child <= w2n(child+n2w off)%w.
Proof.
intros(_ & Bound & _)Gap Off.
change scratchEnd with 2965299200 in Bound.
assert(Room : w2n child+280 < dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split; [split | rewrite Yq by lia;lia].
- intros i I Eq;apply(f_equal w2n)in Eq.
cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite !Yq in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QsB.

Module QxG.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh Qap Qj7 Qko QaF QZ QY QaV QbF QaE QQ QG Qaf QJ Qao Qa3 QdW Qac QbZ QN QT Qaa QLw Qs6 QcW.
Open Scope N_scope.

 
Theorem YagO {F} (s t:state 64 F)parent kind msg fp sp ret :
mapped s -> YD s parent -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr") = Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr") = Some(ValWord sp) ->
scratchStart <= w2n fp -> w2n fp <= w2n sp -> w2n sp <= scratchEnd ->
evaluate(Yh guestFn_frame_open,s) = (Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ YD t child /\
FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ YG child /\
w2n rec+104 <= w2n child /\ YgE t child(rec+n2w 103)%w.
Proof.
intros M Ev C K Msg Fp Sp Low Order High Run.
destruct(YbeZ s t parent kind msg ret M Ev C K Msg Run)
as(child & rec & Result & Active & Cur & Gap & _ & Logs & Bounds).
destruct(Yf0n s t fp sp ret(proj1 M)Fp Sp Low Order High Run)
as(other & Result' & Record & _).
rewrite Result in Result';injection Result' as <-.
exists child,rec;refine(conj Result(conj Active(conj Cur(conj Record(conj Gap _))))).
apply(YcnB t child _ Logs).
intros l data List Base. specialize(Bounds l data List Base).
rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.

 
End QxG.

Module Qakj.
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
Import QaUo Qaa QbZ QKw QeG QhH QaUY QdW Qac.
Local Opaque evaluate Yi guestAst.
Import QbSN.
Import Qab QbJE QbOa QbJF QmV QEw.
Import QaV Qaer QhH Qce Qah.
Import QmS Q07 Q06 Qf7 QqM Qjz QR8 QDE QkG QaZ2 QaS Qad Qae QG QaE Qap.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Ymd)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YcRh input ctxt s0 k s t ev rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycp s ev rec ->
(forall a,YdW s ev a ->scratchStart<=w2n a) ->
(forall a,YdW s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
forall a,YdW s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yw2 en a) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
Ycp t ev rec /\(forall a,YdW t ev a ->YdW s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YRV _ _ _(proj1 Ms)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YaDf s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,Yen ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ynl st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
destruct(YIT _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yen ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YP _ _ _ _ B Men)as Mz.
pose proof(YP _ _ _ _ Run Ms)as Mt.
destruct(YeTN input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YD;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,Yo z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yen ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YdW z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(YaMR z ev rec hp a(Yev z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(YmX z t ev rec Pz(Yzc z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y30 z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qakj.

Module QamK.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM QbQ.
Import QPe QkT QoB Qac Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Import QacI QeX Qamu QbS QnQ QcK QoL Qap QiP QgB Qr1 Qbl QR8.
Open Scope N_scope.

 




Import Qf7 Q9s QxG Qko Qmh QqM Q07 Qj7 QaS QOF.
 
Theorem YkkZ input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->YCj s bs tx msgR fence first((ev,rec)::tail) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists entry final out child childrec,
reached QG.entry_call start(Yh guestFn_frame_start)entry /\mapped entry /\Ybd entry /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord childrec) /\
YG child /\w2n childrec+104<=w2n child /\scratchStart<=w2n childrec /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final /\
YCj entry bs tx msgR fence first((ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->YG p /\w2n child+280<=w2n r+104) /\
Ycp entry child childrec /\
(forall a,YdW entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n childrec+104<=w2n a /\w2n a<w2n child)) /\
YgE entry child(childrec+n2w 103)%w /\
exists l,YBC entry child childrec l /\Yj entry child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeD input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty & Empty).
destruct(YhJi s t ev rec tail empty root stack bs tx msgR fence first(proj1 Ms)Ev Empty Ar Geo Ga N Cs Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & _ & Csite).
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
destruct(YcVN Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(Yn _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Map Rsite)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(exact(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:YpE en)by(exact(YeD input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f & top & _ & T & Cl);rewrite Sp in T;injection T as <-;lia).
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child & -> & Fr & End & _).
assert(Bnd:forall p r,List.In(p,r)((ev,rec)::tail) ->YG p /\w2n msg<=w2n r+104 /\w2n child+280<=w2n r+104).
{ intros p r[E|I];[injection E as E1 E2;subst p r;split;[exact(proj1 Geo)|lia]|].
destruct(Ylf _ _ _ _ _ N p r I)as(Hr & Fp2);split;[exact Fp2|lia]. }
assert(Cen:YCj en bs tx msgR fence first((ev,rec)::tail)).
{ apply(Yc5N site en bs tx msgR fence first _ Data Msite Me);[|exact Csite].
rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Rsite);reflexivity. }
pose proof(YiP8 en opened ev(n2w 1)msg hp fp msg _ _ _ _ bs tx msgR fence first _ Me Em P Ord(or_intror(N.le_refl _))Room
(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Ee Cont K M Open Cen
(fun p r I=>conj(proj1(Bnd p r I))(proj1(proj2(Bnd p r I)))))as Copen.
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(MGr:Yx ready=Yx opened)by(unfold Yx;rewrite(f_equal memory AF:memory ready=memory opened),(f_equal globals AF:globals ready=globals opened);reflexivity).
pose proof(Yc5N opened ready bs tx msgR fence first _ MGr Mo Mr(f_equal be AF)Copen)as Cready.
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
pose proof Cready as((owns & Rt & _) & _).
pose proof Rt as(h2 & _ & _ & _ & H2 & _ & Lim2 & _).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(CrB:forall p r,List.In(p,r)((ev,rec)::tail) ->YG p /\w2n cr+104<=w2n r+104).
{ intros p r I;destruct(Bnd p r I)as(F1 & _ & F3);split;[exact F1|lia]. }
destruct(Yhzs QG.entry_call start ready endcall cr rv bs tx msgR fence first h2 _
(Yn _ _ _ _ _ _ Site After)Mr CurR Scalars Resumed Bottom Room2 Cready H2 Lim2
CrB)
as(entry & final & out & Re & Men & Ge & Keep & Body & Fin & Centry).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:Ybd opened)by(pose proof(YsF _ _ _ _(strlit "evm_empty")Em Open)as(e & Ew);exists e;exact Ew).
destruct(YbIB input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1 & r1 & R1 & Cur1 & _ & Full1).
injection R1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(Full1 ltac:(destruct Fr as(_ & Rf & _);lia))as Po.
destruct(YbG9 input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2 & r2 & R2 & Cur2 & Wo).
injection R2 as <-;rewrite Cur in Cur2;injection Cur2 as <-.
destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(Ko:forall a,YdW opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo & _)]];[rewrite Yq by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite Yq by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
exists entry,final,out,child,cr.
split;[exact Re|split;[exact Men|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bottom|split;[exact Body|split;[|split;[exact Centry|split;[|split;[|split;[|split]]]]]]]]]]]]]].
- pose proof(YsF _ _ _ _(strlit "evm_empty")Em Open)as(e & Ew);exists e;rewrite Gentry;exact Ew.
- rewrite Gentry;exact Act.
- rewrite Gentry;exact Cur.
- transitivity(Yx last);[unfold Yx;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
- intros p r I;exact(conj(proj1(Bnd p r I))(proj2(proj2(Bnd p r I)))).
- apply(YmX opened entry child cr Po(Yzc opened entry Mo Men));[intros low Lw;unfold YaG in *;rewrite Gentry;exact Lw|exact Ko].
- intros a A;exact(Wo a(Y30 opened entry child cr a Po Ko A)).
- apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Ydwp en opened ev(n2w 1)msg(ValWord child)Me Em Ee Cont K M Open)as(c4 & r4 & l & R4 & Cur4 & L88 & Pl).
injection R4 as <-;rewrite Cur in Cur4;injection Cur4 as <-.
assert(Fk:forall j,(j=8 \/j=88 \/j=232) ->memory entry(child+n2w j)%w=memory opened(child+n2w j)%w).
{ intros j J;apply Above;rewrite Yq by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;destruct J as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split.
+ intros base cap B8 B232;apply Pl;unfold Yj in *;[rewrite <-(Fk 8 ltac:(auto));exact B8|rewrite <-(Fk 232 ltac:(auto));exact B232].
+ unfold Yj in *;rewrite(Fk 88 ltac:(auto));exact L88.
Qed.

Import Qakj QkG QdW QaV QN QT QJ Qah Qce QaE Qaa QQ Qab Qao Q61 Qr1.
 
Theorem Ykk1 input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->YCj s bs tx msgR fence first((ev,rec)::tail) ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
YdW entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Yw2 en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YG p /\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YCj u bs tx msgR fence first((ev,rec)::tail) ->YCj t' bs tx msgR fence first((ev,rec)::tail)) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(final:state 64 HostMemory.HostMemory)child cr,Yx t=Yx final /\mapped final /\be t=be final /\
FLOOKUP(globals final)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\w2n cr+104<=w2n child /\scratchStart<=w2n cr /\
Ycn final bs tx msgR fence first((child,cr)::(ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->Ycp final p r /\w2n child+280<=w2n r+104) /\Ycp final child cr /\
(forall a,YdW final child a ->scratchStart<=w2n a) /\
exists l,YBC final child cr l /\Yj final child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs MoveC MutC Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(YkkZ input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first D Site Ev Ga Ar Geo N Cs Run)
as(entry & final & out & child & cr & Re & Men & Emp & Ev' & Cur' & Fr & Gap & Bot & Body & Fin & Cen & Frs & Pkc & Wc & Frc & (l & Ple & L88e)).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,YdW entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,YdW entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(Pro:forall en z rr,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
evaluate(prologue,en)=(rr,z) ->Yaf rr ->YCj en bs tx msgR fence first((ev,rec)::tail) ->
YCj z bs tx msgR fence first((ev,rec)::tail)).
{ intros en z rr R SF B F Cr.
assert(Mn:mapped en)by(change(mapped(Yl en));rewrite SF;exact Men).
assert(MG:Yx en=Yx entry)by(unfold Yx;rewrite(f_equal memory SF:memory en=memory entry),(f_equal globals SF:globals en=globals entry);reflexivity).
destruct(Yaxc entry en child cr MG Men Mn Pkc)as(Pn & On).
assert(Act:YD en child)by(unfold YD;rewrite(f_equal globals SF:globals en=globals entry);exact Ev').
assert(Fn:YgE en child(cr+n2w 103)%w)
by(apply(YtZ entry en child _ Fr Frc);intros cell _;exact(f_equal(fun m=>m cell)(f_equal memory SF:memory en=memory entry))).
destruct(YkiM input ctxt s0 k en z rr child cr bs tx msgR fence first _(cr+n2w 103)%w D M(Yn _ _ _ _ _ _ Re R)Act Fr Pn
(fun a A=>ScrE a(On a A))(fun a A=>OutE a(On a A))
(fun a A=>MoveC entry en child a Re R SF Ev' ltac:(destruct A as[O|Rr];[left;exact(On a O)|right;exact Rr]))
Cr Frs(fun site f u args body ls rt r t'=>MutC entry en child site f u args body ls rt r t' Re R SF Ev' Frs)
Fn ltac:(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia)B F)as(_ & Cz).
exact Cz. }
pose proof(YiQq entry final child cr out bs tx msgR fence first _ Men Emp Ev' Cur' Fr Gap Bot Pro Cen Frs Body)as(Cf & Pf2).
destruct(YcRh input ctxt s0 k entry final child cr out D M Re Emp Ev' Cur' Fr Gap Bot Pkc ScrE OutE
(fun en R SF a A=>MoveC entry en child a Re R SF Ev' A)Body)as(Pcf & Ocf & K8 & K232 & K88).
pose proof(YP _ _ _ _ Body Men)as Mf.
exists final,child,cr;split;[exact Fin|split;[exact Mf|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bot|split;[|split;[|split;[exact Pcf|split]]]]]]]]]]].
- rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Site);reflexivity.
- rewrite<-Ev';exact(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body).
- rewrite<-Cur';exact(Yao _ _(proj2 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body).
- exact(YkJ1 final bs tx msgR fence first _ child cr Cf(fun a A=>ScrE a(Ocf a A))).
- intros p r I;exact(conj(Pf2 p r I)(proj2(Frs p r I))).
- intros a A;exact(ScrE a(Ocf a A)).
- exists l;split;[intros base cap B8 B232;apply Ple;unfold Yj in *;[rewrite <-K8;exact B8|rewrite <-K232;exact B232]|unfold Yj in *;rewrite K88;exact L88e].
Qed.
End QamK.

Module Qakk.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QakS QafM QbQ.
Import QPe QkT QoB Qac Qag Qaky Qzh Qeg.
Import Qgf QalE QdO.
Import QacI QeX Qamu QbS QnQ QcK QoL Qap QiP QgB Qr1 Qbl QR8.
Open Scope N_scope.
Import Q9s QxG Qko Qmh QqM Q07 Qj7 QaS.
Import Qakj QkG QdW QaV QN QT QJ Qah Qce QaE Qaa Qab Qao Q61 Qr1.
Import Qsl QamK QzG Qj3 QeX Qf7 QOF QQ Qkw.

 



Import Qca Qbp Qox QaK QiU Qa1 QiT QaC Qgx.
Local Lemma launch_body op:(op=244 \/op=250) ->
exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yaz op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.

 



Import Qbh Qcc.
 
Lemma Ye0p {F}(t:state 64 F)a b tl0 bs tx msg fence first:
Ycn t bs tx msg fence first((a,b)::tl0) ->YaK t a b tl0 ->
forall ev r tl,YaK t ev r tl ->Ycn t bs tx msg fence first((ev,r)::tl).
Proof.
intros C(Ea & Eb & Ca)ev r tl(E & R & Ch).
rewrite Ea in E;injection E as <-;rewrite Eb in R;injection R as <-.
pose proof(Ylb t a b _ Ca _ Ch)as Eq;injection Eq as <-;exact C.
Qed.
End Qakk.

Module Qb9L.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.

Import QR5 QbNw Q6d QcJ.
Import Qmj QbSg QbW3 QJ QaC Qdr QT7.
Import QRe Qet QbQ QUq QahF QbSf Q7k.
Import QQd QdL Qee QaL Qar QgR.
Theorem YgVl {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yn7,s)=(None,t) ->
(forall i,(i=168 \/i=176) ->Yj t ev i=Yj s ev i) /\
(exists hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Fr(Stack & Ix)Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,(i=168 \/i=176) ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->| ->];apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,(i=168 \/i=176) ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->| ->]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
assert(Sep:forall a,w2n a+8<=scratchStart ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|lia]. }
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(Gl & Keep);split;[intros i I;apply Keep;exact(Away i I)|].
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
exists hp,old,fresh,warm;split;[exact L|].
intros a A;apply Keep,Sep;pose proof(proj1 L)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
pose proof(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 L)a A);lia.
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YQ0 s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _).
destruct(YacS s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
split.
* intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yy)with scratchStart in Span;lia|exact(Away i I)].
* exists hp,old,fresh,warm;split;[exact L|].
intros a A;pose proof(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 L)a A)as B.
apply Keep;[left;exact B|apply Sep;change(w2n hp<=scratchStart)in Hi;lia].
+ destruct(YcES _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(YaQ YI Yn7 s)as(k & W).
destruct(YczH s t ev dst cap len k(proj1 M)Ev Len Cap(YQ0 s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_ & Keys & _ & Keep).
split;[intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]|].
exists hp,old,fresh,warm;split;[exact Layout|].
intros a A;apply Keep.
* specialize(Disj a A);unfold YnM in Disj;lia.
* apply(Sep a);[pose proof(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a A);lia|cbn;auto].
Qed.
End Qb9L.
