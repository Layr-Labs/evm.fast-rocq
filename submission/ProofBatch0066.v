From Candidate Require Import ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0045 ProofBatch0037 ProofBatch0042 ProofBatch0021 ProofBatch0064 ProofBatch0059 ProofBatch0011 ProofBatch0043 ProofBatch0027 ProofBatch0049 ProofBatch0041 ProofBatch0033 ProofBatch0050 ProofBatch0065 ProofBatch0022 ProofBatch0063 ProofBatch0055 ProofBatch0047 ProofBatch0054 ProofBatch0056 ProofBatch0052 ProofBatch0038 ProofBatch0058 ProofBatch0051 ProofBatch0046 ProofBatch0018 ProofBatch0031 ProofBatch0017 ProofBatch0020 ProofBatch0014 ProofBatch0053 ProofBatch0062 ProofBatch0061 ProofBatch0060 ProofBatch0009 ProofBatch0057 ProofBatch0019 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module Qaot.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG QH2 QsA QaMN Qyk QS9 Q1H QaKz QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qa7A Qa5 Qala QalK QBS Qae QaKK Q5q QalN QalP Qam2 Qa6G QDV Qlf Qa0L Qfv Qam4 QaFm Qoi Qw0 Qzl QaSl QfD QaU5 QaSh QpC QalX QalW Qal7 QalY QalZ Qalb QaG QaC QfT Qam5 Qam6 Qam3 Qam1 QbJ QjP QA2 Qa0 Qa6I Qa6J Qql Qqo Qab QU Qal8 Qay QIr Qaoq Qaor Qaos Qam7.
Theorem YdxI {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdoA s ->aligned 3 hp ->Y2W s h hp out sec live kinds lo key klen level vp vn node ->live node ->Ya s(strlit "go")(n2w 0) ->evaluate(YdoA,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool&_&_&_&_&K&Kl&Lv&Vp&Vn&N&_).
pose proof Pool as(_&_&_&_&_&_&_&_&Mem&_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
unfold YdoA in Run,At.
destruct(YdV _ _ _ _ _ _ Run)as(vk&u&Ek&Body& ->).
pose proof(Ybe _ _ _(n2w 0)N)as A0;unfold increment in A0.
destruct(YX9 s _ _ vk A0 Ek)as(tag& -> &Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=Yn5(kinds node)).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(T&_);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->Ya s k0 w ->Ya s1 k0 w)by(intros k0 w X W;unfold s1;apply Yat;[congruence|exact W]).
assert(K1:Ya s1(strlit "k")tag)by apply YaS.
destruct(Ya3 _ _ _ _ Body)as(u1&Gd&Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(pose proof K1 as K1';unfold Ya in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(YdoC(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(YMP _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya3 _ _ _ _ Rest1)as(u2&Inv&Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:Y2W s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1&P2&P3&P4&P5&_&_&_&_&_&_&P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(YdoO s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2&Loc2).
assert(W2:forall k0 w,Ya s1 k0 w ->Ya u2 k0 w)by(intros k0 w X;unfold Ya;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:Ya u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:Ya u2(strlit "k")tag)by(apply W2;exact K1).
intros w Small Apart;change(memory u w=memory s w).
assert(Old:memory u2 w=memory s w).
{ destruct(Ybi5 s1 u2 node C(W1(strlit "node")node ltac:(discriminate)N)Inv)as(_&Words).
rewrite Words;destruct(decide _)as[Hit|_];[|reflexivity].
exfalso;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In);pose proof(YoY(kinds node));pose proof(w2n_lt hp);destruct Hit as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
rewrite<-Old.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1)then n2w 1 else n2w 0)))by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0)))by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite Yr8 in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(YdxD start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp w Small Apart).
- cbn in Tag;subst tag;rewrite YnW in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite Yr8 in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(YdxH start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp w Small).
- cbn in Tag;subst tag;rewrite YnW in Disp by exact G1.
rewrite YnW in Disp by exact G2.
pose proof Pre2 as(_&_&_&_&_&_&Kl2&Lv2&_).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold Ydo9 in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+rewrite Yr8 in Disp by exact GL.
exact(YdxF u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp w Apart).
+rewrite YnW in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
apply(f_equal(fun m=>m w)(YdxG u2 u(YP _ _(proj1 M)_ _ AtD)Disp)).
Qed.
Theorem YdxJ {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdoB s ->aligned 3 hp ->Y2W s h hp out sec live kinds lo key klen level vp vn node ->Ya s(strlit "go")(n2w 0) ->evaluate(YdoB,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_&_&_&_&_&_&_&_&_&_&N&Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))by(pose proof N as N';unfold Ya in N';cbn[eval lv];rewrite N';reflexivity).
unfold YdoB in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite Yr8 in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
intros w Low _;exact(YdxE start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run w Low).
- rewrite YnW in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(YdxI start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End Qaot.
Module Qaou.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG QH2 QsA QaMN Qyk QS9 Q1H QaKz QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qa7A Qa5 Qala QalK QBS Qae QaKK Q5q QalN QalP Qam2 Qa6G QDV Qa0L Qfv Qam4 Qoi Qw0 Qzl QaSl QfD QaU5 QpC QalX QalW Qal7 QalY QalZ Qalb QaG QfT Qam5 Qam6 Qam3 Qam1 QbJ QjP QA2 Qa6I Qa6J Qql Qqo Qab QU Qal8 Qay QIr Qam7 QaFm Qd5 Qlf Qh1 Qa6H Qa0 QaC Qbc QaSh Qds.
Import Qam8 Qaot Qou Qac.
Theorem YdxK {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node slot res:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdoS s ->YdoW s h hp out sec live kinds lo key klen level vp vn node slot res ->evaluate(YdoS,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At(Pre&Sl&Rs&Lr&Cur)Run.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
unfold YdoS in Run,At.
destruct(YdV _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(YdV _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(YdV _ _ _ _ _ _ R2)as(v3&u3&E3&R3& ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(YdV _ _ _ _ _ _ R3)as(v4&u4&E4&R4& ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(Ya3 _ _ _ _ R4)as(s5&Ga&Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaFn.assigned_value _ _ _ _ Ga)as(vg&Eg& ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->Ya s k w ->Ya(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]]]. }
assert(Pre5:Y2W(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with Y2W ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in*end.
assert(Go5:Ya s5(strlit "go")(n2w 0))by apply YaS.
destruct(Ya3 _ _ _ _ Rest)as(s6&Ch&Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:YdoD YdoB=true)by(vm_compute;reflexivity).
destruct(YdoF start s5 YdoB hp M B Site AtC(proj1 Pool))as(HAl&_).
destruct(YdoR start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)as(hp' &more&ks&r&P6&Q6&G6&U6&O6&R6&L6&Fr&Kp&Chs).
destruct(Ya3 _ _ _ _ Tail)as(s7&Wp&Rot).
pose proof Pool as(_&_&_&_&_&_&Blk&_).
assert(Par:slot<>n2w 0 ->exists parent,more parent/\YdoU ks parent slot/\r<>parent).
{ intros Nz;destruct Cur as[Z|(par&Ip&Cs&Np)];[contradiction|].
destruct(O6 par Ip)as(Mp&Kq);exists par;split;[exact Mp|split;[unfold YdoU in*;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(YoY(kinds par));lia. }
assert(Sl6:Ya s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:Ya s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(YdoV s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
intros w Small Apart.
assert(Same6:memory s6 w=memory s w)by(exact(YdxJ start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch w Small Apart)).
assert(Same7:memory s7 w=memory s6 w).
{ destruct(classic(memory s7 w=memory s6 w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;destruct(Cells w Ne)as(n&In&L&R);destruct(U6 n In)as[Was|Above];[|lia].
exists n;destruct(O6 n Was)as(_&Eq);rewrite Eq in R;auto. }
lazymatch type of Rot with evaluate(_,_)=(None,?last)=>change(memory last w=memory s w);pose proof(YHK Ybtk ltac:(vm_compute;reflexivity)s7 last None(eq_trans(evaluate_code_invariant _ _ _ _ Wp)(eq_trans(evaluate_code_invariant _ _ _ _ Ch)(YP _ _(proj1 M)_ _ AtC)))Rot)as Eq;rewrite(f_equal(@memory 64 F)Eq:memory last=memory s7),Same7;exact Same6 end.
Qed.
Theorem YdxL {F}(start:state 64 F)h out sec lo key klen vp vn:mapped start ->base_addr start=n2w sourceBase ->forall s t hp live kinds level node slot res,reached QG.entry_call start(While Ye3 Yec)s ->YdoW s h hp out sec live kinds lo key klen level vp vn node slot res ->Ya s(strlit "go")(n2w 1) ->evaluate(While Ye3 Yec,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds level node slot res At Inv Go E w Small Apart.
assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yec,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yec eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite YdoT in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
pose proof(YdxK start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row' w Small Apart)as Same.
destruct(Ydob start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')as[Done|(hp' &more&ks&n' &sl' &lv' &rs' &Inv' &Gr&Go')].
+pose proof Done as(_&_&_&_&_&_&_&_&_&Gz).
assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exact Same.
+assert(Next:reached QG.entry_call start(While Ye3 Yec)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
change(memory u w=memory s w)in Same;rewrite<-Same;apply(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E w).
*destruct Gr as(Rise&_);lia.
*intros(n&In&L&R);destruct Gr as(_&Old&Born);destruct(Born n In)as[Was|Above];[|lia].
apply Apart;exists n;destruct(Old n Was)as(_&Eq);rewrite Eq in R;auto.
Qed.
End Qaou.
Module Qaov.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah.
Import alignment.
Import QC6 QzY QWH QjY QaMG QH2 QsA QaMN Qyk QS9 Q1H QaKz QalV QRR Qaf QaLQ Qa7T QaLR Qaw QVf Qfu QaLS QaKQ Qdq Qa7A Qa5 Qala QalK QBS Qae QaKK Q5q QalN QalP Qam2 Qa6G QDV Qa0L Qfv Qam4 Qoi Qw0 Qzl QaSl QfD QaU5 QpC QalX QalW Qal7 QalY QalZ Qalb QaG QfT Qam5 Qam6 Qam3 Qam1 QbJ QjP QA2 Qa6I Qa6J Qql Qqo Qab QU Qal8 Qay QIr Qam7 QaFm Qd5 Qlf Qh1 Qa6H Qa0 QaC Qbc QaSh Qds.
Import Qam8 Qaou Qal9 Qal7 QaLn QaKy Q0C QPV QZ Qa6S QaY Qfu.
 
Theorem YdxM {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->Y2W s h hp out sec live kinds lo key klen level vp vn node ->evaluate(Yi guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1f,Yb1e in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Ye3 Yec,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfT(While Ye3 Yec)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
assert(Inv:YdoW entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply Yat;[discriminate|apply YaS].
- unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]].
- now left.
- now left. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaS).
destruct(Ydoc start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop)as(hp' &more&ks&r&P&Q&Gr&R&L&_).
destruct(Yl7 u _(Var Local(strlit "result"))r ret R Run)as(-> & ->).
exact(YdxL start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop).
Qed.
Theorem YdxN {F}(start s t:state 64 F)h hp out node sec live kinds key len vp vn region:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yx4 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->Ymn s h hp out node sec live kinds ->FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->YgL s(w2n hp)region live kinds ->YRj region<=w2n key ->aligned 3 key ->YcJe s(w2n hp)live kinds key len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YzV hp h kinds live vp vn ->evaluate(Yx4,s)=(None,t) ->forall w,w2n w<w2n hp ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&SP&PA).
destruct Handle as(_&Sec).
destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")len/\
Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vn).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N&K&Kl&Lv&Vp&Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1&_)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:Y2W entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply YdmE;exact(Ydoe key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
exact(YdxM start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run).
Qed.
End Qaov.
Module Qaow.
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
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QZo QaKx Qzl QaKz QaL0 QRR QaLp QaLn.
Import alignment.
Import Q1H QS9 Q3M QIs Qal9 Qae QBS Qal7 Qal8 QalX Qali QalA.
Theorem YdxO {F}(start st before:state 64 F)h hp bytes:
(forall hashed,40<=2*key_words hashed bytes) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")h ->Yo st hp ->Ya st(strlit "klen")bytes ->child_run setter_body st Y2n before ->exists next,Yo before next/\w2n hp+40<=w2n next/\aligned 3 next.
Proof.
intros Size M B Site Hm Hp Klen Edge.
destruct(YcEc start st M B Site)as(base&n&Ptr&Lim&K&Fit);unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
unfold Ya in K,Klen;rewrite Klen in K;injection K as<-.
destruct(YcDo entry z hp bytes val C Hp Lim En Fit Exec)as(hashed&More& (_&Next&_&_) &_).
exists(Yab hp(n2w(2*key_words hashed bytes)));split;[exact Next|split;[|apply aligned_align]].
specialize(Size hashed).
lia.
Qed.
End Qaow.
Module Qaox.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qal9 Qam0 Qalb Qam8 QamA Qal8 QJ Qaf QG QQ QFB QqT QaX QU QN QT QCh Q1H QaLn Q0C QaKy QaN Qaw QaB QaY QaC QalY Qa6H Qao QrF Qbw QfT Qrr QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qab Qaoo Qip Qae Qaov Qams Qaow QU1 QS9.
Theorem YdxP {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret bytes:
(bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->vp<>n2w 0 ->vn<>n2w 0 ->YzV hp h kinds live vp vn ->Ymn s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)end_)live kinds ->Ya s(strlit "klen")bytes ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next,Yo t next/\aligned 3 next/\w2n hp+40<=w2n next/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros Width M B At H P L Pnz Lnz Val Graph Gap Room Paths Klen Run.
set(region:=OutsideInterval(Ygy out)(w2n h)end_)in*.
assert(Fit:YRj region<=w2n hp).
{ unfold region;cbn[YRj];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcHw _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdxO start s en h hp bytes ltac:(destruct Width as[->| ->];intros[];vm_compute;discriminate||reflexivity)M B At H(proj1 Graph)Klen Edge)as(next0&Ptr0&Room0&AlTop).
pose proof Graph as(_&Hash&_&Above&_).
pose proof(Ydrx start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold Ygy in Above;lia)Edge)as Older.
destruct(YdnO start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
pose proof(proj1 Data)as Ptr1;unfold Yo in Ptr0,Ptr1;rewrite Ptr1 in Ptr0;injection Ptr0 as<-.
assert(Locs:Ya en(strlit "vptr")vp/\Ya en(strlit "vlen")vn).
{ destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFR en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaD p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")vp/\Ya caller(strlit "vlen")vn/\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(YnW _ _ _ _ G)in Step.
destruct(Ydof start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child).
pose proof(YdxN start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as Outside.
destruct(YcHt before endstate h r ret Hret Rret Store)as(Globals&_&Writes).
destruct(Ydx7 caller before None(path_mapped _ _ _ _ M Visit)(ex_intro _ top(conj Ptr1 AlTop))Step Logic.I)as(top2&H2&Al2).
pose proof(proj1 Pool)as PoolHp;unfold Yo in PoolHp;rewrite PoolHp in H2;injection H2 as<-.
exists next;split;[unfold Yo;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=Some(ValWord next));rewrite Globals;exact(proj1 Pool)|split;[exact Al2|split;[lia|]]].
intros w Lo Hi Away Clear;change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite Outside by(first[lia|exact Clear]);exact(Older w Lo Hi).
Qed.
Theorem YdxQ {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->vp<>n2w 0 ->vn<>n2w 0 ->YzV hp h kinds live vp vn ->Ymn s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)end_)live kinds ->Ya s(strlit "klen")(n2w 20) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next,Yo t next/\aligned 3 next/\w2n hp+40<=w2n next/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
exact(YdxP start s t h hp out root sec live kinds vp vn end_ ret(n2w 20)(or_introl eq_refl)).
Qed.
End Qaox.
Module Qaoy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan.
Theorem YdxR {F}(s t:state 64 F)h hp next out root r sec live kinds more ks p ret:Ymn s h hp out root sec live kinds ->Ymn t h next out r sec more ks ->YdoX hp live kinds next more ks ->Ydmd s t hp live kinds more ks ->aligned 3 next ->w2n hp+24<=w2n next ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
(forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory t w=memory s w) ->forall row,YaP s hp row ->Ygy out<=w2n(Yx row) ->
(forall w,YBZ s h hp root sec live kinds w ->YDI hp row w) ->YaP t next row/\forall w,YBZ t h next r sec more ks w ->YDI next row w.
Proof.
intros G End Grow Origin AlEnd Space Run Words row Row Early Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);split.
- apply(Ydil s t hp row next Row(proj1 Grow)D Byte).
intros b n w Seg C;destruct(YduM s hp row b n w(proj1 Row)Seg C)as(Low&High).
assert(Off:~YBZ s h hp root sec live kinds w)by(intro It;exact(Ydx3 hp row w b n(Away w It)Seg C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydx4 s h hp root sec live kinds row b n w);[destruct G as(_&_&_&_&_&_&Blocks&_);exact Blocks|exact Away|exact Seg|exact C]].
- apply(Ydx1 s t h hp next out root r sec live kinds more ks row hp(proj1 Row)ltac:(pose proof G as(_&_&Hroom&Floor&_);unfold Ygy in Floor;change(w2n YG)with 2701132496 in Floor;lia) (N.le_refl _)ltac:(lia)AlEnd End Grow Origin Away).
Qed.
End Qaoy.
Module Qaoz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qal9 Qam0 Qalb Qam8 QamA Qal8 QJ Qaf QG QQ QFB QqT QaX QU QN QT QCh Q1H QaLn Q0C QaKy QaN Qaw QaB QaY QaC QalY Qa6H Qao QrF Qbw QfT Qrr QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qamr Qamp Qch Qams QU1 QS9.
Import lemmas.
Import Qaow Qae Qalc Qali QalA Qal7.
Theorem YdxS {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:Ya s(strlit "klen")(n2w 20) ->Ygy out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")(n2w 0) ->Ya s(strlit "vlen")(n2w 0) ->Ymn s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YgL s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,Ymn t h next out r sec more ks/\
YgL t(w2n next)(OutsideInterval low(w2n h)end_)more ks/\
YdoX hp live kinds next more ks/\w2n hp+40<=w2n next/\Ydmd s t hp live kinds more ks/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory t w=memory s w.
Proof.
intros Klen FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=InheritedOrFresh(w2n hp)(fun x=>YdkB s live kinds(n2w x))).
assert(Origin:YgL s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:YRj region<=w2n hp).
{ unfold region;cbn[YRj];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcHw _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdxO start s en h hp(n2w 20)ltac:(intros[];vm_compute;discriminate||reflexivity)M B At H(proj1 Graph)Klen Edge)as(top0&Top0&Big&Al0).
pose proof Graph as(_&Hash&_&Above&_).
pose proof(Ydrx start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold Ygy in Above;lia)Edge)as Older.
destruct(YdnO start s en h hp out root sec live kinds(n2w 0) (n2w 0)region M B At H Graph(YdrJ hp h kinds live)Origin Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
pose proof(proj1 Data)as Top1;unfold Yo in Top0,Top1;rewrite Top1 in Top0;injection Top0 as<-.
assert(Locs:Ya en(strlit "vptr")(n2w 0) /\Ya en(strlit "vlen")(n2w 0)).
{ destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFR en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaD p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")(n2w 0) /\Ya caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Yr8 _ _ _ _ G)in Step.
destruct(Ydrw start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia)Fresh Al Buf Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child&Outside).
assert(Zone:YgL before(w2n next)(OutsideInterval low(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Newer].
- rewrite n2w_w2n in Was;destruct Was as(oldnode&oldkey&oldlen&WA&WK&WP&WL&WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply YdmE;cbn[YRj];destruct Graph as(_&_&_&Low&_);lia. }
destruct(Ydoh before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool Zone Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ split;[lia|]. split.
2:{ intros w Lo Hi Away Clear;destruct(YcHt before endstate h r ret Hret Rret Store)as(_&_&Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite(Outside w ltac:(lia)Clear);exact(Older w Lo Hi). }
destruct Pool as(_&_&_&_&_&Apart&Blocks&_).
destruct(YcHt before endstate h r ret Hret Rret Store)as(_&_&Writes).
assert(Change:YvQ(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:Yin(cells(YNl h next ks more))(fun a=>a=h)).
{ intros a(n&In&Lower&Upper) ->;destruct(Apart n In);lia. }
pose proof(YdmR before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n&k&l&In&K&Pk&Ln&Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right]. }
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End Qaoz.
Module Qap0.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcn QbL Qfl QfE Qco Qax QaS QQ QJ QU QN QT Qamu Qam.
Open Scope N_scope.
Local Abbreviation setter:=(Yi guestFn_mpt_set).
Local Example marked_setter:YjY[]setter=true/\Yhm setter=true/\excludes_site Yl1 Ymb setter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdxT {F}(s t:state 64 F)args body ls rt ret low:code s=Yh ->YaJ low(globals s) ->QJ.entry_call s(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init(vs&_&Lookup&_)Run.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C ProofBatch0064.Qamu.setter_decl Lookup)as ->.
destruct marked_setter as(K&Pure&No).
exact(Yhw setter(set_locals ls(dec_clock s))t low ret C K Pure No Init Run).
Qed.
End Qap0.
Module Qap1.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QQ Qap0 QGO QbL Qcs Qi3 QaM Qco Qao QJ Qaf QG QU QN QT QqT.
Open Scope N_scope.
Theorem YdxU {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->Ygg t.
Proof.
intros M B At Run;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(eq_trans(YO1 _ _ _ _ At)B)as Bs.
pose proof(YcEb start s setter_body M B eq_refl At)as Init.
destruct Qap0.marked_setter as(Marks&Pure&_).
assert(Rel:YUe setter_body s 0).
{ apply(Yb2I setter_body s C Marks);intros lower Old key sh tail st Visit Low.
exact(YbL3 setter_body s lower C Bs Old Init Pure _ st Visit eq_refl Low). }
exact(Ywf setter_body s 0 C Bs Rel(setter_body,s)(reached_root _ _)Pure _ t Run Logic.I(N.le_0_l _)Init).
Qed.
End Qap1.
Module Qap2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch.
Theorem YdxV {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YzV hp h kinds live vp vn)) ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,Ymn t h next out r sec more ks/\
YgL t(w2n next)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))more ks/\
YdoX hp live kinds next more ks/\Ydmd s t hp live kinds more ks/\
(forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory t w=memory s w) /\
forall row,YaP s hp row ->Ygy out<=w2n(Yx row) ->
(forall w,YBZ s h hp root sec live kinds w ->YDI hp row w) ->YaP t next row/\forall w,YBZ t h next r sec more ks w ->YDI next row w.
Proof.
intros M B Sites At H P L K Cases G Paths Run;pose proof G as(Hp&_&Room&Floor&_).
assert(Answer:exists next r more ks,Ymn t h next out r sec more ks/\
YgL t(w2n next)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))more ks/\
YdoX hp live kinds next more ks/\w2n hp+40<=w2n next/\Ydmd s t hp live kinds more ks/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory t w=memory s w).
{ destruct Cases as[(-> & ->)|(PN&LN&Val)].
- exact(YdxS start s t h hp out root sec live kinds(w2n h+16)ret _ K(N.le_refl _)ltac:(lia)M B Sites At H P L G ltac:(lia)Room Paths Run).
- destruct(Ydx2 start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin).
destruct(YdxQ start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths K Run)as(top&Ht&Al&Size&Words).
pose proof(proj1 End)as Final;unfold Yo in Ht,Final;rewrite Final in Ht;injection Ht as<-.
exists next,r,more,ks;exact(conj End(conj Zone(conj Grow(conj Size(conj Origin Words))))). }
destruct Answer as(next&r&more&ks&End&Zone&Grow&Size&Origin&Words).
destruct(YdxU start s t ret M B At Run)as(top&Ht&_&_&Al).
pose proof(proj1 End)as Final;unfold Yo in Final;rewrite Final in Ht;injection Ht as<-.
exists next,r,more,ks;split;[exact End|split;[exact Zone|split;[exact Grow|split;[exact Origin|split;[exact Words|]]]]].
exact(YdxR s t h hp next out root r sec live kinds more ks setter_body ret G End Grow Origin Al ltac:(lia)Run Words).
Qed.
End Qap2.
Module Qap3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qal8 Qaoe Qaof Qaod Qaog Qani Qale QalI Qao7 QdD Qan Qjg QanA Qalz Qalb QRR Qal9 QanH QaoV Qcp QCh.
Local Opaque evaluate Yh.
Theorem YdxW {F}(s t last:state 64 F)cache h hp out root sec row live kinds region key a als art val xs body ls rt ret:code s=Yh ->w2n hp<=w2n Yz ->aligned 3 hp ->Yx row=cache ->Yau row=20 ->YaP s hp row ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->
(forall w,YBZ s h hp root sec live kinds w ->YDI hp row w) ->w2n out+32<=w2n cache ->QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->QJ.entry_call bound(strlit "encode_account")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->val=ValWord hp/\YaP last(Yab hp(n2w 128))row/\
Ymn last h(Yab hp(n2w 128))out root sec live kinds/\YgL last(w2n(Yab hp(n2w 128)))region live kinds/\
(forall w,YBZ last h(Yab hp(n2w 128))root sec live kinds w ->YDI(Yab hp(n2w 128))row w) /\
exists bytes,1<=bytes<=110/\ret=ValWord(n2w bytes) /\YzV(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Addr Size Row G Paths Apart Early Alloc Run bound Arg Enter Enc.
destruct(YdmT s t last h hp out root sec live kinds key a als art val xs body ls rt ret region
C Lim Al G Paths Alloc Run Arg Enter Enc)as(Ptr&Graph&Zone&Payload).
destruct(Ydl s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.Qale.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdU(set_locals als(dec_clock s))t _ val C Narg Run)as(old&Hp&Grow&_&V&Mem&Glob).
rewrite Ptr in V;injection V as<-.
assert(Cb:code bound=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydl bound _ xs body ls rt _ _ _ 4%nat _ _ Cb Enter ProofBatch0064.Qale.account_decl eq_refl Arg)as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (key,val))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[rewrite Ptr in Ev;injection Ev as<-|contradiction].
assert(Hash:FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord out)).
{ unfold bound;cbn[set_var set_locals globals];rewrite Glob,FLOOKUP_UPDATE;exact(proj1(proj2 G)). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n Yz+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(Ydl6(set_locals ls(dec_clock bound))last hp ret Cb Dst Room
ltac:(intros ptr Found;change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr))in Found;rewrite Hash in Found;injection Found as<-;pose proof(w2n_lt cache);lia)Enc)as(buf&Buf&_&Words).
change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord buf))in Buf;rewrite Hash in Buf;injection Buf as<-.
assert(Old:forall w,w2n out+32<=w2n w ->w2n w+8<=w2n hp ->memory last w=memory s w).
{ intros w L R;rewrite Words by(first[left;lia|right;lia]);exact(f_equal(fun m=>m w)Mem). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Enc)as(D2&_&Byte2&_).
pose proof(Grow Lim)as Rise.
split;[exact Ptr|split;[|split;[exact Graph|split;[exact Zone|split;[|exact Payload]]]]].
- apply(Ydil s last hp row(Yab hp(n2w 128))Row ltac:(lia) (eq_trans D2 D)(eq_trans Byte2 Byte)).
intros b n w Seg Cell;destruct(YduM s hp row b n w(proj1 Row)Seg Cell);apply Old;rewrite ?Addr in*;lia.
- intros w In;apply(Ydwo hp(Yab hp(n2w 128))row w ltac:(lia)),Apart.
pose proof G as(_&_&_&_&_&_&Blocks&_).
refine(Ydwn s last h hp _ root sec live kinds Blocks _ w In).
intros x Cell;destruct(Ydwq s h hp out root sec live kinds x G Al(or_introl Cell));apply Old;unfold Ygy in*;lia.
Qed.
End Qap3.
Module Qap4.
Import QCh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoY Qaob QamX QamT Qu7 QaoM Qan QdD QbE Qai Qalz Qalb QRR Qal9 QanH QaoV Qani Qakm Qam Qaoc.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition YS8 {F}(s:state 64 F)cache roots(upper:word 64)h out sec:Prop:=exists hp r peer root live kinds,Yx r=cache/\Yx peer=roots/\Yau r=20/\Yau peer=20/\Yaw(YZ peer)r/\
YaP s hp r/\YaP s hp peer/\Ymn s h hp out root sec live kinds/\
YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
w2n upper<=w2n h/\(forall n,live n ->w2n upper<=w2n n) /\
forall w,YBZ s h hp root sec live kinds w ->YDI hp r w/\YDI hp peer w.
Theorem YdxX {F}(start en s t:state 64 F)cache roots(upper:word 64)protect site args pc ls rt ret ws hp lo hi:w2n upper<=w2n cache ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en hp ->w2n hp<=w2n Yz ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->Yp4 en ws hi s ->YzO cache roots protect s ->reached replay en site s ->YN site(strlit "mpt_from_witness")args ->QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists h out,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YS8 t cache roots upper h out(n2w 1).
Proof.
intros U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval(fence&row&peer&Ptr&Bound&A&D&Z&Sz&Row&Peer&Apart&_)At Here Enter Run.
destruct(Ydwk start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)as(h&out&root&live&kinds&Value&Hash&Graph&Paths&Nodes&Rows).
assert(Low:w2n upper<=w2n fence).
{ rewrite<-A in U;destruct(proj1 Row)as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);lia. }
destruct(Ydwj start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)as(h2&scratch&rr&ll&ks&V&_&_&_&Rise&_).
rewrite Value in V;injection V as<-.
destruct(Rows row Row)as(New&Away);destruct(Rows peer Peer)as(Next&Fresh).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yab h(n2w 16)),row,peer,root,live,kinds;split;[exact A|];split;[exact D|];split;[exact Z|];split;[exact Sz|];split;[exact Apart|];split;[exact New|split;[exact Next|split;[exact Graph|split;[exact Paths|split;[lia|split;[intros n In;specialize(Nodes n In);lia|auto]]]]]].
Qed.
End Qap4.
Module Qap5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qal8 Qaoe Qaof Qaod Qaog Qani Qale QalI Qao7 QdD Qan Qjg QanA Qalz Qalb QRR Qal9 QanH QaoV Qcp QCh.
Local Opaque evaluate Yh.
Import Qap3 Qap4.
Definition YdxY {F}(s:state 64 F)cache roots(upper:word 64)h out sec hp r peer root live kinds:Prop:=Yx r=cache/\Yx peer=roots/\Yau r=20/\Yau peer=20/\Yaw(YZ peer)r/\
YaP s hp r/\YaP s hp peer/\Ymn s h hp out root sec live kinds/\
YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
w2n upper<=w2n h/\(forall n,live n ->w2n upper<=w2n n) /\
forall w,YBZ s h hp root sec live kinds w ->YDI hp r w/\YDI hp peer w.
Theorem YdxZ {F}(s t last:state 64 F)cache roots upper h hp out root sec row peer live kinds key a als art val xs body ls rt ret:code s=Yh ->w2n hp<=w2n Yz ->aligned 3 hp ->Yx row=cache ->Yx peer=roots ->Yau row=20 ->Yau peer=20 ->Yaw(YZ peer)row ->YaP s hp row ->YaP s hp peer ->w2n(upper:word 64)<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->
(forall w,YBZ s h hp root sec live kinds w ->YDI hp row w/\YDI hp peer w) ->w2n out+32<=w2n cache ->w2n out+32<=w2n roots ->QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->QJ.entry_call bound(strlit "encode_account")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->val=ValWord hp/\YdxY last cache roots upper h out sec(Yab hp(n2w 128))row peer root live kinds/\
exists bytes,1<=bytes<=110/\ret=ValWord(n2w bytes) /\YzV(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al A B Z Sz AD R Q Base Nodes G Paths Apart Cmin Rmin Alloc Run bound Arg Enter Enc.
destruct(YdxW s t last cache h hp out root sec row live kinds _ key a als art val xs body ls rt ret C Lim Al A Z R G Paths(fun w In=>proj1(Apart w In))Cmin Alloc Run Arg Enter Enc)as(Ptr&New&Graph&Zone&Sep&Payload).
destruct(YdxW s t last roots h hp out root sec peer live kinds _ key a als art val xs body ls rt ret C Lim Al B Sz Q G Paths(fun w In=>proj2(Apart w In))Rmin Alloc Run Arg Enter Enc)as(_&Updated&_&_&Away&_).
split;[exact Ptr|split;[|exact Payload]].
unfold YdxY;split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Updated|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;exact(conj(Sep w In)(Away w In)).
Qed.
End Qap5.
Module Qap6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch Qap2 Qap5 Qap4.
Theorem Ydxa {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YzV hp h kinds live vp vn)) ->Ygy out<=w2n cache ->Ygy out<=w2n roots ->YdxY s cache roots upper h out sec hp row peer root live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->YS8 t cache roots upper h out sec/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart)Run.
destruct(YdxV start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin&Words&Fr).
destruct(Fr row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In)))as(New&Left).
destruct(Fr peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In)))as(Peer&Right).
pose proof G as(_&_&Room&_).
split.
- exists next,row,peer,r,more,ks;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact End|split;[exact Zone|split;[exact Base|split;[|intros w In;exact(conj(Left w In)(Right w In))]]]]]]]]]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia].
Qed.
End Qap6.
Module Qap7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QamF QamG Qaoh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition marker(p:prog 64):=match p with|Seq(Assign Local i(Const n)) (Seq(While _(DecCall k _ _ _ _))_)=>bool_decide(k=strlit "s2")
|_=>false end.
Local Definition make(p:prog 64):=match p with|DecCall key One f _ _=>bool_decide(key=strlit "state_mpt") &&bool_decide(f=strlit "mpt_from_witness")|_=>false end.
Local Definition parent(p:prog 64):=match p with|Seq l r|If _ l r=>negb(marker l||marker r)
|While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(marker b)
|DecCall _ _ _ _ b=>negb(marker b)||make p|_=>true end.
Local Example parents_checked:marker account_tail=true/\ marker replay=false/\forallb parent(subs replay)=true/\
List.filter make(subs replay)=[Y4M].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydxb {F}(en caller:state 64 F):lreach replay en account_tail caller ->exists s,lreach replay en Y4M s/\lchild Y4M s account_tail caller.
Proof.
intros Path;remember account_tail as target eqn:T in Path.
destruct parents_checked as(M&Root&Check&Unique).
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
exists s;assert(Good:make p=true).
{ pose proof(proj1(forallb_forall _ _)Check p(lreach_sub _ _ _ _ Prior))as E.
remember account_tail as tgt eqn:Target in Edge;assert(H:marker tgt=true)by congruence.
destruct Edge;cbn[parent]in E;try rewrite H in E;try discriminate;try congruence.
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];congruence].
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];destruct(negb _)in H;congruence].
cbn[negb orb]in E;exact E. }
assert(In:List.In p(List.filter make(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact Good]).
rewrite Unique in In;destruct In as[<-|[]];auto.
Qed.
End Qap7.
Module Qap8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qap7 QamF Qap4 QanK Qal9 Qad Qalb QCh QanH QaoV Qcp Qas Qac Qan QdD QbE Qai Qu7 Qaky Qae QJ Qaf SiteTracker QQ QG QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qap4.
Lemma Ydxc {F}(s t:state 64 F)cache roots upper h out sec:Yl t=Yl s ->YS8 s cache roots upper h out sec ->YS8 t cache roots upper h out sec.
Proof.
intros Frame(hp&row&peer&root&live&kinds&A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart).
exists hp,row,peer,root,live,kinds;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(Yib s t hp row Frame R)|split;[exact(Yib s t hp peer Frame Q)|]]]]]]].
change(Ymn(Yl t)h hp out root sec live kinds/\YgL(Yl t)(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
w2n upper<=w2n h/\(forall n,live n ->w2n upper<=w2n n) /\forall w,YBZ(Yl t)h hp root sec live kinds w ->YDI hp row w/\YDI hp peer w).
rewrite Frame;exact(conj G(conj Paths(conj Base(conj Nodes Apart)))).
Qed.
Theorem Ydxd {F}(start en s:state 64 F)cache roots upper ws lo hi protect:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yz ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en account_tail s ->
(forall caller,lreach replay en Y4M caller ->clock s<clock caller ->Yp4 en ws hi caller/\YzO cache roots protect caller) ->exists h out,Ya s(strlit "state_mpt")h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\YS8 s cache roots upper h out(n2w 1).
Proof.
intros M B P S Outer U Floor Space H Lim Fit Hi Ws Layout Visit Hist.
destruct(Ydxb en s Visit)as(caller&Earlier&Edge).
let args:=eval vm_compute in(match Y4M with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;inversion Edge;subst;match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>assert(Time:clock t<clock caller)by(destruct Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_locals]in*;lia);destruct(Hist caller Earlier Time)as(Reg&Pair);destruct(YdxX start en caller t cache roots upper protect Y4M args pc ls rt ret ws cache lo hi
U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair(Yac _ _ _ _ Earlier)(conj eq_refl eq_refl)Enter Run)as(h&out& -> &Hash&Own)end.
exists h,out;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Hash|apply(Ydxc u);[reflexivity|exact Own]]].
Qed.
End Qap8.
Module Qap9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch Qap2 Qap5 Qap4 Qap6 QamC Qnq Qap8.
Theorem Ydxe {F}(start caller last:state 64 F)args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e/\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e/\eval caller e=Some(ValWord vn)) ->Ya caller(strlit "state_mpt")h ->
((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YzV hp h kinds live vp vn)) ->Ygy out<=w2n cache ->Ygy out<=w2n roots ->YdxY caller cache roots upper h out sec hp row peer root live kinds ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->YS8 last cache roots upper h out sec/\forall w,Ygy out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2(ep&Arg3&E3) (el&Arg4&E4)H Cases Cmin Rmin Contents Enter Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydl caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg0)as(handle& -> &Handle&Hm).
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg2)as(len&_&Size&K).
destruct(Ydl caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg3)as(ptr&_&Ptr&P).
destruct(Ydl caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg4)as(value&_&Len&L).
change(Ya caller(strlit "state_mpt")handle)in Handle;unfold Ya in Handle,H;rewrite H in Handle;injection Handle as<-.
injection Size as<-;rewrite E3 in Ptr;injection Ptr as<-;rewrite E4 in Len;injection Len as<-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart).
assert(Input:YdxY st cache roots upper h out sec hp row peer root live kinds).
{ unfold YdxY;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(Yib caller st hp row eq_refl R)|split;[exact(Yib caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(Ydxa start st last h hp out root sec live kinds vp vn ret cache roots upper row peer M B Sites(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter))Hm P L K Cases Cmin Rmin Input Run).
Qed.
End Qap9.
Module QapA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch Qap2 Qap5 Qap4 Qap6 QamC Qnq Qap8 Qap9 QamF Qhv.
Theorem Ydxf {F}(start caller last:state 64 F)cache roots upper h out sec:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start Ydou caller ->Ya caller(strlit "state_mpt")h ->Ygy out<=w2n cache ->Ygy out<=w2n roots ->YS8 caller cache roots upper h out sec ->evaluate(Ydou,caller)=(None,last) ->YS8 last cache roots upper h out sec/\forall w,Ygy out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At H C R(hp&row&peer&root&live&kinds&Contents)Run.
destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&fin&Enter&Exec& ->).
set(args:=[Var Local(strlit "state_mpt");Var Local(strlit "addr3");Const(n2w 20);Const(n2w 0);Const(n2w 0)]:list(exp 64)).
destruct(Ydxe start caller fin args pc ls rt ret(Some(None,None))h hp out root sec live kinds(n2w 0)(n2w 0)cache roots upper row peer M B Sites At eq_refl eq_refl(ex_intro _(Const(n2w 0)) (conj eq_refl eq_refl)) (ex_intro _(Const(n2w 0)) (conj eq_refl eq_refl))H(or_introl(conj eq_refl eq_refl))C R Contents Enter Exec)as(Graph&Words).
split;[apply(Ydxc fin);[reflexivity|exact Graph]|exact Words].
Qed.
End QapA.
Module QapB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamc QamG QamF QamE Qalh Qalf Qamq Qae QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu Qch Qhv Qtl Qamv Qamw Qfv QPV Qam QaVI Qac.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qamx QapA Qap8 Qap4 Qan QdD QanN.
Theorem Ydxg {F}(start en s:state 64 F)cache roots upper h out sec:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->Ygy out<=w2n cache ->Ygy out<=w2n roots ->Qamw.optional_account_frame account_tail s(fun st=>YS8 st cache roots upper h out sec) ->
(forall p,p<>YXo ->ProofBatch0064.QamF.Ydow p=true ->YRc account_tail s(fun st=>YS8 st cache roots upper h out sec)p) /\
(forall key sh args tail(st u:state 64 F),lreach account_tail s(DecCall key sh(strlit "ws_get_account_optional")args tail)st ->lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)st tail u ->YS8 st cache roots upper h out sec ->YS8 u cache roots upper h out sec).
Proof.
intros M B Sites Outer Visit H Floor FloorR Optional.
assert(Code:code s=Yh)by exact(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)Visit).
split.
- intros p Different Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.QamF.Ydow(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite ProofBatch0065.Qamx.writers in In;destruct In as[<-|[<-|[<-|[]]]].
+contradiction.
+assert(Handle:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj2 ProofBatch0064.QamF.account_checked)At);exact H).
exact(proj1(Ydxf start caller t cache roots upper h out sec M B Sites(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Visit At)))Handle Floor FloorR Own Run)).
+destruct(Yrh _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
pose proof(Yc2 _ _ _ _ Code At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C ProofBatch0065.Qamx.cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(Yi guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(Yac _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply YET;exact Run]]]. }
apply(Ydxc z);[reflexivity|].
apply(Yds6(set_locals ls(dec_clock caller))z val(fun st=>YS8 st cache roots upper h out sec)C).
*intros a b Eq;exact(Ydxc a b cache roots upper h out sec Eq).
*intros a b v Reach;exact(Optional a b v(Yn _ _ _ _ _ _ R Reach)).
*exact(Ydxc caller(set_locals ls(dec_clock caller))cache roots upper h out sec eq_refl Own).
*exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(Yc2 _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&_&Lookup&_)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qamw.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt|- _=>pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)
(bound_run key(shape_of val)_ args tail caller _ ls rt Enter))as Inner end.
apply(Ydxc u0);[reflexivity|].
exact(Optional _ u0 val Inner H9(Ydxc caller(set_locals ls(dec_clock caller))cache roots upper h out sec eq_refl Own)).
Qed.
End QapB.
Module QapC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamF QamE Qalh Qalf Q5h QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QbJ Qac Qal3 Qa0 Qeq Qalg Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamG.
Definition Ydxh p:=Ydp0 p||ProofBatch0064.QamF.Ydov p.
Local Definition Ydxi(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(Ydxh q))(List.tl(subs p))end.
Local Example marked_children_clear:forallb(fun p=>negb(account_leaf p)||Ydxi p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydxj {F}(en caller:state 64 F)p(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->P a ->P b) ->
(forall q,account_leaf q=true ->YRc account_tail en P q) ->
(forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->P en ->lreach account_tail en p caller ->Ydxh p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(Ydop account_tail en P account_leaf account_bound Same Atomic Bind p caller(proj1 ProofBatch0064.QamF.account_checked)Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||Ydxi q=true)in Clear;rewrite Leaf in Clear;change(Ydxi q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[Ydxi]in Clear;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ydxh p)=true)in No;now rewrite Mut in No.
Qed.
End QapC.
Module QapD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan.
Theorem Ydxk {F}(start s t:state 64 F)cache h hp out root sec row live kinds vp vn ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->vp<>n2w 0 ->vn<>n2w 0 ->YzV hp h kinds live vp vn ->Yx row=cache ->Yau row=20 ->YaP s hp row ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->
(forall w,YBZ s h hp root sec live kinds w ->YDI hp row w) ->Ygy out<=w2n cache ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->Ydwl t cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L K PN LN Value Addr Size Row G Paths Away Early Run.
pose proof G as(Heap&_&Room&_).
destruct(Ydx2 start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin).
destruct(YdxQ start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths K Run)as(top&Last&AlEnd&Space&Words).
pose proof(proj1 End)as Final;unfold Yo in Last,Final;rewrite Final in Last;injection Last as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists next,row,r,more,ks;split;[exact Addr|split;[exact Size|split;[|split;[exact End|split;[exact Zone|]]]]].
- apply(Ydil s t hp row next Row(proj1 Grow)D Byte).
intros b n w Seg C;destruct(YduM s hp row b n w(proj1 Row)Seg C)as(Low&High).
assert(Off:~YBZ s h hp root sec live kinds w)by(intro It;exact(Ydx3 hp row w b n(Away w It)Seg C)).
apply Words;[rewrite Addr in Low;lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydx4 s h hp root sec live kinds row b n w);[destruct G as(_&_&_&_&_&_&Blocks&_);exact Blocks|exact Away|exact Seg|exact C]].
- apply(Ydx1 s t h hp next out root r sec live kinds more ks row hp(proj1 Row)ltac:(pose proof G as(_&_&Hroom&Floor&_);unfold Ygy in Floor;change(w2n YG)with 2701132496 in Floor;lia) (N.le_refl _)ltac:(lia)AlEnd End Grow Origin Away).
Qed.
End QapD.
Module QapE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QapD QamC QamD Qaod Qap3 Qaog Qalh QamE Qhv Qalz Qalb QCh Qal8 QaoV QanH Qal9 QRR QqT Qaoe.
Theorem Ydxl {F}(start caller last:state 64 F)cache h hp out root sec row live kinds addr buf len vp bytes:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(account_insert_site addr buf len)caller ->Ya caller(strlit "state_mpt")h ->Ya caller buf vp ->Ya caller len(n2w bytes) ->1<=bytes<=110 ->YzV hp h kinds live vp(n2w bytes) ->Yx row=cache ->Yau row=20 ->YaP caller hp row ->Ymn caller h hp out root sec live kinds ->YgL caller(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->
(forall w,YBZ caller h hp root sec live kinds w ->YDI hp row w) ->Ygy out<=w2n cache ->evaluate(account_insert_site addr buf len,caller)=(None,last) ->Ydwl last cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L Bound Value Addr SizeR Row Graph Paths Apart Early Exec.
destruct(call_none _ _ _ _ Exec)as(body&ls&rt&ret&fin&Enter&Run& ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64))in*.
set(vn:=n2w bytes:word 64)in*.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydl caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl eq_refl)as(handle& -> &Handle&Hm).
destruct(Ydl caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl eq_refl)as(ptr&_&Pointer&Vp).
destruct(Ydl caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl eq_refl)as(size&_&Size&Vn).
change(FLOOKUP(locals caller)(strlit "state_mpt")=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as<-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as<-.
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl eq_refl)as(klen&_&Ev&K).
change(Some(ValWord(n2w 20))=Some(ValWord klen))in Ev;injection Ev as<-.
destruct(Ydom hp h kinds live vp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
set(entry:=set_locals ls(dec_clock caller)).
assert(R:YaP entry hp row)by(exact(Yib caller entry hp row eq_refl Row)).
apply(Ydws fin);[reflexivity|].
exact(Ydxk start entry fin cache h hp out root sec row live kinds vp vn ret M B(reached_child _ _ _ _ _ _ At(called_run(Some(None,None))_ args caller _ ls rt Enter))Hm Vp Vn K Pnz Lnz Value Addr SizeR R Graph Paths Apart Early Run).
Qed.
End QapE.
Module QapF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QapE Qal8 Qap3 Qaog Qaod QamE Qalh Qaoh QamF QamG Qalf Qd0 QcA QbE Qai Qan QdD Qalz Qalb QRR Qal9 QanH QaoV Qcp QCh Qvi Qi3 QfR Qj1 Qeq Qap9 Qap5 Qap4 Qap8 QamD Qch.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qhv.
Theorem Ydxm {F}(start en s t:state 64 F)cache roots upper h out sec addr buf len xs:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en(Ydoq addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->Ygy out<=w2n cache ->w2n cache<=w2n roots ->YS8 s cache roots upper h out sec ->Ya s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->evaluate(Ydoq addr buf len xs,s)=(None,t) ->YS8 t cache roots upper h out sec.
Proof.
intros M B Sites En At Operand Early Order(hp&row&peer&root&live&kinds&Addr&Ad2&Size&Sz2&Sep&Row&Peer&G&Paths&Base&Nodes&Apart)Handle Diff Bh Lh Run.
destruct(ProofBatch0064.QamE.Ydor _ _ _ _ _ _ _ Run)as(a&als&art&ptr&mid&last&Alloc&Returns&E1&EncRun& ->).
destruct(ProofBatch0064.QamE.Ydor _ _ _ _ _ _ _ EncRun)as(b&bls&brt&rv&z&endstate&Encode&Enc&E2&SetRun& ->).
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W&I&Init).
destruct(YB1 Y4L W I Init eq_refl eq_refl start s(Ydoq addr buf len xs)M B eq_refl Actual)as(top&Ptr&_&Lim&Al).
pose proof(proj1 G)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YdxZ s mid z cache roots upper h hp out root sec row peer live kinds buf a als art ptr xs b bls brt rv(YP _ _(proj1 M)_ _ Actual)Lim Al Addr Ad2 Size Sz2 Sep Row Peer Base Nodes G Paths Apart ltac:(unfold Ygy in Early;lia)ltac:(unfold Ygy in Early;lia)Alloc Returns Operand Encode Enc)as(PtrVal&Ready&bytes&Width&Ret&Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in*end.
assert(Args:Ya caller(strlit "state_mpt")h/\Ya caller buf hp/\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah&Ap&An).
destruct(call_none _ _ _ _ SetRun)as(pc&ls&rt&ret&fin&Enter&Exec& ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64)).
destruct(Ydom(Yab hp(n2w 128))h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
destruct Ready as(A&D&Z&Sz&AD&R&Q&Graph&Zone&Low&Ns&Away).
assert(Input:YdxY caller cache roots upper h out sec(Yab hp(n2w 128))row peer root live kinds).
{ unfold YdxY;repeat first[exact A|exact D|exact Z|exact Sz|exact AD|exact(Yib z caller _ _ eq_refl R)|exact(Yib z caller _ _ eq_refl Q)|exact Graph|exact Zone|exact Low|exact Ns|exact Away|split]. }
apply(Ydxc fin);[reflexivity|].
exact(proj1(Ydxe start caller fin args pc ls rt ret(Some(None,None))h(Yab hp(n2w 128))out root sec live kinds hp(n2w bytes)cache roots upper row peer M B Sites(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Site))eq_refl eq_refl(ex_intro _ _(conj eq_refl Ap)) (ex_intro _ _(conj eq_refl An))Ah(or_intror(conj Pnz(conj Lnz Value)))Early ltac:(lia)Input Enter Exec)).
Qed.
End QapF.
Module QapG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoX Qaod QanH QaoV Qalc Qakm Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh.
Import Classical.
Import Qzl.
Local Opaque evaluate.
Import Qaoe Qap4 QCh.
Theorem Ydxn {F}(s t:state 64 F)cache roots(upper:word 64)h hp next out root sec row peer live kinds p res:Yx row=cache ->Yx peer=roots ->Yau row=20 ->Yau peer=20 ->Yaw(YZ peer)row ->YaP s hp row ->YaP s hp peer ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds ->w2n upper<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
(forall a,YBZ s h hp root sec live kinds a ->YDI hp row a/\YDI hp peer a) ->Yo t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(res,t) ->
(forall r,r=row \/r=peer ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->
(forall a,YBZ s h hp root sec live kinds a ->memory t a=memory s a) ->YS8 t cache roots upper h out sec.
Proof.
intros A B Z Sz ApartTables Row Peer G Paths Base Floor Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
set(writes:=fun a=>~YBZ s h hp root sec live kinds a).
assert(Change:YvQ writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YBZ s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:Yin(cells(YNl h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yin(cells(Y80 h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yin(YdkB s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(YdkC s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_&_&_&_&_&_&Blocks&_).
exists next,row,peer,root,live,kinds;split;[exact A|];split;[exact B|];split;[exact Z|];split;[exact Sz|];split;[exact ApartTables|];split;[exact(Ydil s t hp row next Row Grow D Byte(Tables row(or_introl eq_refl)))|split;[exact(Ydil s t hp peer next Peer Grow D Byte(Tables peer(or_intror eq_refl)))|split;[exact End|split;[|split;[exact Base|split;[exact Floor|]]]]]].
- exact(YdmR s t h hp next out root sec live kinds _ writes Blocks Paths Change Nodes End).
- intros a In;destruct(Apart a(Ydwn s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In))as(R&Q).
split;apply(Ydwo hp next);assumption.
Qed.
End QapG.
Module QapH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaoe Qaod QanH QaoV Qani Qan2 QanG QanF Qamw Qu7 QaVI Qvu QbG QbE Qai Qan QdD QdA QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh Qan4 Qjg Qa2 Qag ProtectedGlobal.
Import Qaof Qap4 QapG.
Theorem Ydxo {F}(start s t:state 64 F)cache roots upper h out sec ret:w2n cache<=w2n roots ->mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YFF s ->w2n YG<=w2n cache ->
(forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->YS8 s cache roots upper h out sec ->evaluate(YFF,s)=(Some(panSem.Return ret),t) ->YS8 t cache roots upper h out sec.
Proof.
intros Order M B Constants P S At Floor Scratch(hp&row&peer&root&live&kinds&Addr&PeerAddr&Size&Sz&AD&Row&Peer&G&Paths&Base&Nodes&Apart)Run.
destruct(YdsW start s M B At)as(old&Ptr&_&Lim&Al).
pose proof(proj1 G)as H;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(Ygy out)).
assert(Sp:w2n YG<=lo)by(unfold lo,Ygy;lia).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(YdsY start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,Ygy;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_&_&Room&Low&_);unfold lo;lia).
destruct(YdtI true start s t hp lo 0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))as((top&Last&Grow&_) &Words).
eapply(Ydxn s t cache roots upper h hp top out root sec row peer live kinds YFF _ Addr PeerAddr Size Sz AD Row Peer G Paths Base Nodes Apart Last Grow);
[exact(Yar _ _(proj1 mpt_scratch_checks)(YFF,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros r[->| ->]b n a Seg Cell;[destruct(YduM s hp row b n a(proj1 Row)Seg Cell)|destruct(YduM s hp peer b n a(proj1 Peer)Seg Cell)];apply Words;unfold lo;rewrite ?Addr,?PeerAddr in*;lia.
- intros a In;destruct(Ydwq s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End QapH.
Module QapI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SiteTracker QJ Qds QfN Qac QaC Qa0.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5h.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t.
Local Abbreviation phrase:= (YRc root en P).
Hypothesis atomic:forall p,leaf p=true ->phrase p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),bound f=true ->lreach root en(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail u ->P s ->P u.
Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->phrase b ->phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfT b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.
Theorem Ydxp p:normal_region_check leaf bound p=true ->phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u(YcQ st u _)eq_refl(N.le_refl _) (IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st(set_var _ v st)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya3 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydon _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(same v(YcQ st v _)eq_refl(N.le_refl _) (IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem Ydxq q t:normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true/\P t) \/exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s(set_var x val s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(Ydxp p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(Ydxp p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)H2).
+pose proof(YfT p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End QapI.
Module QapJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamF QamE Qalh Qalf Q5h QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QbJ Qac Qal3 Qa0 Qeq Qalg Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamG QapC QapI.
Theorem Ydxr {F}(en caller:state 64 F)p(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->clock b<=clock a ->P a ->P b) ->
(forall q,account_leaf q=true ->YRc account_tail en P q) ->
(forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->P en ->lreach account_tail en p caller ->Ydxh p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(Ydxq account_tail en P account_leaf account_bound Same Atomic Bind p caller(proj1 ProofBatch0064.QamF.account_checked)Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)QapC.marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||QapC.Ydxi q=true)in Clear;rewrite Leaf in Clear;change(QapC.Ydxi q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[QapC.Ydxi]in Clear;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ydxh p)=true)in No;now rewrite Mut in No.
Qed.
End QapJ.
Module QapK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qaw Qad Qae Qfh Qa3 QaI Qdi QdO QY Qas Qani Qaq.
Open Scope N_scope.
Local Lemma Ydxs a b c d h:a+(2*b+1)*(8*c)<=d ->d<h ->8*c<h.
Proof. nia. Qed.
Local Lemma Ydxt x y h:x+(2*y+1)*8<=h ->2*y<=h.
Proof. lia. Qed.
Local Lemma Ydxu x y m:x<m ->y<m ->x mod m=y mod m ->x=y.
Proof. intros L R;rewrite(N.mod_small x m L),(N.mod_small y m R);auto. Qed.
Lemma Y6h {F}(s:state 64 F)hp top r old:Ybd s hp r ->Ybd s top old ->Yx r=Yx old ->r=old.
Proof.
destruct r as[addr size lanes[keys nodes ord half]],old as[addr' size' lanes' [keys' nodes' ord' half']].
intros(_&_&_&_&_&_&_&End&pos&nx&live&slots& (_&_&Kn&_&Fits&Sz&Str&Ks&Ns&_&Ord) &Header&_)
(_&_&_&_&_&_&_&Prior&pos' &nx' &live' &slots' & (_&_&Kn' &_&Fits' &Sz' &Str' &Ks' &Ns' &_&Ord') &Header' &_)Eq.
cbn in Eq;subst addr'.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(Header' 80 _ ltac:(right;right;left;reflexivity)))as Cap'.
unfold Yan in*;destruct Sz as(_&Wsz),Sz' as(_&Wsz'),Str as(_&Wstr),Str' as(_&Wstr'),Ks as(_&K),Ks' as(_&K'),Ns as(_&Nw),Ns' as(_&Nw'),Ord as(_&O),Ord' as(_&O').
cbn[Yx Yau table_lanes table_arrays_at array_keys array_nodes array_order]in*.
rewrite Wsz in Wsz';rewrite Wstr in Wstr';rewrite K in K';rewrite Nw in Nw';rewrite O in O';rewrite Cap in Cap'.
injection Wsz' as Size;injection Wstr' as Stride;injection Cap' as Capacity;injection K' as<-;injection Nw' as<-;injection O' as<-.
unfold YcX,Qas.table_stride in*;cbn[array_half table_arrays_at table_lanes]in*.
pose proof(w2n_lt hp);pose proof(w2n_lt top);pose proof(w2n_lt nodes).
assert(L1:8*lanes<dimword 64)by(exact(Ydxs _ _ _ _ _ Kn(w2n_lt nodes))).
assert(L2:8*lanes'<dimword 64)by(exact(Ydxs _ _ _ _ _ Kn' (w2n_lt nodes))).
pose proof(Ydxt _ _ _ End)as Cap1;pose proof(Ydxt _ _ _ Prior)as Cap2.
assert(Ehalf:2*half=2*half')by(apply(Ydxu _ _(dimword 64));[exact(N.le_lt_trans _ _ _ Cap1(w2n_lt hp))|exact(N.le_lt_trans _ _ _ Cap2(w2n_lt top))|exact Capacity]).
assert(Estride:8*lanes=8*lanes')by(exact(Ydxu _ _ _ L1 L2 Stride)).
assert(Esize:size=size')by(exact(Ydxu _ _ _(N.le_lt_trans _ _ _ Fits L1)(N.le_lt_trans _ _ _ Fits' L2)Size)).
assert(Eh:half=half')by(clear -Ehalf;lia);assert(El:lanes=lanes')by(clear -Estride;lia);now rewrite Eh,El,Esize.
Qed.
End QapK.
Module QapL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoX Qaoe Qaof Qaod QanH QaoV Qalc Qakm Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh Qvi Qi3 QfR Qd0.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qap4 QapK Qabj.
Theorem Ydxv {F}(s t:state 64 F)cache roots upper h out sec key value ret hp:YS8 s cache roots upper h out sec ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20+7<=w2n cache ->mapped s ->Ya s(strlit "t")cache ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YS8 t cache roots upper h out sec.
Proof.
intros(top&row&peer&root&live&kinds&A&B&Z&Sz&ApartTables&R&Q&G&Paths&Base&Nodes&Apart)Hp Al Lim Fit M T K V Run.
pose proof(proj1 G)as P;unfold Yo in Hp,P;rewrite P in Hp;injection Hp as<-.
assert(KeyBound:w2n key+Yau row+7<=w2n(Yx row))by(now rewrite Z,A).
assert(Ht:Ya s(strlit "t")(Yx row))by(now rewrite A).
destruct(Ydwe s t h top out root sec live kinds row key value ret _ G Paths R Al Lim KeyBound M Ht K V(fun a In=>proj1(Apart a In))Run)as(next&fresh&Ptr&Grow&Addr&Size&New&Graph&Zone&Sep).
destruct(Yd7H s t top row peer key value ret R Q ApartTables P Al Lim KeyBound M Ht K V Run)as(Preserved&_).
pose proof(YdhZ _ top next _ Preserved(proj1 Grow))as Peer.
assert(Both:YzO cache roots(fun _=>False)s).
{ exists top,row,peer;split;[exact P|split;[exact Lim|split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact R|split;[exact Q|split;[exact ApartTables|tauto]]]]]]]]]. }
destruct(YdtQ s t cache roots _ key value ret Both ltac:(intros z Pz;unfold Yo in Pz;rewrite P in Pz;injection Pz as<-;exact Al)Fit M T K V Run)as((stop&r&q&Hstop&_&Ar&D&_&_&Rr&Qq&AD&_) &_).
pose proof(Y6h t next stop fresh r(proj1 New)(proj1 Rr)ltac:(congruence))as<-.
pose proof(Y6h t next stop peer q(proj1 Peer)(proj1 Qq)ltac:(congruence))as<-.
exists next,fresh,peer,root,live,kinds;split;[congruence|split;[exact B|split;[congruence|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;split;[exact(Sep w In)|]. apply(Ydwo top next peer w(proj1 Grow)).
enough(Prev:YBZ s h top root sec live kinds w)by(exact(proj2(Apart w Prev))).
refine(Ydwn s t h top next root sec live kinds _ _ w In);[exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2 G)))))))|].
intros a Cell;apply(Ydwb s t top row key value ret a(proj1 R)P Lim M Ht K V Run);exact(proj1(Apart a(or_introl Cell))).
Qed.
End QapL.
Module QapM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoX Qaoe Qaof Qaod QanH QaoV Qalc Qakm Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M QCh Qvi Qi3 QfR Qd0.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qap4 Qap8 QapL.
Theorem Ydxw {F}(start en caller t:state 64 F)cache roots upper h out sec pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en YXo caller ->Ya caller(strlit "cache")cache ->(forall x,lreach replay en YdsM x ->clock caller<=clock x ->exists row,Ya x(strlit "sw")(Yx row) /\Ybd x cache row/\Yau row=20) ->YS8 caller cache roots upper h out sec ->QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->YS8 t cache roots upper h out sec.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0065.QanI.cache_heap_checked as(W&I).
destruct(YB1 _ W I eq_refl eq_refl eq_refl start caller YXo M B eq_refl Site)as(top&Ptr&_&Lim&Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in*.
destruct(Ydl caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter ProofBatch0065.QanI.table_decl eq_refl eq_refl)as(tab& -> &E&T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as<-.
destruct(Ydl caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter ProofBatch0065.QanI.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter ProofBatch0065.QanI.table_decl eq_refl eq_refl)as(value&_&_&V).
pose proof(YdsO en caller cache key(path_mapped _ _ _ _ M Outer)At Ev Items)as Fit.
set(z:=set_locals ls(dec_clock caller))in*.
apply(Ydxv z t cache roots upper h out sec key value ret top);[exact(Ydxc caller z cache roots upper h out sec eq_refl Prior)|exact Ptr|exact Al|exact Lim|exact Fit|exact Ms|exact T|exact K|exact V|exact Run].
Qed.
End QapM.
Module QapN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamE Qalh Qalf Q5h QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QbJ Qac Qal3 Qa0 Qeq Qalg Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamF QapB QapC Qap4 Qap8 QapF Qamx QapH Qhv QanN Qamw Qch QbE Qai Qan QdD Qvu QbG Qjg QaVI Qakw QCh QapJ QapM Qan0 Qas QaM QaI.
Theorem Ydxx {F}(start en s caller:state 64 F)cache roots upper h out sec p:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->Ya s(strlit "cache")cache ->Ygy out<=w2n cache ->w2n cache<=w2n roots ->w2n YG<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YdsM x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yx row) /\Ybd x cache row/\Yau row=20) ->YS8 s cache roots upper h out sec ->lreach account_tail s p caller ->Ydxh p=true ->YS8 caller cache roots upper h out sec.
Proof.
intros M B Sites Constants P S Outer Visit Handle Cache Floor Order Sp Nib Items Init Path Mark.
assert(Table:forall a b,lreach account_tail s YXo a ->YS8 a cache roots upper h out sec ->evaluate(YXo,a)=(None,b) ->clock caller<=clock b ->YS8 b cache roots upper h out sec).
{ intros a b At Own Run EndTime;destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&fin&Enter&Exec& ->).
assert(Tab:Ya a(strlit "cache")cache)by(unfold Ya;rewrite(YiR(strlit "cache")account_tail s _ a ltac:(vm_compute;reflexivity)At);exact Cache).
assert(Before:clock caller<clock a)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Exec);cbn[set_locals dec_clock clock set_clock]in*;lia).
apply(Ydxc fin);[reflexivity|exact(Ydxw start en a fin cache roots upper h out sec pc ls rt ret M B Outer(ProofBatch0064.QamF.compose _ _ _ _ _ _ Visit At)Tab(fun x AtX Time=>Items x AtX ltac:(lia))Own Enter Exec)]. }
assert(Opt:Qamw.optional_account_frame account_tail s(fun st=>YS8 st cache roots upper h out sec)).
{ intros a b ret At Exec Own;exact(Ydxo start a b cache roots upper h out sec ret Order M B Constants P S(Yn _ _ _ _ _ _ Outer(Yn _ _ _ _ _ _(Yac _ _ _ _ Visit)At))Sp Nib Own Exec). }
destruct(Ydxg start en s cache roots upper h out sec M B Sites Outer Visit Handle Floor ltac:(lia)Opt)as(Plain&Optional).
set(OwnAt:=fun st:state 64 F=>clock caller<=clock st ->YS8 st cache roots upper h out sec).
enough(Done:OwnAt caller)by(exact(Done(N.le_refl _))).
eapply(Ydxr s caller p OwnAt);[intros a b E Time Before Active;apply(Ydxc a);[exact E|apply Before;lia]| | |intros _;exact Init|exact Path|exact Mark].
- intros q Leaf st t At Before Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;pose proof(Before ltac:(lia))as Own;rename p into target;rename q into p.
destruct(Y4L p)eqn:Alloc.
{ assert(H:Ya st(strlit "state_mpt")h)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj2 ProofBatch0064.QamF.account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter Y4L(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(ProofBatch0064.QamF.compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in(List.filter Y4L(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(Ydxm start en st t);[exact M|exact B|exact Sites|exact Outer|exact Actual|reflexivity|exact Floor|exact Order|exact Own|exact H|discriminate|discriminate|discriminate|exact Run].
}
destruct(ProofBatch0064.QamF.Ydow p)eqn:W.
{ destruct(classical_dec(p=YXo))as[->|Diff];[exact(Table st t At Own Run Time)|exact(Plain p Diff W _ _ At Own Run)]. }
destruct(ProofBatch0064.QamF.Ydov p)eqn:End.
{ destruct p;cbn[ProofBatch0064.QamF.Ydov]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;destruct(Ya3 _ _ _ _ Run)as(u&_&Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
+destruct v;try discriminate;destruct(YcY _ _ _ _ Run)as(x&_& ->);apply(Ydxc st);[reflexivity|exact Own].
- intros key sh f args tail st u Check At Edge Before Time;pose proof(YaE _ _ _ _(Yac _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)))as Le;pose proof(Before ltac:(lia))as Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Yc2 _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.Qal3.Ydii f Read vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Ydxc st _ cache roots upper h out sec);[exact Eq|exact Own].
Qed.
End QapN.
Module QapO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamG QamF QamE Qalg Qci Qeq QamR QamP QamO QamQ Qalz Qamb Qu7 Qaky QbE Qai Qan Qae Qad Qal9 Qalb QCh QJ Qaf SiteTracker QQ QG Qaa Qao QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Import QapC QanN.
Definition Ydxy:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")].
Local Definition digest_mark(p:prog 64):=match p with|Call _ f[Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "state_mpt") &&bool_decide(arg=strlit "out")|_=>false end.
Local Definition marker:=Eval vm_compute in List.hd Skip(List.filter ProofBatch0064.QamF.Ydov(subs account_tail)).
Local Example account_digest_sites:inside_mark constructor_mark digest_mark replay=true/\List.filter constructor_mark(subs replay)=[Y4M] /\
inside_mark ProofBatch0064.QamF.Ydov digest_mark account_tail=true/\List.filter ProofBatch0064.QamF.Ydov(subs account_tail)=[marker].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydxz {F}(en caller:state 64 F):lreach replay en Ydxy caller ->exists s,lreach replay en account_tail s/\lreach account_tail s marker caller/\Ydxh marker=true.
Proof.
intros At;destruct account_digest_sites as(C&Cs&R&Rs).
destruct(Y1H constructor_mark digest_mark replay en caller Ydxy C At eq_refl)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Cs in In;destruct In as[<-|[]].
let args:=eval vm_compute in(match Y4M with DecCall _ _ _ a _=>a|_=>[]end)in
change(lreach(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before Ydxy caller)in Path;destruct(lreach_first _ _ _ _ Path)as[(D&_)|(next&u&Edge&Tail)];[discriminate D|].
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
destruct(Y1H ProofBatch0064.QamF.Ydov digest_mark account_tail _ caller Ydxy R Tail eq_refl)as(q&atroot&Mark&Seen&Route).
assert(In:List.In q(List.filter ProofBatch0064.QamF.Ydov(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Seen)|exact Mark]).
rewrite Rs in In;destruct In as[<-|[]].
let last:=eval vm_compute in(match marker with Seq _ p=>p|_=>Skip end)in change(lreach(Seq Ydxy last)atroot Ydxy caller)in Route.
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad&_)|[Direct|(mid&_&Bad)]];[discriminate Bad| |].
2:{ destruct(lreach_first _ _ _ _ Bad)as[(Eq&_)|(next&v&E&_)];[discriminate Eq|inversion E]. }
destruct(lreach_first _ _ _ _ Direct)as[(_& ->)|(next&v&E&_)];[|inversion E].
eexists;split;[eapply lrs;[exact Visit|exact Edge]|split;[exact Seen|reflexivity]].
Qed.
End QapO.
Module QapP.
Import QCh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoY Qaob QamX QamT Qu7 QaoM Qan QdD QbE Qai Qalz Qalb QRR Qal9 QanH QaoV Qani Qakm Qam Qaoc.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qap4 QapK.
Local Example root_decl:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydy0 {F}(en caller:state 64 F)cache roots upper h out args ls rt:mapped en ->lreach replay en(Call(Some(None,None))(strlit "mpt_root")args)caller ->args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] ->Ya caller(strlit "new_roots")roots ->Ya caller(strlit "state_mpt")h ->YS8 caller cache roots upper h out(n2w 1) ->QJ.entry_call caller(strlit "mpt_root")args(Yi guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in
exists hp root live kinds,Ya body(strlit "m")h/\Ymn body h hp out root(n2w 1)live kinds/\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaP body hp row ->(Yx row=cache \/Ya caller(strlit "new_roots")(Yx row)) ->forall w,YBZ body h hp root(n2w 1)live kinds w ->YDI hp row w.
Proof.
intros M At ->Rs H(hp&r&peer&root&live&kinds&A&D&_&_&_&R&Q&G&Paths&Base&Nodes&Apart)Enter body.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
destruct(Ydl caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter root_decl eq_refl eq_refl)as(w&_&Ev&Arg).
change(Ya caller(strlit "state_mpt")w)in Ev;unfold Ya in Ev,H;rewrite H in Ev;injection Ev as<-.
exists hp,root,live,kinds;split;[exact Arg|split;[exact G|split;[exact Nodes|]]].
intros row Row Cases x In;pose proof(Yib body caller hp row eq_refl Row)as CallerRow.
destruct(Apart x In)as(ForR&ForQ);destruct Cases as[Addr|Local].
- rewrite(Y6h caller hp hp row r(proj1 CallerRow)(proj1 R)ltac:(congruence));exact ForR.
- unfold Ya in Rs,Local;rewrite Rs in Local;injection Local as Addr.
rewrite(Y6h caller hp hp row peer(proj1 CallerRow)(proj1 Q)ltac:(congruence));exact ForQ.
Qed.
End QapP.
Module QapQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamE Qalh Qalf Q5h QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QbJ Qac Qal3 Qa0 Qeq Qalg Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamF QapB QapC Qap4 Qap8 QapF Qamx QapH Qhv QanN Qamw Qch QbE Qai Qan QdD Qvu QbG Qjg QaVI Qakw QCh QapJ QapM Qan0 Qas QaM QapN QapO QapP QanK Qaky Qu7 Qae QaoV QanH Qani Qal9 Qad Qalb Qcp QaI Qab Qamc QamG.
Theorem Ydy1 {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect p:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yz ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->
(forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->
(forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygy out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YdsM x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yx row) /\Ybd x cache row/\Yau row=20) ->
(forall st,lreach replay en Y4M st ->clock caller<clock st ->Yp4 en ws hi st/\YzO cache roots protect st) ->lreach replay en p caller ->Ydp0 p=true ->exists h out,Ya caller(strlit "state_mpt")h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\YS8 caller cache roots upper h out(n2w 1).
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Scratch Order Nib Items History At Mut.
destruct(Y1H ProofBatch0064.Qamc.constructor_mark Ydp0 replay en caller p(proj1 ProofBatch0064.Qamc.account_region)At Mut)as(q&before&Is&Make&Route).
assert(In:List.In q(List.filter ProofBatch0064.Qamc.constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj2 ProofBatch0064.Qamc.account_region)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Route)as[(Eq&_)|(next&s&Edge&Path)];[subst p;discriminate Mut|].
let args:=eval vm_compute in(match Y4M with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before next s)in Edge.
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
pose proof(lrs _ _ _ _ _ _ Make Edge)as Visit.
assert(Mark:Ydxh p=true)by(unfold Ydxh;rewrite Mut;reflexivity).
pose proof(YaE _ _ _ _(Yac _ _ _ _ Path))as Time.
destruct(Ydxd start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit(fun st Make Prior=>History st Make ltac:(lia)))as(h&out&Handle&Hash&Graph).
pose proof(Ydxx start en s caller cache roots upper h out(n2w 1)_ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj2 ProofBatch0064.QamF.account_checked)Path);exact Handle).
exists h,out;exact(conj H(conj Hash Done)).
Qed.
End QapQ.
Module QapR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch Qap2 Qap5 Qap4 QaoE QapK.
Theorem Ydy2 {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YzV hp h kinds live vp vn)) ->Ygy out<=w2n cache ->Ygy out<=w2n roots ->YdxY s cache roots upper h out sec hp row peer root live kinds ->YF5 cache roots protect bound s ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->YF5 cache roots protect bound t/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart)Tables Run.
destruct(YdxV start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin&Words&Fr).
pose proof G as(_&_&Room&_).
split.
- destruct Tables as(Alloc&Owned);split.
+destruct Alloc as(top&Top&Fit&Cap);pose proof(proj1 G)as Hp;unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
destruct(YdxU start s t ret M B At Run)as(final&Last&_&Limit&Al).
pose proof(proj1 End)as Hnext;unfold Yo in Hnext,Last;rewrite Hnext in Last;injection Last as<-.
exists next;split;[exact Hnext|split;[exact(N.le_trans _ _ _ Fit(proj1 Grow))|exact Limit]].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_);apply(Ydvs _ _ _ _ s t Owned Dom Byte).
intros r0 R0 Choices b n w Seg C.
assert(Keep:forall rr,YaP s hp rr ->Ygy out<=w2n(Yx rr) ->
(forall x,YBZ s h hp root sec live kinds x ->YDI hp rr x) ->YZ rr b n ->memory t w=memory s w).
{ intros rr Rr Early Away Segment;destruct(YduM s hp rr b n w(proj1 Rr)Segment C)as(Low&High).
assert(Off:~YBZ s h hp root sec live kinds w)by(intro It;exact(Ydx3 hp rr w b n(Away w It)Segment C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydx4 s h hp root sec live kinds rr b n w);[destruct G as(_&_&_&_&_&_&Blocks&_);exact Blocks|exact Away|exact Segment|exact C]]. }
destruct Choices as[Eq|Eq].
*rewrite(Y6h s bound hp r0 row(proj1 R0)(proj1 R)ltac:(congruence))in Seg.
exact(Keep row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In))Seg).
*rewrite(Y6h s bound hp r0 peer(proj1 R0)(proj1 Q)ltac:(congruence))in Seg.
exact(Keep peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In))Seg).
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia].
Qed.
End QapR.
Module QapS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw Qalz QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch Qap2 Qap5 Qap4 Qap6 QamC Qnq Qap8 QapR QaoE.
Theorem Ydy3 {F}(start caller last:state 64 F)args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer bound protect:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e/\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e/\eval caller e=Some(ValWord vn)) ->Ya caller(strlit "state_mpt")h ->
((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YzV hp h kinds live vp vn)) ->Ygy out<=w2n cache ->Ygy out<=w2n roots ->YdxY caller cache roots upper h out sec hp row peer root live kinds ->YF5 cache roots protect bound caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->YF5 cache roots protect bound last/\forall w,Ygy out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2(ep&Arg3&E3) (el&Arg4&E4)H Cases Cmin Rmin Contents Tables Enter Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydl caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg0)as(handle& -> &Handle&Hm).
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg2)as(len&_&Size&K).
destruct(Ydl caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg3)as(ptr&_&Ptr&P).
destruct(Ydl caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamC.setter_decl eq_refl Arg4)as(value&_&Len&L).
change(Ya caller(strlit "state_mpt")handle)in Handle;unfold Ya in Handle,H;rewrite H in Handle;injection Handle as<-.
injection Size as<-;rewrite E3 in Ptr;injection Ptr as<-;rewrite E4 in Len;injection Len as<-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart).
assert(Input:YdxY st cache roots upper h out sec hp row peer root live kinds).
{ unfold YdxY;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(Yib caller st hp row eq_refl R)|split;[exact(Yib caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(Ydy2 start st last h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect M B Sites(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter))Hm P L K Cases Cmin Rmin Input(Ydvu cache roots protect bound caller st eq_refl Tables)Run).
Qed.
End QapS.
Module QapT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qalf Qale Qal8 Qal9 Qad QU Qae QJ SiteTracker Qci Qeq Qhv Qalg QG Qaa Qao Qvi Qi3 Qj1 QfR QQ QN QT Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with|Call _ f[Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt")
|_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.
Import QCh Qalh Qap4 Qap5 Qaod Qcp QaoV QanH Qani Qalb QRR.
Theorem Ydy4 {F}(start en caller:state 64 F)addr buf len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(account_insert_site addr buf len)caller ->exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s/\Y4L(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)=true/\clock caller<clock s/\Yo s hp/\
forall cache roots upper h out sec,Ya s(strlit "state_mpt")h ->Ygy out<=w2n cache ->w2n cache<=w2n roots ->YS8 s cache roots upper h out sec ->exists bytes row peer root live kinds,1<=bytes<=110/\Ya caller buf hp/\Ya caller len(n2w bytes) /\Ya caller(strlit "state_mpt")h/\
YdxY caller cache roots upper h out sec(Yab hp(n2w 128))row peer root live kinds/\YzV(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(Y1H encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)as(q&u&Mark&At&Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in(List.filter encoder_mark(subs replay))in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(next&st&Edge&Tail)];try discriminate Bad;inversion Edge;subst;destruct(YFC _ _ _ _ _ _ Tail)as(E& ->);injection E as Ea Eb El;subst addr buf len;match type of At with lreach _ _ ?site _=>destruct(Ydma en u site _ At(conj eq_refl eq_refl))as(s&key&a&als&art&ptr&t&Parent&Alloc&Returns& -> &Operand)end;cbn in Operand;injection Operand as<-;pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Parent))as Reach;destruct account_alloc_checked as(W&I&Init);match type of Parent with lreach _ _ ?parent _=>destruct(YB1 Y4L W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)as(hp&Heap&_&Lim&Al)end;do 3 eexists;split;[exact Parent|split;[reflexivity|split;[|split;[exact Heap|]]]];
[pose proof Alloc as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Returns);match goal with R:evaluate(_,_)=(Some(panSem.Return _),?z) |- clock(set_var _ _(set_locals _ ?z))<_=>pose proof(evaluate_clock _ _ _ _ R)end;cbn[set_var set_locals dec_clock set_clock clock]in*;lia|];intros cache roots upper h out sec Handle Early Order(top&row&peer&root&live&kinds&A&D&Z&Sz&AD&R&Q&G&Paths&Floor&Nodes&Apart);pose proof(proj1 G)as Hptr;unfold Yo in Hptr,Heap;rewrite Hptr in Heap;injection Heap as<-;match goal with Enter:QJ.entry_call _ _ ?xs ?body ?ls ?rt,Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _=>destruct(YdxZ s t last cache roots upper h top out root sec row peer live kinds _ a als art ptr xs body ls rt rv(YP _ _(proj1 M)_ _ Reach)Lim Al A D Z Sz AD R Q Floor Nodes G Paths Apart ltac:(unfold Ygy in Early;lia)ltac:(unfold Ygy in Early;lia)Alloc Returns eq_refl Enter Run)as(Ptr&Ready&bytes&Width&Ret&Value);exists bytes,row,peer,root,live,kinds;split;[exact Width|];split;[|split;[|split;[|split;[|exact Value]]]];
[unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ptr|unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ret|unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Handle|destruct Ready as(A2&D2&Z2&Sz2&AD2&R2&Q2&Graph&Zone&Low&Ns&Away);unfold YdxY;split;[exact A2|];split;[exact D2|];split;[exact Z2|];split;[exact Sz2|];split;[exact AD2|];split;[eapply(Yib last);[reflexivity|exact R2]|];split;[eapply(Yib last);[reflexivity|exact Q2]|];exact(conj Graph(conj Zone(conj Low(conj Ns Away))))]end.
Qed.
End QapT.
Module QapU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaon Qaox Qaom Qaol Qip Qaoo Qaoe Qaog Qaod QaoY QaoU QaoV QanH Qani QalA Qal9 Qal7 QaP Qrr QRR QS9 Qalb QaSh QZ Qa3 Qaw QfD Q3M Qam8 Qali QCh Qal8 QamD QamB QqT Qan Qaoy Qaoz Qap1 Qch Qap2 Qap5 Qap4 Qap6 QamC Qnq Qap8 QapR QaoE QapS QapT QamG QamF Qalh Qap0 Qalf QapC Qalz.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydy5 {F}(start en caller last:state 64 F)cache roots upper hi bound protect p args pc ls rt ret:
(p=Ydou \/exists addr buf len,p=Qalh.account_insert_site addr buf len) ->YN p(strlit "mpt_set")args ->mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en p caller ->w2n cache<=w2n roots ->
(forall q st,lreach replay en q st ->Ydp0 q=true ->clock caller<=clock st ->exists h out,Ya st(strlit "state_mpt")h/\Ygy out<=hi/\Ygy out<=w2n cache/\YS8 st cache roots upper h out(n2w 1)) ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->YF5 cache roots protect bound caller ->Yp4 en upper hi caller ->YF5 cache roots protect bound last/\Yp4 en upper hi last.
Proof.
intros Choices Here M B Sites Outer At Order Mut Enter Run Tables(Alloc&Old).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Use:forall h hp out root live kinds vp vn row peer,List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e/\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e/\eval caller e=Some(ValWord vn)) ->Ya caller(strlit "state_mpt")h ->((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YzV hp h kinds live vp vn)) ->Ygy out<=hi ->Ygy out<=w2n cache ->YdxY caller cache roots upper h out(n2w 1)hp row peer root live kinds ->reached QG.entry_call start(Call(Some(None,None))(strlit "mpt_set")args)caller ->YF5 cache roots protect bound last/\Yp4 en upper hi last).
{ intros h hp out root live kinds vp vn row peer A0 A2 A3 A4 H Cases Low Floor Contents Actual.
destruct(Ydy3 start caller last args pc ls rt ret(Some(None,None))h hp out root(n2w 1)live kinds vp vn cache roots upper row peer bound protect M B Sites Actual A0 A2 A3 A4 H Cases Floor ltac:(lia)Contents Tables Enter Run)as(Table&Words).
split;[exact Table|split;[exact(YdxT caller last args pc ls rt ret _ C Alloc Enter Run)|intros w L U;rewrite(Words w ltac:(lia)U);exact(Old w L U)]]. }
destruct Choices as[->|(addr&buf&len& ->)];destruct Here as(_& <-).
- destruct(Mut _ caller At eq_refl(N.le_refl _))as(h&out&H&Low&Floor&hp&row&peer&root&live&kinds&Contents).
exact(Use h hp out root live kinds(n2w 0)(n2w 0)row peer eq_refl eq_refl(ex_intro _(Const(n2w 0))(conj eq_refl eq_refl)) (ex_intro _(Const(n2w 0))(conj eq_refl eq_refl))H(or_introl(conj eq_refl eq_refl))Low Floor Contents Site).
- destruct(Ydy4 start en caller addr buf len M B Outer At)as(s&tail&hp&Parent&Mark&Time&Heap&Encode).
assert(Op:Ydp0(DecCall buf One(strlit "alloc")[Const(n2w 128)]tail)=true)by(unfold Ydp0;rewrite Mark;reflexivity).
destruct(Mut _ s Parent Op ltac:(lia))as(h&out&H&Low&Floor&Graph).
destruct(Encode cache roots upper h out(n2w 1)H Floor Order Graph)as(bytes&row&peer&root&live&kinds&Width&Ptr&Len&Handle&Contents&Value).
destruct(Ydom _ _ _ _ _ bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
exact(Use h(Yab hp(n2w 128))out root live kinds hp(n2w bytes)row peer eq_refl eq_refl(ex_intro _(Var Local buf)(conj eq_refl Ptr))(ex_intro _(Var Local len)(conj eq_refl Len))Handle(or_intror(conj Pnz(conj Lnz Value)))Low Floor Contents Site).
Qed.
End QapU.
Module QapV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q5h QamO QamL QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QbJ QcA Qac Qal3 QaO Qtl QhC Qir Qci Qeq QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.QamL.scalar_site.
Import QamP.
Theorem Ydy6 {F}(en s t:state 64 F)(P:state 64 F->Prop):mapped en ->lreach replay en Ytz s ->(forall a b,Yl b=Yl a ->P a ->P b) ->YRc Ytz s P scalar ->YRc Ytz s P YdpG ->P s ->evaluate(Ytz,s)=(None,t) ->P t.
Proof.
intros M Visit Same Insert Delete Initial Run.
refine(Ydoo Ytz s P ProofBatch0064.QamP.YdpJ Ydif Same _ _ _(proj1 ProofBatch0064.QamP.pass_checked)s t(lr0 _ _)Initial Run).
- intros p Leaf st u At Own Step;destruct(ProofBatch0064.QamP.YdpI p)eqn:Mark.
2:{ destruct p;cbn[ProofBatch0064.QamP.YdpJ]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as<-;exact Own.
- destruct v;try discriminate;destruct(YcY _ _ _ _ Step)as(x&_& ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In p(List.filter ProofBatch0064.QamP.YdpI(subs Ytz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.QamP.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ At Own Step)|exact(Delete _ _ At Own Step)].
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Yc2 _ _ _ _(Yc2 _ _ _ _(proj1 M)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.Qal3.Ydii f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own].
Qed.
End QapV.
Module QapW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QamP QamL QamQ QJ SiteTracker Qalg Qci Qeq QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import QamR.
Definition Ydy7:=ProofBatch0064.QamR.YdpU.
Local Definition Ydy8(p:prog 64):=match p with Seq loop _=>ProofBatch0064.QamP.YdpH loop|_=>false end.
Local Definition Ydy9(p:prog 64):=match p with|DecCall k _ f[Const n]_=>bool_decide(k=strlit "root") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 32)
|_=>false end.
Local Example previous_pass:inside_mark Ydy8 Ydy9 replay=true/\List.filter Ydy8(subs replay)=[Seq Ytz Ydy7] /\
List.filter Ydy9(subs Ytz)=[] /\Ydy9 Ydy7=true/\
match Ydy7 with DecCall _ _ _ _ tl=>List.filter Ydy9(subs tl)=[]|_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdyA {F}(en before:state 64 F):lreach replay en Ydy7 before ->exists s,lreach replay en Ytz s/\evaluate(Ytz,s)=(None,before).
Proof.
intros Site;destruct previous_pass as(Check&Pairs&NoLoop&Mark&NoTail).
destruct(Y1H Ydy8 Ydy9 replay en before Ydy7 Check Site Mark)as(q&s&Pick&At&Path).
assert(In:List.In q(List.filter Ydy8(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Pick]).
rewrite Pairs in In;destruct In as[<-|[]].
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad&_)|[Inside|(z&Run&Tail)]];[discriminate Bad| |].
{ assert(In:List.In Ydy7(List.filter Ydy9(subs Ytz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|exact Mark]).
now rewrite NoLoop in In. }
exists s;split;[exact(lrs _ _ _ _ _ _ At(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(p&t&Edge&Route)];[exact Run|].
inversion Edge;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In Ydy7(List.filter Ydy9(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mark])end.
rewrite NoTail in In;contradiction.
Qed.
End QapW.
Module QapX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QamP QamL QamQ QJ SiteTracker Qalg Qci Qeq QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import QamR QapW.
Local Abbreviation Ydy9:=QapW.Ydy9.
Local Lemma open_binding {F} root(en s caller:state 64 F)target key sh f args tail:Ydy9 target=true ->lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s target caller ->Ydy9(DecCall key sh f args tail)=false ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u/\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Theorem YdyB {F}(en before:state 64 F):lreach replay en QapW.Ydy7 before ->exists st pc ls rt v z,lreach replay en Y4w st/\QJ.entry_call st(strlit "mpt_from_witness")YdpQ pc ls rt/\
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),z) /\
let u:=set_var(strlit "mpt")v(set_locals(locals st)z)in
exists a als art val t,lreach replay en YdpX u/\QJ.entry_call u(strlit "alloc")[Const(n2w 96)]a als art/\
evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\
let first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in
lreach replay en Ytz first/\evaluate(Ytz,first)=(None,before).
Proof.
intros Site.
assert(C:inside_mark ProofBatch0064.QamR.YdpS Ydy9 replay=true)by(vm_compute;reflexivity).
destruct(Y1H ProofBatch0064.QamR.YdpS Ydy9 replay en before Ydy7 C Site(proj1(proj2(proj2(proj2 QapW.previous_pass)))))as(q&st&Is&Make&Path).
assert(In:List.In q(List.filter ProofBatch0064.QamR.YdpS(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj1(proj2 ProofBatch0064.QamR.actual_storage_region))in In;destruct In as[<-|[]].
destruct(open_binding _ _ _ _ Ydy7 _ _ _ _ _ eq_refl Make Path eq_refl)as(pc&ls&rt&v&z&Enter&Run&BufAt&Tail).
exists st,pc,ls,rt,v,z;split;[exact Make|split;[exact Enter|split;[exact Run|]]].
destruct(open_binding _ _ _ _ Ydy7 _ _ _ _ _ eq_refl BufAt Tail eq_refl)as(a&als&art&val&t&Alloc&Returns&Pass&Next).
exists a,als,art,val,t;split;[exact BufAt|split;[exact Alloc|split;[exact Returns|]]].
destruct(lreach_first _ _ _ _ Next)as[(D&_)|(q&s&Edge&Rest)];[discriminate D|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(D&_)|[Inside|(last&Done&Last)]];[discriminate D| |].
{ assert(In:List.In Ydy7(List.filter Ydy9(subs Ytz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|reflexivity]).
rewrite(proj1(proj2(proj2 QapW.previous_pass)))in In;contradiction. }
split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(p&u&E&Route)];[exact Done|].
inversion E;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In Ydy7(List.filter Ydy9(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity])end.
rewrite(proj2(proj2(proj2(proj2 QapW.previous_pass))))in In;contradiction.
Qed.
End QapX.
Module QapY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem YdyC {F}(start en s t:state 64 F)h out buf low:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en Ytz s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->Ygy out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YdpD s h out(n2w 1)buf low ->evaluate(Ytz,s)=(None,t) ->YdpD t h out(n2w 1)buf low.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
apply(Ydy6 en s t(fun st=>YdpD st h out(n2w 1)buf low)(path_mapped _ _ _ _ M Outer)Visit);[| | |exact Own|exact Run].
- intros a b E;change(YdpD(Yl a)h out(n2w 1)buf low ->YdpD(Yl b)h out(n2w 1)buf low);now rewrite E.
- intros st z At Graph Ev.
apply(YdpE start en st z h out(n2w 1)buf low Bound Base M B Outer(ProofBatch0064.QamP.lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Graph|exact Ev].
+unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H.
+unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))At);exact Buf.
- intros caller z At(hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away)Ev.
destruct(call_none _ _ _ _ Ev)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start YdpG caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H. }
destruct(Yds0 start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow).
pose proof(YdpA caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End QapY.
Module QapZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import QalE QalC Qale QalD QalB Qal8 QJ Qnq QqX QdI Qpm Qad.
Import Ast.
Import QT QN QU Qaf.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qalb Qalc QamH.
Theorem YdyD {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:code s=Yh ->w2n hp<=w2n Yz ->aligned 3 hp ->1<=n<=33 ->Ya s(strlit "w")(n2w n) ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "enc")val(set_locals(locals s)t)in
List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->QJ.entry_call bound(strlit "memcpy")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->forall w,w2n w+8<=w2n hp ->memory last w=memory s w.
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied.
destruct(Ydl s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.Qale.alloc_decl eq_refl eq_refl)as(size& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as<-.
set(en:=set_locals als(dec_clock s))in*.
destruct(YdkE en t h hp out root sec live kinds _ val C Lim Narg Graph Run)as(Return&Fit&New&_).
assert(Cb:code bound=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydl bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy YdOK eq_refl Arg0)as(dst&B&Dest&Darg).
destruct(Ydl bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy YdOK eq_refl Arg2)as(len&_&Input&Larg).
assert(L:Ya bound(strlit "w")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as<-.
change(FLOOKUP(locals s|+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as<-.
subst body;set(z:=set_locals ls(dec_clock bound))in*.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(YXF z last hp n ret Darg Larg Small Range Copied)as Words.
destruct(YdU en t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
intros w Old;rewrite(Words w)by(left;exact Old). exact(f_equal(fun m=>m w)Mem).
Qed.
End QapZ.
Module Qapa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qal9 Qal7 QaP Qrr Q3M Q1H QRR QS9 Qaex Qaw Qzl QZ Qae QBS QCh.
Open Scope N_scope.
Import Ast.
Import QN QT QU Qaf.
Import lemmas.
Import extra.
Import panLang.
Import panProps.
Import QalD Qnq Qd0 SiteTracker Qao QJ QY QalA QalB.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\
allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.
Import Qalb QamJ QPU Qua.
Theorem YdyE {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret
h hp out root sec live kinds(buf:word 64)region:code en=Yh ->lreach replay en q s ->YN q(strlit "u256_to_be_min")xs ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->Y0l s h hp root sec live kinds(Y2g(w2n buf)96) ->QJ.entry_call s(strlit "u256_to_be_min")xs a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "n")val(set_locals(locals s)t)in
lreach replay en tail bound ->YN tail(strlit "rlp_encode_bytes")ys ->QJ.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->forall w,w2n w+8<=w2n buf ->memory last w=memory s w.
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(Yc2 _ _ _ _ C At)as Code;pose proof(Yc2 _ _ _ _ C Next)as Cb.
pose proof(YfF _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(YfF _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP Yh(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yi guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(Ydl s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)as(dst& -> &E&D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
pose proof(Yq buf 8 ltac:(lia))as Off8.
destruct(YbEA(set_locals als(dec_clock s))t _ val Code D ltac:(lia)Run)as(len&V&Size&G&ScalarWords).
assert(BufB:Ya bound(strlit "vbuf")buf)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Ydl bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)as(dst&B&Dest&Darg).
destruct(Ydl bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)as(n&_&Input&Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as<-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as<-.
subst b;pose proof(Yq buf 40 ltac:(lia))as Off40.
destruct(YbEJ(set_locals bls(dec_clock bound))last _ len ret Cb Darg Narg ltac:(lia)ltac:(lia)Enc)as(k&Width&Ret&Gb&Bytes).
intros w Old;rewrite(Bytes w)by(left;lia). apply ScalarWords;left;lia.
Qed.
End Qapa.
Module Qapb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamI QamK QalD Qalg Qalf Qci SiteTracker Qeq QJ Qhv QU QQ QG QN QT Qaf Qaa Qal9 Qad Qal8 QalB Qae Qao Qvi Qi3 QfR Qj1 Qax.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with|Call _ f[Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc")
|_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true/\
List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma matched_binding {F} root(en s caller:state 64 F)key sh f args tail:lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->exists a ls rt val t,QJ.entry_call s f args a ls rt/\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound/\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(q&u&Edge&Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Local Example alloc40_checked:forallb(YaG(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true/\
forallb(YaG(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qalb QCh QapZ Qapa QamL.
Theorem YdyF {F}(start en s caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->forall h hp out root sec live kinds(buf:word 64)region,Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->Y0l s h hp root sec live kinds(Y2g(w2n buf)96) ->forall w,w2n w+8<=w2n buf ->w2n w+8<=w2n hp ->memory caller w=memory s w.
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a&als&art&val&t&Scalar&Run&Bound&Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b&bls&brt&rv&z&Rlp&Enc&BufAt&Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c&cls&crt&ptr&u&Alloc&Returns&Pair&ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad&_)|[Wrong|(v&Copied&Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb&cs&ct&cv&last&Copy&CopyRun& ->).
destruct(YFC _ _ _ _ _ _ Final)as(_& ->).
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
pose proof(YdyE en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as Older.
destruct(Ydp7 en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as(n&Size&R&New&More&Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in*.
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W&I).
destruct(YB1 _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)as(real&Ptr&_&Limit&Align).
pose proof(proj1 New)as Heap;change(Yo st hp)in Heap;unfold Yo in Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Len:Ya st(strlit "w")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
pose proof(YdyD st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region(YP _ _(proj1 Map)_ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as CopyFrame.
intros w Bbuf Bhp;change(memory last w=memory s w);rewrite(CopyFrame w Bhp);exact(Older w Bbuf).
Qed.
End Qapb.
Module Qapc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamB Qal9 Qalb Qam8 Qnq Qal8 QJ Qaf QG QQ Qao QqT QaX QU QN QT QCh.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Example setter_decl:FLOOKUP Yh(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Import Qaox QS9 Qae.
Theorem YdyG {F}(start caller last:state 64 F)kind m address bytes buf len body ls rt ret
h hp out root sec live kinds vp vn end_:let args:=[Var Local m;address;panLang.Const bytes;Var Local buf;Var Local len]in(bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->vp<>n2w 0 ->vn<>n2w 0 ->YzV hp h kinds live vp vn ->Ymn caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YgL caller(w2n hp)(OutsideInterval(Ygy out) (w2n h)end_)live kinds ->exists next,Yo last next/\aligned 3 next/\w2n hp+40<=w2n next/\
forall w,Ygy out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yv2 live kinds w ->memory last w=memory caller w.
Proof.
intros args Width M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydl caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)as(handle& -> &Handle&Hm).
destruct(Ydl caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)as(ptr&_&Pointer&Vp).
destruct(Ydl caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)as(size&_&Size&Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as<-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as<-.
destruct(Ydl caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter setter_decl eq_refl eq_refl)as(k&_&Key&Klen).
injection Key as<-.
refine(YdxP start(set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret bytes Width
M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Klen Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
End Qapc.
Module Qapd.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamL QamC QamM Qal9 QalA Qal8 Qalb QBS QCh QalB QalD Qad QU QJ Qaf SiteTracker QQ QG Qaa Qao QN QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamD Qalg Qci Qapb Qapc QS9.
Theorem YdyH {F}(start en s caller last:state 64 F)body ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en ProofBatch0064.QamL.scalar_site s ->lreach ProofBatch0064.QamL.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->QJ.entry_call caller(strlit "mpt_set")
[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->forall h hp out root sec live kinds(buf:word 64)low,let end_:=w2n buf+96 in
let region:=OutsideInterval low(w2n h)end_ in
Ygy out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->end_<dimword 64 ->w2n h+16<=w2n buf ->end_<=w2n hp ->Ymn s h hp out root sec live kinds ->YgL s(w2n hp)region live kinds ->Y0l s h hp root sec live kinds(Y2g(w2n buf)96) ->forall w,Ygy out<=w2n w ->w2n w+8<=low ->low<=w2n h ->memory last w=memory s w.
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(Ydp8 start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)as(bytes&Width&Ptr&Len&Handle&New&Zone&Payload).
set(top:=Yab hp(n2w 40))in*.
destruct(Ydom top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz&Lnz&Ext).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
assert(Weaker:YgL caller(w2n top)(OutsideInterval(Ygy out)(w2n h)end_)live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor&Outside);split;[lia|exact Outside]. }
destruct(YdyG start caller last(Some(None,None))(strlit "mpt")
(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")body ls rt ret
h top out root sec live kinds hp(n2w bytes)end_(or_intror eq_refl)M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New
ltac:(unfold end_;lia)ltac:(lia)Weaker)as(next&Heap&Al&Grow&Words).
intros w Base Old Hlow;rewrite(Words w Base ltac:(lia)).
- apply(YdyF start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away);lia.
- intros ->;lia.
- intros(n&In&Offset);specialize(Nodes n In);lia.
Qed.
End Qapd.
Module Qape.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamN QamL QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qal9 QalA Qalb QCh QalB QalD QU QaC Qa0 Qhv Qac.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.QamL.scalar_site.
Import Q5h Qapd QamO.
Theorem YdyI {F}(start en s t:state 64 F)h out sec buf low:Ygy out<=low ->low<=w2n h ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YdpD s h out sec buf low ->evaluate(scalar,s)=(None,t) ->forall w,Ygy out<=w2n w ->w2n w+8<=low ->memory t w=memory s w.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away)Run.
destruct(Ydon _ _ _ _ _ _ _ Run)as(u&a&E1&R1& ->).
destruct(Ydon _ _ _ _ _ _ _ R1)as(v&b&E2&R2& ->).
destruct(Ydon _ _ _ _ _ _ _ R2)as(w&c&E3&R3& ->).
destruct(Ya3 _ _ _ _ R3)as(caller&Copy&Setter).
destruct(call_none _ _ _ _ Setter)as(body&ls&rt&ret&last&Enter&Exec& ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
intros addr Lo Hi;exact(YdyH start en s caller last body ls rt ret M B Outer At Route Site Enter Exec
h hp out root sec live kinds buf low Bound ltac:(lia)Nodes H Buf Cap Room Fit Graph Paths Away addr Lo Hi Start).
Qed.
End Qape.
Module Qapf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qape QS9.
Theorem YdyJ {F}(start en s t:state 64 F)h out buf low(YgZ:word 64):Ygy out<=w2n YgZ ->w2n YgZ+8<=low ->mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en Ytz s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->Ygy out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YdpD s h out(n2w 1)buf low ->evaluate(Ytz,s)=(None,t) ->memory t YgZ=memory s YgZ.
Proof.
intros Lo Hi M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
assert(Initial:YdpD s h out(n2w 1)buf low/\memory s YgZ=memory s YgZ)by auto.
refine(proj2(Ydy6 en s t(fun st=>YdpD st h out(n2w 1)buf low/\memory st YgZ=memory s YgZ)(path_mapped _ _ _ _ M Outer)Visit _ _ _ Initial Run)).
- intros a b E;change((YdpD(Yl a)h out(n2w 1)buf low/\memory(Yl a)YgZ=memory s YgZ) -> (YdpD(Yl b)h out(n2w 1)buf low/\memory(Yl b)YgZ=memory s YgZ));now rewrite E.
- intros st z At(Graph&Same)Ev.
pose proof(ProofBatch0064.QamP.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:Ya st(strlit "mpt")h)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H).
assert(Buffer:Ya st(strlit "vbuf")buf)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))At);exact Buf).
split;[exact(YdpE start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
rewrite(YdyI start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev YgZ Lo Hi);exact Same.
- intros caller z At((hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away) &Same)Ev.
destruct(call_none _ _ _ _ Ev)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start YdpG caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H. }
destruct(Ydrz start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow&Words).
split;[|change(memory last YgZ=memory s YgZ);rewrite(Words YgZ Lo ltac:(lia));[exact Same|intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia]].
pose proof(YdpA caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qapf.
Module Qapg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q5h QamO QamL QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QbJ QcA Qac Qal3 QaO Qtl QhC Qir Qci Qeq QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.QamL.scalar_site.
Import QamP.
Theorem YdyK {F}(en s t:state 64 F)p(P:state 64 F->Prop):mapped en ->lreach replay en Ytz s ->(forall a b,Yl b=Yl a ->P a ->P b) ->YRc Ytz s P scalar ->YRc Ytz s P YdpG ->P s ->lreach Ytz s p t ->ProofBatch0064.QamP.YdpI p=true ->P t.
Proof.
intros M Visit Same Insert Delete Initial At Mut.
assert(Atom:forall q,ProofBatch0064.QamP.YdpJ q=true ->YRc Ytz s P q).
{ intros q Leaf st u Reach Own Step;destruct(ProofBatch0064.QamP.YdpI q)eqn:Mark.
2:{ destruct q;cbn[ProofBatch0064.QamP.YdpJ]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as<-;exact Own.
- destruct v;try discriminate;destruct(YcY _ _ _ _ Step)as(x&_& ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In q(List.filter ProofBatch0064.QamP.YdpI(subs Ytz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.QamP.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ Reach Own Step)|exact(Delete _ _ Reach Own Step)]. }
assert(Bind:forall key sh f args tail(st u:state 64 F),Ydif f=true ->lreach Ytz s(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Reader Reach Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Yc2 _ _ _ _(Yc2 _ _ _ _(proj1 M)Visit)Reach)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.Qal3.Ydii f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own]. }
destruct(Ydop Ytz s P ProofBatch0064.QamP.YdpJ Ydif Same Atom Bind p t(proj1 ProofBatch0064.QamP.pass_checked)Initial At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
destruct(ProofBatch0064.QamP.YdpI q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.QamP.YdpI(subs Ytz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.QamP.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter ProofBatch0064.QamP.YdpI(subs ProofBatch0064.QamL.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite ProofBatch0064.QamP.scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[ProofBatch0064.QamP.YdpJ]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End Qapg.
Module Qaph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qape QS9 Qapg.
Theorem YdyL {F}(start en s t:state 64 F)h out buf low p:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start replay en ->lreach replay en Ytz s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->Ygy out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YdpD s h out(n2w 1)buf low ->lreach Ytz s p t ->ProofBatch0064.QamP.YdpI p=true ->YdpD t h out(n2w 1)buf low/\forall YgZ,Ygy out<=w2n YgZ ->w2n YgZ+8<=low ->memory t YgZ=memory s YgZ.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Path Mark.
assert(Initial:YdpD s h out(n2w 1)buf low/\forall YgZ,Ygy out<=w2n YgZ ->w2n YgZ+8<=low ->memory s YgZ=memory s YgZ)by auto.
refine(YdyK en s t p(fun st=>YdpD st h out(n2w 1)buf low/\forall YgZ,Ygy out<=w2n YgZ ->w2n YgZ+8<=low ->memory st YgZ=memory s YgZ)(path_mapped _ _ _ _ M Outer)Visit _ _ _ Initial Path Mark).
- intros a b E;change((YdpD(Yl a)h out(n2w 1)buf low/\forall YgZ,Ygy out<=w2n YgZ ->w2n YgZ+8<=low ->memory(Yl a)YgZ=memory s YgZ) -> (YdpD(Yl b)h out(n2w 1)buf low/\forall YgZ,Ygy out<=w2n YgZ ->w2n YgZ+8<=low ->memory(Yl b)YgZ=memory s YgZ));now rewrite E.
- intros st z At(Graph&Same)Ev.
pose proof(ProofBatch0064.QamP.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:Ya st(strlit "mpt")h)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H).
assert(Buffer:Ya st(strlit "vbuf")buf)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))At);exact Buf).
split;[exact(YdpE start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
intros YgZ Lo Hi;rewrite(YdyI start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev YgZ Lo Hi);exact(Same YgZ Lo Hi).
- intros caller z At((hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away) &Same)Ev.
destruct(call_none _ _ _ _ Ev)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start YdpG caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H. }
destruct(Ydrz start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow&Words).
split;[|intros YgZ Lo Hi;change(memory last YgZ=memory s YgZ);rewrite(Words YgZ Lo ltac:(lia));[exact(Same YgZ Lo Hi)|intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia]].
pose proof(YdpA caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qaph.
Module Qapi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX Qapf QamT QaEo Qam Qau Qaph QaM.
Theorem YdyM {F}(start en before:state 64 F)ws entryhp lo hi p:ProofBatch0064.QamP.YdpI p=true ->YdpR p=true ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en Y4w st ->clock before<clock st ->Yp4 en ws hi st) ->exists st fence h out buf,lreach replay en Y4w st/\clock before<clock st/\Yo st fence/\w2n fence<=w2n h/\
Ya before(strlit "mpt")h/\Ya before(strlit "vbuf")buf/\w2n buf+96<dimword 64/\w2n h+16<=w2n buf/\Ygy out<=hi/\YdpD before h out(n2w 1)buf(N.max(Ygy out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros Mark Target M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YdpZ en before p At Target)as(st&pc&ls&rt&val&z&Make&Enter&Run&a&als&art&ptr&t&BufAt&Alloc&Returns&Visit&Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs&_&_&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(YaE _ _ _ _(Yac _ _ _ _ Done))as End.
cbn[clock set_clock set_locals dec_clock set_var]in*;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence&Fp&_).
destruct(Ydwj start en st z Y4w YdpQ pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp(Yac _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &Hash&Graph&Paths&Rise&Nodes&Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in*.
destruct(YdpP start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp&Ptr&After).
pose proof(proj1 Graph)as Hg;change(Yo u(Yab h(n2w 16)))in Hg;change(Yo u hp)in Ptr;unfold Yo in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as<-.
set(buf:=Yab h(n2w 16))in*.
pose proof Graph as(_&_&Bound&Work&Live&_&_&_&_&_&_&_&Above).
set(low:=N.max(Ygy out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:YgL u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(YdnL u buf h low _ live kinds ltac:(lia)Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H&V&Cap&New&Grown&End&Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in*.
assert(Hfirst:Ya first(strlit "mpt")h)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:Ya first(strlit "vbuf")buf)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:YdpD first h out(n2w 1)buf low).
{ exists(Yab buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _(Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))Done);exact Hfirst.
- assert(Vb:Ya before(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))Done);exact Vfirst. }
destruct(YdyL start en first before h out buf low p M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done Mark)as(Gr&Wpass).
split;[exact Vb|split;[exact Cap|split;[exact Bound|split;[destruct Layout as(Sponge&_&_&_&HashRoom&_);specialize(HashRoom out Hash);unfold Ygy;lia|split;[exact Gr|]]]]].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge&_&_&_&HashRoom&_);specialize(HashRoom out Hash).
assert(WorkLo:Ygy out<=w2n addr)by(unfold Ygy;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n YG)with 2701132496 in Sponge;lia).
rewrite(Wpass addr WorkLo ltac:(unfold low;lia)).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.QamX.Ydpp start st Y4w YdpQ 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old&fp&sp&Arena&Ord).
unfold Yo in Fp;rewrite(proj1 Arena)in Fp;injection Fp as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.QamX.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(Ydpb(set_locals ls(dec_clock st))z old fp sp(ValWord h)Ms Arena Ord Run)addr AddrFloor Old)as Keep.
destruct Alloc as(vs2&_&Lookup2&_).
pose proof(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(Ybn4 vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qapi.
Module Qapj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX Qapf QamT QaEo Qam Qau Qaph QaM Qapi QS9.
Theorem YdyN {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en YdpG before ->
(forall st,lreach replay en Y4w st ->clock before<clock st ->Yp4 en ws hi st) ->QJ.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Const(n2w 0);Const(n2w 0)]pc ls rt ->evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->exists st fence hp next,lreach replay en Y4w st/\clock before<clock st/\Yo st fence/\Yo before hp/\Yo last next/\w2n fence<=w2n hp/\w2n hp<=w2n next/\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr/\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(YdyM start en before ws entryhp lo hi YdpG eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior)as(st&fence&h&out&buf&Make&Earlier&HpSt&Rise&Handle&Buf&Cap&Room&Work& (hp&root&live&kinds&End&Graph&Nodes&Paths&Away) &Old).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
destruct(Ydrz start before last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(Const(n2w 32))pc ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
(N.max(Ygy out)(w2n fence)) (N.le_max_l _ _)ltac:(pose proof Graph as(_&_&_&G&_);lia)M B Sites Site Enter Run Handle Graph ltac:(lia)End Paths)as(next&r&more&ks&Updated&Safe&Growth&Words).
exists st,fence,hp,next;split;[exact Make|split;[exact Earlier|split;[exact HpSt|split;[exact(proj1 Graph)|split;[exact(proj1 Updated)|split;[lia|split;[exact(proj1 Growth)|]]]]]]].
intros addr Lo Hi;split;[exact(Old addr Lo Hi)|apply Words;try lia].
- intros ->;lia.
- intros(n&In&Offset);specialize(Nodes n In);lia.
Qed.
End Qapj.
Module Qapk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX Qapf QamT QaEo Qam Qau Qaph Qapi QS9 Qapb Qapc QamD Qalg QaM.
Theorem YdyO {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en storage_insert_site before ->
(forall st,lreach replay en Y4w st ->clock before<clock st ->Yp4 en ws hi st) ->QJ.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]pc ls rt ->evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->exists st fence hp next,lreach replay en Y4w st/\clock before<clock st/\Yo st fence/\Yo before hp/\Yo last next/\w2n fence<=w2n hp/\w2n hp<=w2n next/\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr/\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(Y1H ProofBatch0064.QamL.scalar_mark ProofBatch0064.QamL.insert_mark replay en before storage_insert_site(proj1 ProofBatch0064.QamL.insert_in_scalar)At eq_refl)as(q&s&Mark&Scalar&Route).
assert(Seen:List.In q(List.filter ProofBatch0064.QamL.scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scalar)|exact Mark]).
rewrite(proj2 ProofBatch0064.QamL.insert_in_scalar)in Seen;destruct Seen as[<-|[]].
pose proof(YaE _ _ _ _(Yac _ _ _ _ Route))as Time.
destruct(YdyM start en s ws entryhp lo hi ProofBatch0064.QamL.scalar_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Scalar(fun st Mk E=>Prior st Mk ltac:(lia)))as(st&fence&h&out&buf&Make&Earlier&HpSt&Rise&Handle&Buf&Cap&Room&Work& (hp&root&live&kinds&End&Graph&Nodes&Paths&Away) &Old).
set(region:=OutsideInterval(N.max(Ygy out)(w2n fence))(w2n h)(w2n buf+96))in*.
destruct(Ydp8 start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away)as(bytes&Width&Ptr&Len&Hbefore&New&Zone&Payload).
set(top:=Yab hp(n2w 40))in*.
destruct(Ydom top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz&Lnz&Ext).
assert(Weaker:YgL before(w2n top)(OutsideInterval(Ygy out)(w2n h)(w2n buf+96))live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor2&Outside);split;[lia|exact Outside]. }
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
destruct(YdyG start before last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")pc ls rt ret
h top out root(n2w 1)live kinds hp(n2w bytes)(w2n buf+96)(or_intror eq_refl)M B Site Enter Run Hbefore Ptr Len Pnz Lnz Payload New ltac:(lia)ltac:(lia)Weaker)as(next&HpNext&Al&Inc&Frame).
exists st,fence,top,next;split;[exact Make|split;[lia|split;[exact HpSt|split;[exact(proj1 New)|split;[exact HpNext|split;[lia|split;[lia|]]]]]]].
intros addr Lo Hi;split.
- rewrite(YdyF start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away addr ltac:(lia)ltac:(lia));exact(Old addr Lo Hi).
- apply Frame;try lia;[intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia].
Qed.
End Qapk.
Module Qapl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qani Qakm.
 
Import QaoE QaoP QZ Qap0.
Theorem YdyP {F}(prior caller last:state 64 F)old_top fence row old hi:Ybd prior old_top old ->YaP caller fence row ->Yx row=Yx old ->hi<=w2n(Yx old) ->memaddrs last=memaddrs caller ->be last=be caller ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a/\memory last a=memory caller a) ->YaP last fence row.
Proof.
intros O R Addr Low Dom Byte Words.
assert(Head:w2n(Yx old)+88<=w2n old_top).
{ destruct O as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);lia. }
assert(Ready:Ybd caller old_top row).
{ apply(YdwP caller prior fence old_top row old(proj1 R)O);[|exact Addr].
intros off Cases;rewrite Addr;assert(E:w2n(Yx old+n2w off)%w=w2n(Yx old)+off)by(apply Yq;pose proof(w2n_lt old_top);destruct Cases;lia).
exact(proj1(Words(Yx old+n2w off)%w ltac:(lia)ltac:(destruct Cases;lia))). }
apply(Yeq caller last fence row R Dom Byte).
intros b n a Seg Cell;destruct(YduM caller old_top row b n a Ready Seg Cell)as(L&H).
exact(proj2(Words a ltac:(rewrite Addr in L;lia)H)).
Qed.
Theorem YdyQ {F}(prior caller last:state 64 F)old_top fence cache roots protect args pc ls rt ret hi:Yo prior old_top ->YzO cache roots protect prior ->YF5 cache roots protect fence caller ->hi<=w2n cache ->hi<=w2n roots ->code caller=Yh ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a/\memory last a=memory caller a) ->YF5 cache roots protect fence last.
Proof.
intros Hp(top&x&y&H&_&X&Y&_&_&Rx&Ry&_) (Alloc&r&q&A&B&W&Z&R&Q&Apart&P)L U C Enter Run Words.
unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split;[exact(YdxT caller last args pc ls rt ret _ C Alloc Enter Run)|].
exists r,q;split;[exact A|split;[exact B|split;[exact W|split;[exact Z|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(YdyP prior caller last old_top fence r x hi(proj1 Rx)R ltac:(congruence)ltac:(now rewrite X)D Byte Words).
- exact(YdyP prior caller last old_top fence q y hi(proj1 Ry)Q ltac:(congruence)ltac:(now rewrite Y)D Byte Words).
Qed.
End Qapl.
Module Qapm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX Qapf QamT QaEo Qam Qau Qaph QaM Qapi QS9 Qapj Qapk Qapl QanK QaoE Qap0 QaS.
Theorem YdyR {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret p args cache roots protect bound upper:
(p=YdpG \/p=storage_insert_site) ->YN p(strlit "mpt_set")args ->w2n ws<=w2n upper ->hi<=w2n cache ->hi<=w2n roots ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en Y4w st ->clock before<clock st ->Yp4 en upper hi st/\YzO cache roots protect st) ->QJ.entry_call before(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->YF5 cache roots protect bound before ->Yp4 en upper hi before ->YF5 cache roots protect bound last/\Yp4 en upper hi last.
Proof.
intros Choices Here WsUpper Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run Tables Reg.
assert(Narrow:forall st,lreach replay en Y4w st ->clock before<clock st ->Yp4 en ws hi st).
{ intros st Make Time;destruct(Prior st Make Time)as(((hp&H&R&Cap) &W) &_).
split;[exists hp;split;[exact H|lia]|intros addr L U;exact(W addr L ltac:(lia))]. }
assert(Actual:exists st fence hp next,lreach replay en Y4w st/\clock before<clock st/\Yo st fence/\Yo before hp/\Yo last next/\w2n fence<=w2n hp/\w2n hp<=w2n next/\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr/\memory last addr=memory before addr).
{ destruct Choices as[->| ->];destruct Here as(_& <-).
- exact(YdyN start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run).
- exact(YdyO start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run). }
destruct Actual as(st&fence&hp&next&Make&Earlier&Ptr&_&_&_&_&Words).
destruct(Prior st Make Earlier)as(((top&Top&FitTop&_) &_) &Pair).
unfold Yo in Ptr;rewrite Ptr in Top;injection Top as<-.
pose proof(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)At)as C.
split;[exact(YdyQ st before last fence bound cache roots protect args pc ls rt ret hi Ptr Pair Tables Cmin Rmin C Enter Run Words)|].
destruct Reg as(Alloc&Old);split;[exact(YdxT before last args pc ls rt ret _ C Alloc Enter Run)|].
intros addr L U;rewrite(proj2(Words addr L ltac:(lia)));exact(Old addr L U).
Qed.
End Qapm.
Module Qapn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamR QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamq Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Theorem YdyS {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->Ydrn start.
Proof.
intros M B Sites en s h out buf Outer Visit H Buf Cap Room caller t At(hp&root&live&kinds&Fit&Graph&Paths&Away)Run.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start YdpG caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiR _ _ _ _ _(proj1(proj2 ProofBatch0064.QamP.pass_checked))At);exact H. }
destruct(Yds1 start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow).
pose proof(YdpA caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96(Ygy out)Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|exact(conj End(conj Safe Clear))].
Qed.
End Qapn.
Module Qapo.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qanz Qao1 Qao5 Qao4 Qao3 Qeq.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qao6 QapQ QapU Qapm Qu7 QamR QapX QamG QamF Qalh QamO Qapn Qalf QaoE QbE Qai Qan QdD QbG Qvu Qch QCh QamP QamL.
Local Definition setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition account_writes(p:prog 64):Prop:=p=Ydou \/exists addr buf len,p=Qalh.account_insert_site addr buf len.
Local Lemma YdvL {F}(en caller:state 64 F)p args:lreach replay en p caller ->YN p(strlit "mpt_set")args ->
(p=YdpG \/p=storage_insert_site) \/account_writes p.
Proof.
intros Path Here;assert(Mark:setter_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(In:List.In p(List.filter setter_site(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]).
let ps:=eval vm_compute in(List.filter setter_site(subs replay))in change(List.In p ps)in In.
repeat destruct In as[<-|In];try contradiction;first[left;left;reflexivity|left;right;reflexivity|right;left;reflexivity|right;right;do 3 eexists;reflexivity].
Qed.
Theorem YdyT {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound p args pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybd en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybd en upper storage ->Yau storage=20 ->Yoz start en ws lo hi ->hi<=w2n(Yx storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->lchild replay en YDN copied ->lchild YDN copied YpD gate ->Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->lreach YpD gate p caller ->YN p(strlit "mpt_set")args ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach YpD gate q st ->clock last<clock st ->YdvQ en cache roots upper hi st) ->YF5 cache roots(YFE cache)bound caller ->Yp4 en upper hi caller ->YF5 cache roots(YFE cache)bound last/\Yp4 en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ First(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in*;lia).
assert(Prior:forall q st,q<>replay ->q<>YDN ->lreach replay en q st ->clock last<clock st ->YdvQ en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(Ydv7 en copied gate st q Copy New D1 D2 Path)T). }
destruct(YdvL en caller p args All Here)as[Storage|Account].
- eapply(YdyR start en caller last ws cache lo hi pc ls rt ret p args cache roots _ bound upper);try eassumption;try lia.
intros st Make T;destruct(Prior Y4w st ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair&I);exact(conj I Pair).
- apply(Ydy5 start en caller last cache roots upper hi bound(YFE cache)p args pc ls rt ret Account Here M B Sites En All Order);[|exact Enter|exact Run|exact Tables|exact Reg].
intros q st Path Mut T.
pose proof Layout as(Sp&_&_&Nib&Hash&_).
assert(Below:forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygy out<=hi)by(intros out H;specialize(Hash out H);unfold Ygy;lia).
assert(Items:forall x,lreach replay en YdsM x ->clock st<clock x ->exists r,Ya x(strlit "sw")(Yx r) /\Ybd x cache r/\Yau r=20).
{ intros x Item When;destruct(Prior YdsM x ltac:(discriminate)ltac:(discriminate)Item ltac:(lia))as(_&Words).
destruct(YdvC en x cache upper bs row storage hi _(path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor(or_introl eq_refl)Item Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en Y4M x ->clock st<clock x ->Yp4 en ws hi x/\YzO cache roots(YFE cache)x).
{ intros x Make When;destruct(Prior Y4M x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair& (top&Htop&Grow&Cap) &Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
destruct(Ydy1 start en st cache roots upper ws lo hi(YFE cache)q M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout(fun s Path=>YdiB copied s cache account_tail Cache(Ydv6 _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate)Path))
(fun out H=>N.le_trans _ hi(w2n cache) (Below out H)ltac:(lia))Order(fun ptr H=>N.le_trans _ hi(w2n cache) (Nib ptr H)ltac:(lia))Items Constructor Path Mut)as(h&out&Handle&HashOut&Graph).
exists h,out;split;[exact Handle|split;[exact(Below out HashOut)|split;[pose proof(Below out HashOut);lia|exact Graph]]].
Qed.
End Qapo.
Module Qapp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qapn Qch Qal3.
Local Example no_pass_in_mutations:List.filter ProofBatch0064.QamP.YdpH(subs ProofBatch0064.QamL.scalar_site)=[] /\
List.filter ProofBatch0064.QamP.YdpH(subs YdpG)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdyU {F}(start en s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->YdqE start ->reached QG.entry_call start replay en ->lreach replay en Ytz s ->evaluate(Ytz,s)=(None,t) ->exists h out buf,Ya t(strlit "mpt")h/\YdpC t h out(n2w 1)buf.
Proof.
intros M B P S Sites Registry Outer At Run.
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Frames).
destruct(Ydpy start en s ws hp lo hi Ytz M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At eq_refl)as(first&h&out&buf&Visit&Tail&H&Buf&Cap&Room&Init).
pose proof(YdyS start M B Sites en first h out buf Outer Visit H Buf Cap Room)as Delete.
destruct(YdpL start en first h out(n2w 1)buf M B Outer Visit H Buf Cap Room Delete)as(Atomic&Bind).
pose proof(ProofBatch0064.QamP.pass_checked)as(Check&MH&VH&Leaves).
pose proof(Ydop Ytz first(fun st=>YdpC st h out(n2w 1)buf)ProofBatch0064.QamP.YdpJ Ydif(fun a b=>ProofBatch0064.QamP.YdpK a b h out(n2w 1)buf)Atomic Bind _ _ Check Init Tail)as Status.
assert(Own:YdpC s h out(n2w 1)buf).
{ destruct Status as[(_&Done)|(q&u&Leaf&Reach&_&Route)];[exact Done|].
assert(Inside:List.In Ytz(List.filter ProofBatch0064.QamP.YdpH(subs q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity]).
destruct(ProofBatch0064.QamP.YdpI q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.QamP.YdpI(subs Ytz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[rewrite(proj1 no_pass_in_mutations)in Inside|rewrite(proj2 no_pass_in_mutations)in Inside];contradiction.
- destruct q;cbn[ProofBatch0064.QamP.YdpJ]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;try destruct v;try discriminate;cbn in Inside;contradiction. }
exists h,out,buf;split;[unfold Ya;rewrite(YeJ(strlit "mpt") (Ytz,s)(proj1(proj1(andb_true_iff _ _)MH))_ _ Run(or_introl eq_refl));cbn[snd];rewrite(YiR _ _ _ _ _ MH Tail);exact H|].
exact(Ydoo Ytz first(fun st=>YdpC st h out(n2w 1)buf)ProofBatch0064.QamP.YdpJ Ydif(fun a b=>ProofBatch0064.QamP.YdpK a b h out(n2w 1)buf)Atomic Bind _ Check s t Tail Own Run).
Qed.
End Qapp.
Module Qapq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamR QamP QamO Qamd QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qapn Qch Qapp QapW Qalg Qeq Qal3 Qae Qnq Qvi Qi3 QfR Qj1 Qax.
Local Abbreviation alloc_mark:=QapW.Ydy9.
Local Definition YdyV(p:prog 64):=match p with|Call _ f[Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Local Definition digest:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Definition following:=match Ydy7 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Example actual_digest:inside_mark alloc_mark YdyV replay=true/\List.filter alloc_mark(subs replay)=[Ydy7] /\
List.filter YdyV(subs following)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example digest_heap_checks:forallb(YaG alloc_mark writer_family)(functions guestAst)=true/\
forallb(YaG alloc_mark Yjn)(functions guestAst)=true/\
excludes_site alloc_mark Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qalc.
Theorem YdyW {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en digest caller ->exists before upper,lreach replay en Ydy7 before/\clock caller<clock before/\Yo before upper/\
forall h out root sec live kinds region,Ya before(strlit "mpt")h ->Ymn before h upper out root sec live kinds ->YgL before(w2n upper)region live kinds ->Ya caller(strlit "mpt")h/\Ymn caller h(Yab upper(n2w 32))out root sec live kinds/\
YgL caller(w2n(Yab upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct actual_digest as(Check&Marks&NoneAfter).
destruct(Y1H alloc_mark YdyV replay en caller digest Check At eq_refl)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter alloc_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq digest following))before digest caller)in Path.
destruct(Yl0 _ _ _ _ _ _ _ _ Path)as[(D&_)|(a&ls&rt&val&t&Enter&Alloc&_&Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D&_)|[Direct|(mid&_&Bad)]];[discriminate D| |].
2:{ assert(In:List.In digest(List.filter YdyV(subs following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_& ->)|(p&u&Edge&_)];[|inversion Edge].
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Reach.
destruct digest_heap_checks as(W&I&Init).
destruct(YB1 alloc_mark W I Init eq_refl eq_refl start before Ydy7 M B eq_refl Reach)as(base&Hp&_&Lim&_).
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(Ydl before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamQ.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as<-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in*;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|]]].
intros h out root sec live kinds region Handle Graph Paths.
destruct(YdkE(set_locals ls(dec_clock before))t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> &Grow&New&_).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
destruct(YdU(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q&_&_&_&_&Mem&_).
eapply(YdmR before _ h base _ out root sec live kinds region(fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
Theorem YdyX {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->YdqE start ->reached QG.entry_call start replay en ->lreach replay en digest caller ->exists h hp out root live kinds,Ya caller(strlit "mpt")h/\
Ymn caller h hp out root(n2w 1)live kinds.
Proof.
intros M B P S Sites Registry Outer At.
destruct(YdyW start en caller M B Outer At)as(before&upper&Path&_&Hp&After).
destruct(YdyA en before Path)as(first&Start&Run).
destruct(YdyU start en first before M B P S Sites Registry Outer Start Run)as(h&out&buf&Handle&hp&root&live&kinds&_&Graph&Paths&_).
pose proof(proj1 Graph)as Hg;unfold Yo in Hg,Hp;rewrite Hg in Hp;injection Hp as<-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H&Updated&_).
do 6 eexists;exact(conj H Updated).
Qed.
End Qapq.
Module Qapr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX Qapf QamT QaEo Qam Qau.
Theorem YdyY {F}(start en before:state 64 F)ws entryhp lo hi:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en Ydy7 before ->
(forall st,lreach replay en Y4w st ->clock before<clock st ->Yp4 en ws hi st) ->exists st fence h out buf,lreach replay en Y4w st/\clock before<clock st/\Yo st fence/\w2n fence<=w2n h/\
Ya before(strlit "mpt")h/\YdpD before h out(n2w 1)buf(N.max(Ygy out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YdyB en before At)as(st&pc&ls&rt&val&z&Make&Enter&Run&a&als&art&ptr&t&BufAt&Alloc&Returns&Visit&Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs&_&_&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(evaluate_clock _ _ _ _ Done)as End.
cbn[clock set_clock set_locals dec_clock set_var]in*;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence&Fp&_).
destruct(Ydwj start en st z Y4w YdpQ pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp(Yac _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &Hash&Graph&Paths&Rise&Nodes&Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in*.
destruct(YdpP start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp&Ptr&After).
pose proof(proj1 Graph)as Hg;change(Yo u(Yab h(n2w 16)))in Hg;change(Yo u hp)in Ptr;unfold Yo in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as<-.
set(buf:=Yab h(n2w 16))in*.
pose proof Graph as(_&_&Bound&Work&Live&_&_&_&_&_&_&_&Above).
set(low:=N.max(Ygy out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:YgL u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(YdnL u buf h low _ live kinds ltac:(lia)Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H&V&Cap&New&Grown&End&Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in*.
assert(Hfirst:Ya first(strlit "mpt")h)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:Ya first(strlit "vbuf")buf)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:YdpD first h out(n2w 1)buf low).
{ exists(Yab buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _(Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold Ya;rewrite(YeJ(strlit "mpt")(Ytz,first)(proj1(proj1(andb_true_iff _ _)(proj1(proj2 ProofBatch0064.QamP.pass_checked))))_ _ Done(or_introl eq_refl));exact Hfirst.
- split;[exact(YdyC start en first before h out buf low M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done)|].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge&_&_&_&HashRoom&_);specialize(HashRoom out Hash).
assert(WorkLo:Ygy out<=w2n addr)by(unfold Ygy;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n YG)with 2701132496 in Sponge;lia).
rewrite(YdyJ start en first before h out buf low addr WorkLo ltac:(unfold low;lia)M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.QamX.Ydpp start st Y4w YdpQ 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old&fp&sp&Arena&Ord).
unfold Yo in Fp;rewrite(proj1 Arena)in Fp;injection Fp as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.QamX.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(Ydpb(set_locals ls(dec_clock st))z old fp sp(ValWord h)Ms Arena Ord Run)addr AddrFloor Old)as Keep.
destruct Alloc as(vs2&_&Lookup2&_).
pose proof(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(Ybn4 vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qapr.
Module Qaps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QapW QamQ Q5h Qamk Qamj Qal9 Qalb QCh QalB QalD QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Open Scope N_scope.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qapp QapW Qalg Qeq Qal3 Qae Qnq Qvi Qi3 QfR Qj1 Qax Qapq Qalc.
Theorem YdyZ {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Qapq.digest caller ->exists before upper,lreach replay en Ydy7 before/\clock caller<clock before/\Yo before upper/\memory caller=memory before/\
forall h out root sec live kinds region,Ya before(strlit "mpt")h ->Ymn before h upper out root sec live kinds ->YgL before(w2n upper)region live kinds ->Ya caller(strlit "mpt")h/\Ymn caller h(Yab upper(n2w 32))out root sec live kinds/\
YgL caller(w2n(Yab upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct Qapq.actual_digest as(Check&Marks&NoneAfter).
destruct(Y1H QapW.Ydy9 Qapq.YdyV replay en caller Qapq.digest Check At eq_refl)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter QapW.Ydy9(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Qapq.digest Qapq.following))before Qapq.digest caller)in Path.
destruct(Yl0 _ _ _ _ _ _ _ _ Path)as[(D&_)|(a&ls&rt&val&t&Enter&Alloc&_&Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D&_)|[Direct|(mid&_&Bad)]];[discriminate D| |].
2:{ assert(In:List.In Qapq.digest(List.filter Qapq.YdyV(subs Qapq.following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_& ->)|(p&u&Edge&_)];[|inversion Edge].
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Reach.
destruct Qapq.digest_heap_checks as(W&I&Init).
destruct(YB1 QapW.Ydy9 W I Init eq_refl eq_refl start before Ydy7 M B eq_refl Reach)as(base&Hp&_&Lim&_).
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(Ydl before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamQ.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as<-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in*;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[|]]]].
{ destruct(YdU(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q&_&_&_&_&Mem&_);exact Mem. }
intros h out root sec live kinds region Handle Graph Paths.
destruct(YdkE(set_locals ls(dec_clock before))t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> &Grow&New&_).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
destruct(YdU(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q&_&_&_&_&Mem&_).
eapply(YdmR before _ h base _ out root sec live kinds region(fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
End Qaps.
Module Qapt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX.
Import alignment.
Import Qapq QaoY QanH QaoV QaI.
Import lemmas.
Import Qapr Qaps QaoP Qas QZ.
Theorem Ydya {F}(start en caller:state 64 F)ws entryhp lo hi:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en Qapq.digest caller ->
(forall st,lreach replay en Y4w st ->clock caller<clock st ->Yp4 en ws hi st) ->exists st fence h hp out root live kinds,lreach replay en Y4w st/\clock caller<clock st/\Yo st fence/\
Ya caller(strlit "mpt")h/\Ymn caller h hp out root(n2w 1)live kinds/\
(forall n,live n ->w2n fence<=w2n n) /\forall row old,Ybd caller hp row ->Ybd st fence old ->Yx row=Yx old ->hi<=w2n(Yx old) ->forall a,YBZ caller h hp root(n2w 1)live kinds a ->YDI hp row a.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YdyZ start en caller M B Outer At)as(before&top&Path&Time&Hp&Mem&After).
destruct(YdyY start en before ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Path(fun st Make Earlier=>Prior st Make ltac:(lia)))as(st&fence&h&out&buf&Make&Earlier&Fp&Hfloor&Handle& (hp&root&live&kinds&_&Graph&Nodes&Paths&_) &Words).
pose proof(proj1 Graph)as Hg;unfold Yo in Hg,Hp;rewrite Hg in Hp;injection Hp as<-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H&Updated&Zone).
assert(NodesAbove:forall n,live n ->w2n fence<=w2n n)by(intros n Nn;specialize(Nodes n Nn);lia).
destruct(proj1(Prior st Make ltac:(lia)))as(base&Fbase&EarlierHp&Cap).
unfold Yo in Fp;rewrite Fp in Fbase;injection Fbase as<-.
exists st,fence,h,(Yab hp(n2w 32)),out,root,live,kinds;split;[exact Make|split;[lia|split;[exact Fp|split;[exact H|split;[exact Updated|split;[exact NodesAbove|]]]]]].
intros row old Current Old Addr Above.
assert(Head:w2n(Yx old)+88<=w2n fence).
{ destruct Old as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);lia. }
assert(R:Ybd caller fence row).
{ apply(YdwP caller st _ fence row old Current Old);[|exact Addr].
intros off Cases;rewrite Addr,Mem;apply Words;rewrite Yq by(pose proof(w2n_lt fence);destruct Cases;lia);destruct Cases;lia. }
apply(Ydwg caller caller fence row h _ out root(n2w 1)live kinds R ltac:(change(w2n YG)with 2701132496 in Space;lia)Hfloor(aligned_align _ _)Updated NodesAbove).
intros n Nn K key len Key Len addr Cell;pose proof(proj1(proj2 Zone n Nn K key len Key Len addr Cell))as G;exact(N.le_trans _ _ _(N.le_max_r _ _)G).
Qed.
End Qapt.
Module Qapu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamO QamL QamQ Q5h Qamk Qamj Qamh QXs QM0 Qal9 Qal8 Qamp Qalb QCh QalB QalD QbE Qai QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QU Qci Qad.
Import Qamu QamM Qch Qhv Qtl QamP.
Open Scope N_scope.
Import QapV Qab Qac.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QapX QapW QamR QapY Qaob Qalz Qan Qae Qu7 Qaky QamX.
Import alignment.
Import Qapq QaoY QanH QaoV QaI.
Import lemmas.
Import Qapr Qaps QaoP Qas QanK Qapt Qcp.
Theorem Ydyb {F}(start en caller:state 64 F)ws entryhp lo hi(cache roots upper:word 64)protect:w2n upper<=w2n cache ->hi<=w2n cache ->hi<=w2n roots ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yz ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->lreach replay en Qapq.digest caller ->
(forall st,lreach replay en Y4w st ->clock caller<clock st ->Yp4 en ws hi st/\YzO cache roots protect st) ->exists h hp out root live kinds,Ya caller(strlit "mpt")h/\Ymn caller h hp out root(n2w 1)live kinds/\
(forall n,live n ->w2n upper<=w2n n) /\forall row,Ybd caller hp row ->(Yx row=cache \/Yx row=roots) ->forall a,YBZ caller h hp root(n2w 1)live kinds a ->YDI hp row a.
Proof.
intros Cbound Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(Ydya start en caller ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At(fun st Make Time=>proj1(Prior st Make Time)))as(st&fence&h&hp&out&root&live&kinds&Make&Time&Fp&Handle&Graph&Nodes&Separated).
destruct(Prior st Make Time)as(_&base&r&peer&Hp&_&A&D&_&_&R&Q&_).
assert(Bound:w2n upper<=w2n base).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A in Cbound;lia. }
unfold Yo in Fp,Hp;rewrite Fp in Hp;injection Hp as<-.
exists h,hp,out,root,live,kinds;split;[exact Handle|split;[exact Graph|split;[intros n In;specialize(Nodes n In);lia|]]].
intros row Current[Addr|Addr];[apply(Separated row r Current(proj1 R));congruence|| (rewrite A;exact Cmin)|apply(Separated row peer Current(proj1 Q));congruence|| (rewrite D;exact Rmin)].
Qed.
End Qapu.
Module Qapv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import QaB QT QU QaO7 Qam QdI QaL QH2 QaZ QeA QQ Qaf QJ Qyk Qfu QN QFB Qi6.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YbGp:=(Yi guestFn_mpt_root).
Local Abbreviation YcqN:=(Yi guestFn_node_hash).
Local Example replay_hash_decl:FLOOKUP Yh(strlit "node_hash")=Some([(strlit "node",One)],(YcqN,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydyc {F}(s t:state 64 F)dst ret(frame:state 64 F->Prop):code s=Yh ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall before after, (forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory after a=memory before a) ->globals after=globals before ->memaddrs after=memaddrs before ->be after=be before ->frame before ->frame after) ->
(forall entry final value handle root,reached YbGp s YcqN entry ->Ya s(strlit "m")handle ->memory s handle=Word root ->root<>n2w 0 ->Ya entry(strlit "node")root ->entry=set_locals(locals entry)(dec_clock(set_var(strlit "root")(ValWord root)s)) ->evaluate(YcqN,entry)=(Some(panSem.Return value),final) ->frame s ->frame final) ->frame s ->evaluate(YbGp,s)=(Some(panSem.Return ret),t) ->frame t.
Proof.
intros Code Out Fit Frame Hash Own Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&last&Read&_&Visit&Tail&Outer).
destruct(YcFR s v Read)as(handle&root&Handle&Root& ->).
destruct(decide(root=n2w 0))as[Zero|Nonzero].
- subst root;destruct(empty_index_root_around s t handle dst ret Code Handle Root Out Fit Run)as(Globals&Keep);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);exact(Frame s t Keep Globals D Byte Own).
- set(entry:=set_var(strlit "root")(ValWord root)s)in*.
assert(RootWord:Ya entry(strlit "root")root).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(NotZero:bool_decide(root=n2w 0)=false).
{ destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
lazymatch type of Tail with evaluate(Seq ?first ?rest,_)=_=>set(test:=first)in*end.
assert(Test:evaluate(test,entry)=(None,entry)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite RootWord;cbn[ValWord asm.word_cmp];rewrite NotZero;reflexivity. }
assert(Path:reached YbGp s nonempty_root_hash entry).
{ eapply reached_child;[exact Visit|apply seq_right_run;exact Test]. }
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,Test in Tail.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Path Tail)as(vs&body&ls&rt&value&z&finish&Args&Found&At&Digest&_&CopyAt&CopyTail&End).
pose proof(YP _ _ Code _ _ Path)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C replay_hash_decl Found)as ->.
cbn[extra.OPT_MMAP eval]in Args;rewrite RootWord in Args;injection Args as<-.
unfold lookup_code in Found;rewrite C,replay_hash_decl in Found;destruct(_&&_)%bool in Found;[injection Found as<- _|discriminate Found].
pose proof(Hash _ _ _ handle root At Handle Root Nonzero ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)eq_refl Digest Own)as Oz.
lazymatch type of CopyTail with evaluate(Seq ?copy ?last,?following)=_=>set(after:=following)in*;destruct(YaD copy last after finish ret eq_refl CopyTail)as(mid&Copy&Ret)end.
destruct(Yl7 mid finish(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
assert(O:Ya after(strlit "out")dst).
{ unfold after,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out. }
pose proof(YP _ _ Code _ _ CopyAt)as Co.
pose proof(QeA.copy_call_range after mid(Var Local(strlit "out")) (Var Local(strlit "h"))
(panLang.Const(n2w 32))dst 32 Co O eq_refl eq_refl Fit Copy)as Keep.
lazymatch type of Copy with evaluate(?call,_)=_=>pose proof(Qi6.globals_check_sound _ YAP call eq_refl after mid None Co Copy)as Globals end.
rewrite Outer,End.
apply(Frame z).
+intros a Low;change(memory mid a=memory after a);apply Keep;exact Low.
+exact Globals.
+exact(proj1(evaluate_invariants _ _ _ _ Copy)).
+exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))).
+exact Oz.
Qed.
End Qapv.
Module Qapw.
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
Import QaTQ QaTR QaSS QaT5 QaSk QPG Qcd Qau Qmx Qj9 QnL Qfz QaSQ QfT QaSO Qir Qaez QBS QS9.
Theorem Ydyd {F}(s t:state 64 F)hp sp frames live kinds:mapped s ->Y8 s ->Ymk s sp frames ->YKe s hp live kinds ->Ycf0 s frames hp live kinds ->Yb5 s Yc9 Yc8 YG ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Frames Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbL)(panLang.Const(n2w 0)))YiB,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(YiB,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfT YiB eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(YdRZ(dec_clock s)u hp sp q rest live kinds M Arena Pack Pool Frames Layout Run)as(after&ptr&next&Pa&Po&Fs&Grow&Old).
assert(Mu:mapped u)by(exact(YQ _(dec_clock s)_ _ Run M)).
assert(Au:Y8 u)by(exact(YbGl(dec_clock s)u None M Arena Run Logic.I)).
assert(Lu:Yb5 u Yc9 Yc8 YG)by(exact(YcfX(dec_clock s)u(proj1 M)Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Low End Outside;rewrite(IH(clock u)Short u t next ptr after eq_refl Mu Au Pa Po Fs Lu E a Low ltac:(lia)Outside);exact(Old a Low End Outside).
Qed.
End Qapw.
Module Qapx.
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
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qam Qmt QcX Qa8G Q5q Qda Qay QlM.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a& ->);destruct(Y _ eq_refl)as(b& ->);intros[= <- <-];exists a,b;auto.
Qed.
Import Qa0L.
Theorem Ydye {F} root(start s t:state 64 F)node ret:mapped start ->reached root start(Yi guestFn_node_rlp)s ->Ya s(strlit "node")node ->memory s node=panSem.Word(n2w 0) ->memory s(node+n2w 8)%w=panSem.Word(n2w 0) ->evaluate(Yi guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->False.
Proof.
intros M At Nd EmptyTag EmptyCache E;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
pose proof(Yzj s node 8(n2w 0)v Nd EmptyCache Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y5B entry last g early later ret eq_refl Run)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")(n2w 0))by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as<-.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>destruct(YaD test _ entry last ret eq_refl More)as(u&Test&Tail)end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
lazymatch type of Test with context[if is_wf_shape _ _ then ?x else None]=>change(if is_wf_shape(structs entry)One then x else None)with(eval entry(Ykp 0))in Test end.
destruct(eval entry(Ykp 0))as[val|]eqn:ReadTag;[|discriminate Test].
assert(V:val=ValWord(n2w 0))by(apply(Yzj entry node 0 _ val N);[rewrite(proj1 WORD_ADD_0);exact EmptyTag|exact ReadTag]).
rewrite V in Test.
change(evaluate(Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)],entry)=(None,u))in Test.
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(extra.OPT_MMAP _ _)eqn:A;[|discriminate Test].
change(code entry)with(code s)in Test;rewrite C in Test;unfold lookup_code in Test;rewrite mpt_fail_lookup in Test.
destruct(_&&_)%bool;[|discriminate Test];destruct(clock entry=?0);[discriminate Test|];rewrite fix_clock_evaluate in Test.
lazymatch type of Test with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]z]eqn:B end;[destruct r|];try discriminate Test;eapply Ya7v;exact B.
Qed.
End Qapx.
Module Qapy.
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
Import QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qab QBS QS9 Qapw QaTR QaST.
Theorem Ydyf {F}(s t:state 64 F)hp live kinds node ret:mapped s ->Y8 s ->YKe s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "node")node ->evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a.
Proof.
intros M Arena Pool In NonHash Lay Node Run.
pose proof Pool as(Hp&Blocks&Graph&Floor&_).
pose proof Arena as(p&fp&sp& (P&_) &_&Cap&_);unfold Yo in Hp;rewrite Hp in P;injection P as<-.
pose proof(YdRQ s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=Yn5(kinds node))in Tag;subst k.
destruct(Ycep _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) (reached_root _ _)Run)as(fr&head&post&next&At&Loop&Stack&Next&Data&Cur&Child&Old&Exit&Ar&next' &Next' &Grow).
unfold Yo in Next;rewrite Next in Next';injection Next' as<-.
pose proof(YdRR s head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Ycf0 head[fr]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
pose proof(Ydyd head post next fr[fr]live kinds(path_mapped _ _ _ _ M At)Ar Stack PH Frames(YcfW s head _(proj1 M)At Lay)Loop)as Keep.
intros a A B C;rewrite Exit,(Keep a A ltac:(lia)C);exact(Old a B).
Qed.
End Qapy.
Module Qapz.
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
Import QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qab QBS QS9 Qapw QaTR QaST.
Import Qapx Qapy QaOM QaS Qdk QbH ProtectedGlobal Qa2.
Theorem Ydyg {F} root(start s t:state 64 F)hp live kinds node ret:mapped start ->reached root start(Yi guestFn_node_rlp)s ->Y8 s ->YKe s hp live kinds ->live node ->Ya s(strlit "node")node ->Yb5 s Yc9 Yc8 YG ->evaluate(Yi guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yo t next/\
w2n hp<=w2n next<=w2n Yz/\Yb5 t Yc9 Yc8 YG/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout Run.
pose proof Pool as(Hp&_);pose proof Arena as(h&fp&sp& (H&_) &_&Cap&_);unfold Yo in Hp;rewrite Hp in H;injection H as<-;change(w2n hp<=w2n Yz)in Cap.
destruct(YcVb root start s t node ret M At Nd Run)as(ptr&len& -> &Arms).
destruct Arms as[(Mem&G&D)|(en&z&rv&Ent&N&Same&Miss&Fill&Mem&G&D)].
- exists ptr,len,hp;split;[reflexivity|split;[unfold Yo;now rewrite G|split;[lia|split;[unfold Yb5 in*;now rewrite G|intros;now rewrite Mem]]]].
- pose proof(path_mapped _ _ _ _ M Ent)as Me.
assert(Floor:YaJ(w2n hp)(globals en))by(rewrite Same;exists hp;repeat first[assumption|split|lia]).
destruct(YpQ _(YsP _)_(Yce4 _)_ Yce3 en z _ Me Floor Fill Logic.I)as(next&Hn&Grow&Bound).
assert(Lay:Yb5 en Yc9 Yc8 YG)by(now rewrite Same).
assert(Tag:memory s node<>panSem.Word(n2w 0)).
{ intro T;rewrite Same in Miss;exact(Ydye root start s t node _ M At Nd T Miss Run). }
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory z a=memory en a).
{ apply(Ydyf en z hp live kinds node rv Me);try assumption;rewrite Same;assumption. }
exists ptr,len,next;split;[reflexivity|split;[unfold Yo;now rewrite G|split;[lia|split]]].
+unfold Yb5;rewrite G;destruct Lay as(St&Pad&A&P&H1&H2).
split;[|split;[|auto]].
*rewrite(YbI _ _(Ybx(strlit "keccak_st")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)en z _(proj1 Me)Fill);exact St.
*rewrite(YbI _ _(Ybx(strlit "keccak_pad")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)en z _(proj1 Me)Fill);exact Pad.
+intros a A B C;rewrite Mem,(Keep a A B C),Same;reflexivity.
Qed.
End Qapz.
Module Qaq0.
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
Import QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qab QBS QS9 Qapw QaTR QaST QaYt QaOI QeA Qyk QaN QaOJ QbI QaL Qa8h Q4g QaS QaNq QFB QaG.
Theorem Ydyh {F}(s t:state 64 F)a node dst len ret:code s=Yh ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->a<>(node+n2w 24)%w ->w2n YG<=w2n a ->w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len AwayNode S Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(YhL _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbK u v _(Var Local(strlit "h"))_ dst(Ybe u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yl7 v t _ _ _ Dv Done)as[-> ->].
change(memory v a=memory s a);rewrite Away by exact AwayNode.
exact(Ybmp s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
Theorem Ydyi {F}(s t:state 64 F)a node hp ptr len ret:code s=Yh ->Yb5 s Yc9 Yc8 YG ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->a<>(node+n2w 24)%w ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair AwayNode S Base E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdU(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en Yc9 Yc8 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc9));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc8));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ydyh en fin a node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len AwayNode S Base ltac:(pose proof(w2n_lt Yz);lia)Tail)as K.
change(memory fin a=memory s a);rewrite K;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qaq0.
Module Qaq1.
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
Import QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qab QBS QS9 Qapw QaTR QaST QaYt QaOI QeA Qyk QaN QaOJ QbI QaL Qa8h Q4g QaS QaNq QFB QaG Qaf QH2 Qapz Qaq0 QaSh.
Theorem Ydyj {F}(root:prog 64)(start s t:state 64 F)hp live kinds node ret:mapped start ->reached root start YcVV s ->Y8 s ->YKe s hp live kinds ->live node ->Ya s(strlit "node")node ->Yb5 s Yc9 Yc8 YG ->evaluate(YcVV,s)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_rlp")=Some([(strlit "node",One)],(Yi guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ydyg root start en z hp live kinds node val M Enter Arena Pool In N Layout Run)as(ptr&len&next& -> &Hp&Grow&Scratch&First).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
intros a Lo Hi Apart.
assert(Away:a<>(node+n2w 24)%w).
{ intros ->;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_&Blocks&_);pose proof(proj1 Blocks node In);pose proof(YoY(kinds node)).
rewrite Yq;pose proof(w2n_lt hp);lia. }
change(memory last a=memory en a).
rewrite(Ydyi after last a node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp(proj2 Grow)Na eq_refl Away Lo ltac:(lia)Tail).
exact(First a Lo Hi Apart).
Qed.
End Qaq1.
Module Qaq2.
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
Import QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qab QBS QS9 Qapw QaTR QaST QaYt QaOI QeA Qyk QaN QaOJ QbI QaL Qa8h Q4g QaS QaNq QFB QaG Qaf QH2 Qapz Qaq0 QaSh Qaq1 Qqo.
Theorem Ydyk {F}root(start s t:state 64 F)hp live kinds node ret:mapped start ->reached root start(Yi guestFn_node_hash)s ->Y8 s ->YKe s hp live kinds ->live node ->Ya s(strlit "node")node ->Yb5 s Yc9 Yc8 YG ->evaluate(Yi guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Lay E a A B C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzj s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity).
assert(Next:reached root start YcVV en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(Ydyj root start en last hp live kinds node ret M Next Arena Pool In
ltac:(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd)Lay Run a A B C).
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;reflexivity.
Qed.
End Qaq2.
Module Qaq3.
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
Import QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qab QBS QS9 Qapw QaTR QaST.
Import Qapx Qapy QaOM QaS Qdk QbH ProtectedGlobal Qa2.
Definition Ydyl:=Yqn(Yqn Yce2(strlit "_node_rlp_fill")) (strlit "node_rlp").
Local Example digest_floor_check:arena_check Ydyl(Yi guestFn_node_hash)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydym {F}(s t:state 64 F)low ret:mapped s ->YaJ low(globals s) ->evaluate(Yi guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros M A R;assert(Env:@YsC(YaJ low)F Ydyl).
{ unfold Ydyl;apply YCP;[apply YsP|];apply YCP;[apply YsP|apply Yce4]. }
exact(YpQ _(YsP low)_ Env _ digest_floor_check s t _ M A R Logic.I).
Qed.
End Qaq3.
Module Qaq4.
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
Import QT QN QQ Qab QU QBS QS9 Qau Qcd Qan QaS Qapv Qaq2 Qaq3.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem Ydyn {F}(s t:state 64 F)h hp node dst live kinds floor(keep:word 64->Prop)ret:mapped s ->Y8 s ->YKe s hp live kinds ->(node=n2w 0 \/live node) ->Ya s(strlit "m")h ->memory s h=Word node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->Yb5 s Yc9 Yc8 YG ->YaJ floor(globals s) ->
(forall a,keep a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) /\w2n YG<=w2n a/\w2n a+8<=w2n hp/\~Yv2 live kinds a) ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YaJ floor(globals t) /\forall a,keep a ->memory t a=memory s a.
Proof.
intros M Arena Pool Live Handle Root Out Fit Lay Alloc Sep E.
refine(Ydyc s t dst ret(fun u=>YaJ floor(globals u) /\forall a,keep a ->memory u a=memory s a)
(proj1 M)Out Fit _ _(conj Alloc(fun _ _=>eq_refl))E).
- intros before after Words G _ _(A&Old);split;[now rewrite G|intros a K;rewrite Words by exact(proj1(Sep a K));exact(Old a K)].
- intros en fin value handle root At Hm R NZ N Same Run _.
unfold Ya in Handle,Hm;rewrite Handle in Hm;injection Hm as<-;rewrite Root in R;injection R as<-.
destruct Live as[Z|In];[contradiction|].
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M At)).
split.
+apply(Ydym en fin floor value Me);[rewrite Same;exact Alloc|exact Run].
+intros a K;destruct(Sep a K)as(_&A&B&C).
rewrite(Ydyk(Yi guestFn_mpt_root)s en fin hp live kinds node value M At
ltac:(rewrite Same;exact Arena)ltac:(rewrite Same;exact Pool)In N ltac:(rewrite Same;exact Lay)Run a A B C),Same;reflexivity.
Qed.
End Qaq4.
Module Qaq5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qae QBS QS9 Qau Qcd Qan QaS Qaq4 Qaon QanH Qani Qal9 Qal7 QaP Qcp QeQ QaoV Qas Qaq Qa3 Qaw QaSh.
Open Scope N_scope.
Import QhC Qaky QanP Qan5 Qnq Qao SiteTracker QJ Qfb QdT Qad Qbw Qab.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yi guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\YeH(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qaq5.
Module Qaq6.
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
Import QT QN QJ Qax Qad Qcd Qan QG Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbj Qkc Qcd Qav Qgu Qqs Qj1 Qix Qcw Qai Qau QbE QcG QfR.
Local Definition Ydyo(p:prog 64):=match p with|Dec k _(panLang.Load _ _) (Seq(If _ _ _) (DecCall _ _ name _ _))=>bool_decide(k=strlit "root" /\name=strlit "node_hash")
|_=>false end.
Example early_root_exclusion:forallb(YaG Ydyo YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydyp {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site Ydyo YJx a=true ->Ydyo p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_root_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ydyq {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ydyo p=true ->reached QG.entry_call s p u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(Ydyp Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ydyp Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ydyp YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Local Example root_arena_exclusions:forallb(YaG Ydyo Yl4)(functions guestAst)=true/\
forallb(YaG Ydyo Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydyr {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start(Yi guestFn_mpt_root)s ->Y8 s/\Yb5 s Yc9 Yc8 YG.
Proof.
intros M B U P R;split;[|exact(Ydyq start s(Yi guestFn_mpt_root)M B eq_refl R)].
destruct root_arena_exclusions as(A&I).
refine(YkO Ydyo start s(Yi guestFn_mpt_root)0 A I eq_refl eq_refl _ _ _ M B U P eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qaq6.
Module Qaq7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qae QBS QS9 Qau Qcd Qan QaS Qaq4 Qaon QanH Qani Qal9 Qal7 QaP Qcp QeQ QaoV Qas Qaq Qa3 Qaw QaSh.
Open Scope N_scope.
Import QhC Qaky QanP Qan5 Qnq Qao SiteTracker QJ Qfb QdT Qad Qbw Qab.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yi guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\YeH(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qaq5 QanL QanM QanN.
End Qaq7.
Module Qaq8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qae QBS QS9 Qau Qcd Qan QaS Qaq4 Qaon QanH Qani Qal9 Qal7 QaP Qcp QeQ QaoV Qas Qaq Qa3 Qaw QaSh.
Open Scope N_scope.
Import QhC Qaky QanP Qan5 Qnq Qao SiteTracker QJ Qfb QdT Qad Qbw Qab.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yi guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\YeH(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qaq5 QanL QanM QanN.
Import Parameters.
Import QcR Qaq6 Qaq7 QG QbE Qai Qaa.
End Qaq8.
Module Qaq9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamE Qalh Qalf Q5h QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QbJ Qac Qal3 Qa0 Qeq Qalg Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamF QapB QapC Qap4 Qap8 QapF Qamx QapH Qhv QanN Qamw Qch QbE Qai Qan QdD Qvu QbG Qjg QaVI Qakw QCh QapJ QapM Qan0 Qas QaM QapN QapO QapP QanK Qaky Qu7 Qae QaoV QanH Qani Qal9 Qad Qalb Qcp QaI Qab.
Theorem Ydys {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect ls rt:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yz ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->
(forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->Ya caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygy out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YdsM x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yx row) /\Ybd x cache row/\Yau row=20) ->
(forall st,lreach replay en Y4M st ->clock caller<clock st ->Yp4 en ws hi st/\YzO cache roots protect st) ->lreach replay en Ydxy caller ->QJ.entry_call caller(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")](Yi guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in
exists h hp out root live kinds,Ya body(strlit "m")h/\Ymn body h hp out root(n2w 1)live kinds/\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaP body hp row ->(Yx row=cache \/Ya caller(strlit "new_roots")(Yx row)) ->forall w,YBZ body h hp root(n2w 1)live kinds w ->YDI hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter body.
destruct(Ydxz en caller At)as(s&Visit&Path&Mark).
pose proof(YaE _ _ _ _(Yac _ _ _ _ Path))as Time.
destruct(Ydxd start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit(fun st Make Prior=>History st Make ltac:(lia)))as(h&out&Handle&Hash&Graph).
pose proof(Ydxx start en s caller cache roots upper h out(n2w 1)_ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj2 ProofBatch0064.QamF.account_checked)Path);exact Handle).
destruct(Ydy0 en caller cache roots upper h out _ ls rt(path_mapped _ _ _ _ M En)At eq_refl Roots H Done Enter)as(hp&root&live&kinds&Arg&G&Ns&Away).
exists h,hp,out,root,live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qaq9.
Module QaqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamE Qalh Qalf Q5h QJ Qaf SiteTracker QQ QG Qaa Qao QN QT Qd0 QcA QbJ Qac Qal3 Qa0 Qeq Qalg Qci QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QamF QapB QapC Qap4 Qap8 QapF Qamx QapH Qhv QanN Qamw Qch QbE Qai Qan QdD Qvu QbG Qjg QaVI Qakw QCh QapJ QapM Qan0 Qas QaM QapN QapO QapP QanK Qaky Qu7 Qae QaoV QanH Qani Qal9 Qad Qalb Qcp QaI Qapu Qapq QamR QamP QapX Qaq8 Qaq9 Qnq.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[Qapq.digest;Ydxy].
Proof. vm_compute;reflexivity. Qed.
Import Qab.
Theorem Ydyt {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect p args ls rt:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yz ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->
(forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->Ya caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygy out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YdsM x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yx row) /\Ybd x cache row/\Yau row=20) ->
(forall st,lreach replay en Y4M st ->clock caller<clock st ->Yp4 en ws hi st/\YzO cache roots protect st) ->
(forall st,lreach replay en Y4w st ->clock caller<clock st ->Yp4 en ws hi st/\YzO cache roots protect st) ->lreach replay en p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args(Yi guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in
exists h hp out root sec live kinds,Ya body(strlit "m")h/\Ymn body h hp out root sec live kinds/\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaP body hp row ->(Yx row=cache \/Ya caller(strlit "new_roots")(Yx row)) ->forall w,YBZ body h hp root sec live kinds w ->YDI hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History Storage At Here Enter body.
assert(Mark:root_call p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(In:List.In p(List.filter root_call(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_& <-).
- destruct(Ydyb start en caller ws cache lo hi cache roots upper protect U ltac:(lia)ltac:(lia)M B P S Sites En Floor Space Hp Lim Fit Hi Ws Layout At Storage)as(h&hp&out&root&live&kinds&H&G&Ns&Away).
pose proof(Yc2 _ _ _ _(proj1(path_mapped _ _ _ _ M En))At)as C.
destruct(Ydl caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter QapP.root_decl eq_refl eq_refl)as(w&_&Ev&Arg).
change(Ya caller(strlit "mpt")w)in Ev;unfold Ya in Ev,H;rewrite H in Ev;injection Ev as<-.
exists h,hp,out,root,(n2w 1),live,kinds;split;[exact Arg|split;[exact G|split;[exact Ns|]]].
intros row Row Cases x In;apply(Away row(proj1(Yib body caller hp row eq_refl Row)));[destruct Cases as[Eq|Local];[auto|right;unfold Ya in Local,Roots;rewrite Roots in Local;now injection Local]|exact In].
- destruct(Ydys start en caller cache roots upper ws lo hi protect ls rt M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter)as(h&hp&out&root&live&kinds&Arg&G&Ns&Away);exists h,hp,out,root,(n2w 1),live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End QaqA.
Module QaqB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qae QBS QS9 Qau Qcd Qan QaS Qaq4 Qaon QanH Qani Qal9 Qal7 QaP Qcp QeQ QaoV Qas Qaq Qa3 Qaw QaSh.
Open Scope N_scope.
Theorem Ydyu {F}(s t:state 64 F)h hp out root sec live kinds row fence dst ret:mapped s ->Y8 s ->Ymn s h hp out root sec live kinds ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->Yb5 s Yc9 Yc8 YG ->YaJ(w2n fence)(globals s) ->YaP s fence row ->w2n YG<=w2n(Yx row) ->
(forall x,YBZ s h hp root sec live kinds x ->YDI hp row x) ->
(forall b n a,YZ row b n ->YB b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YaJ(w2n fence)(globals t) /\YaP t fence row.
Proof.
intros M Arena Graph H Out Fit Lay Alloc Row Low Apart Outside E.
destruct Graph as(Hp&_&_&_&_&_&Blocks&Floor& (Data&_) & (Root&_) &Live&_).
assert(Pool:YKe s hp live kinds)by(apply Ydk4;exact(conj Hp(conj Blocks(conj Floor Data)))).
pose proof Alloc as(top&Top&Bound&_);unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
set(keep:=fun a=>exists b n,YZ row b n/\YB b n a).
destruct(Ydyn s t h hp root dst live kinds(w2n fence)keep ret M Arena Pool Live H Root Out Fit Lay Alloc
ltac:(intros a(b&n&Seg&Cell);destruct(YduM s fence row b n a(proj1 Row)Seg Cell);split;[exact(Outside b n a Seg Cell)|split;[lia|split;[lia|exact(Ydx4 s h hp root sec live kinds row b n a Blocks Apart Seg Cell)]]])E)as(Final&Words).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
split;[exact Final|apply(Yeq s t fence row Row D Byte)].
intros b n a Seg Cell;apply Words;exists b,n;auto.
Qed.
End QaqB.
Module QaqC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qae QBS QS9 Qau Qcd Qan QaS Qaq4 Qaon QanH Qani Qal9 Qal7 QaP Qcp QeQ QaoV Qas Qaq Qa3 Qaw QaSh.
Open Scope N_scope.
Import QaqB QanK Qao4 QanL QaoR SiteTracker Qao QJ Qab.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QaoE QanJ Qakm QanN Qaq5 QanP QanM Qaq7 Qnq Qan5 Qaky Qao6 Qad.
Theorem Ydyv {F}(en gate caller t:state 64 F)cache roots upper external hi bound p args ls rt ret:mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->YN0 en(strlit "out")32(w2n upper) ->YaJ(w2n upper)(globals en) ->w2n YG<=hi ->hi<=w2n cache ->lreach replay en YpD gate ->Ya gate(strlit "new_roots")roots ->lreach YpD gate p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args(Yi guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in
evaluate(Yi guestFn_mpt_root,body)=(Some(panSem.Return ret),t) ->
(forall q st,lreach YpD gate q st ->clock t<clock st ->YzO cache roots(YFE cache)st) ->Y8 body ->Yb5 body Yc9 Yc8 YG ->
(exists h hp scratch root sec live kinds,Ya body(strlit "m")h/\Ymn body h hp scratch root sec live kinds/\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaP body hp row ->(Yx row=cache \/Ya caller(strlit "new_roots")(Yx row)) ->forall x,YBZ body h hp root sec live kinds x ->YDI hp row x) ->YF5 cache roots(YFE cache)bound caller ->Yp4 en upper hi caller ->YF5 cache roots(YFE cache)bound t/\Yp4 en upper hi t.
Proof.
intros M External Gap Order Placed Init Low Floor Begin Roots At Here Enter body Run Prior Arena Layout(h&hp&scratch&root&sec&live&kinds&Handle&Graph&Nodes&Cells) (Alloc&a&b&A&B&X&Y&R&Q&Apart&P) (Reg&Old).
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin At)as Full.
assert(Ms:mapped body)by exact(path_mapped _ _ _ _ M(Yac _ _ _ _ Full)).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock caller-1)in Time.
destruct(YdwT en gate caller cache roots external(YFE cache)(clock t)p args(Yi guestFn_mpt_root)ls rt M External Gap Order Begin At Here Enter ltac:(lia)Prior)as(dst&_&Out&Fit&Away).
destruct Alloc as(top&Pt&Grow&Cap);pose proof(proj1 Graph)as Hg;unfold Yo in Hg;change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord hp))in Hg;rewrite Hg in Pt;injection Pt as<-.
split.
- assert(Keep:forall row,YaP caller bound row ->(Yx row=cache \/Yx row=roots) ->YaJ(w2n bound)(globals t) /\YaP t bound row).
{ intros row Row Tag;pose proof(Yib caller body bound row eq_refl Row)as Rb.
eapply(Ydyu body t h hp scratch root sec live kinds row bound dst ret Ms Arena Graph Handle Out Fit Layout ltac:(exists hp;exact(conj Hg(conj Grow Cap)))Rb ltac:(destruct Tag as[->| ->];lia)).
- apply(Cells _(YdhZ body bound hp row Rb Grow));destruct Tag as[E|E];[auto|right;rewrite E;exact(YdtS gate caller roots p Roots At)].
- exact(fun base n w=>Away bound row base n w(proj1 Row)Tag).
- exact Run. }
destruct(Keep a R(or_introl A))as(Next&First);pose proof(proj2(Keep b Q(or_intror B)))as Second.
split;[exact Next|exists a,b;repeat first[assumption|split]].
- destruct(Ydtf en caller(w2n upper)p args(proj1 M)Init Placed Full Here)as(addr&ex&Field&Addr&Fresh&Extent).
destruct(Ydl caller _ _ _ ls rt _ _ _ 1%nat _ ex(proj1 Ms)Enter(proj1 Qaq5.root_lookup)eq_refl Field)as(actual&_&Ev&Local).
rewrite Addr in Ev;injection Ev as<-;unfold Ya in Out,Local;rewrite Out in Local;injection Local as<-.
destruct Graph as(_&_&_&_&_&_&Blocks&Fd& (Data&_) & (Root&_) &Live&_).
assert(Pool:YKe body hp live kinds)by(apply Ydk4;exact(conj Hg(conj Blocks(conj Fd Data)))).
pose proof Reg as(top&Hreg&Bound&_);rewrite Hg in Hreg;injection Hreg as<-.
destruct(Ydyn body t h hp root dst live kinds(w2n upper)(fun a=>hi<=w2n a/\w2n a+8<=w2n upper)ret Ms Arena Pool Live Handle Root Out ltac:(pose proof(w2n_lt Yz);lia)Layout Reg ltac:(intros w(L&U);split;[left;lia|split;[lia|split;[lia|intros(n&In&Offset);specialize(Nodes n In);lia]]])Run)as(Next&W).
split;[exact Next|intros w L U;rewrite(W w(conj L U));exact(Old w L U)].
Qed.
End QaqC.
Module QaqD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qanz Qao1 Qao5 Qao4 Qao3 Qeq.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qao6 QapQ QapU Qapm Qu7 QamR QapX QamG QamF Qalh QamO Qapn Qalf QaoE QbE Qai Qan QdD QbG Qvu Qch QCh QaqA QaqC QaoR Qaq6 Qan5 Qnq QapP QaVI Qam QcR.
Theorem Ydyw {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound external p args pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ybd en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybd en upper storage ->Yau storage=20 ->Yoz start en ws lo hi ->hi<=w2n(Yx storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->lchild replay en YDN copied ->lchild YDN copied YpD gate ->Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->YN0 en(strlit "out")32(w2n upper) ->lreach YpD gate p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach YpD gate q st ->clock last<clock st ->YdvQ en cache roots upper hi st) ->YF5 cache roots(YFE cache)bound caller ->Yp4 en upper hi caller ->YF5 cache roots(YFE cache)bound last/\Yp4 en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order External Gap Placed At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ First(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in*;lia).
assert(Prior:forall q st,q<>replay ->q<>YDN ->lreach replay en q st ->clock last<clock st ->YdvQ en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(Ydv7 en copied gate st q Copy New D1 D2 Path)T). }
pose proof Layout as(Sp&_&_&Nib&Hash&_).
assert(Below:forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygy out<=hi)by(intros out H;specialize(Hash out H);unfold Ygy;lia).
assert(Items:forall x,lreach replay en YdsM x ->clock caller<clock x ->exists r,Ya x(strlit "sw")(Yx r) /\Ybd x cache r/\Yau r=20).
{ intros x Item When;destruct(Prior YdsM x ltac:(discriminate)ltac:(discriminate)Item ltac:(lia))as(_&Words).
destruct(YdvC en x cache upper bs row storage hi _(path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor(or_introl eq_refl)Item Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en Y4M x ->clock caller<clock x ->Yp4 en ws hi x/\YzO cache roots(YFE cache)x).
{ intros x Make When;destruct(Prior Y4M x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair& (top&Htop&Grow&Cap) &Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
assert(Storage:forall x,lreach replay en Y4w x ->clock caller<clock x ->Yp4 en ws hi x/\YzO cache roots(YFE cache)x).
{ intros x Make When;destruct(Prior Y4w x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair& (top&Htop&Grow&Cap) &Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ All))as Actual.
pose proof(YP _ _(proj1 M)_ _ Actual)as C;pose proof Enter as(vs&_&Lookup&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C QapP.root_decl Lookup)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _ Actual Here Enter)as Act.
destruct(Ydyr start _ M B P S Act)as(Arena&Lay).
pose proof(Ydyt start en caller cache roots upper ws lo hi(YFE cache)p args ls rt M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout(fun s Path=>YdiB copied s cache account_tail Cache(Ydv6 _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate)Path))
(YdtS gate caller roots p Roots At) (fun out H=>N.le_trans _ hi(w2n cache) (Below out H)ltac:(lia))Order(fun ptr H=>N.le_trans _ hi(w2n cache) (Nib ptr H)ltac:(lia))Items Constructor Storage All Here Enter)as Graph.
exact(Ydyv en gate caller last cache roots upper external hi bound p args ls rt ret(path_mapped _ _ _ _ M En)External Gap Order Placed
ltac:(exists cache;exact(conj Hp(conj Upper Lim)))Sp ltac:(lia)(ProofBatch0065.QanN.YLW _ _ _ _ _ _ First Second)Roots At Here Enter Run(fun q st R T=>proj1(History q st R T))Arena Lay Graph Tables Reg).
Qed.
End QaqD.
Module QaqE.
Import Qd0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoD QamP QaoE QaoF.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QaoG Qao3.
Theorem Ydyx {F}(en u:state 64 F)cache roots protect buf cut:mapped en ->lreach replay en Ytz u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yz ->YF5 cache roots protect buf u ->
(forall p args,YN p(strlit "mpt_set")args ->forall st pc ls rt ret t,lreach Ytz u p st ->YF5 cache roots protect buf st ->QJ.entry_call st(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return ret),t) ->cut<=clock t ->YF5 cache roots protect buf t) ->forall q caller,lreach Ytz u q caller ->cut<=clock caller ->YF5 cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Loop))as Mu.
set(P:=fun st:state 64 F=>cut<=clock st ->YF5 cache roots protect buf st).
apply(YdvG Ytz u P Ydvx ProofBatch0065.QaoG.checked_storage_calls);[intros a b E Time Before Active;exact(Ydvu _ _ _ _ a b E(Before ltac:(lia)))| |intros _;exact Init].
intros p f args Family Here s pc ls rt ret t At Before Enter Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le;pose proof(Before ltac:(lia))as Own.
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
destruct(Ydif f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup;apply(Ydvu _ _ _ _ s t);
[exact(ProofBatch0063.Qal3.Ydii f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Ydvm f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiR(strlit "vbuf")Ytz u p s(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))At);exact Buf. }
destruct(Ydvo en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G&Old).
apply(Ydvt _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold Ydvx in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp&H&Bound&Lim).
destruct(Ydic s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)as((top&Ptr&Grow&Limit) &Words).
apply(Ydvt _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(Ydvw u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G&Old).
apply(Ydvt _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run Time).
Qed.
End QaqE.
Module QaqF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaoD QaoE QaoG QamP QamR QaoH Qale QaM QanO Qdm Qd0.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QaqE.
Theorem Ydyy {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:mapped en ->lreach replay en YpD u ->lreach YpD u p caller ->Ydvm f=true ->YN p f args ->QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YpD u q prior ->clock t<clock prior ->YzO cache roots protect prior) ->
(forall fence q args,YN q(strlit "mpt_set")args ->forall st callee vars result val last,lreach YpD u q st ->YF5 cache roots protect fence st ->QJ.entry_call st(strlit "mpt_set")args callee vars result ->evaluate(callee,set_locals vars(dec_clock st))=(Some(panSem.Return val),last) ->clock caller<=clock last ->YF5 cache roots protect fence last) ->YzO cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin At)as Route.
assert(Mark:YdtV p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Encoder. }
destruct(Ydw1 u caller p At Mark)as(s&a&als&art&val&mid&Parent&Alloc&Returns&Visit&Tail).
pose proof(YP _ _(proj1 M)_ _(Yac _ _ _ _(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_&_&_&Nz).
assert(Lt:clock t<clock s).
{ pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydl s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qale.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdU(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
change(Yo s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in*.
pose proof(Ydvq cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old&H&_&Lim);unfold Yo in Ptr;rewrite Ptr in H;injection H as<-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaJ(w2n hp)(globals beg)).
{ exists(Yab hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
assert(Init:YF5 cache roots protect hp beg)by(exact(Ydvt _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YF5 cache roots protect hp caller).
{ eapply(Ydyx en beg cache roots protect hp(clock caller)M(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail|apply N.le_refl].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec Time;exact(Trie hp q as0 Call st b ls0 rt0 r z(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Visit Path)Current In Exec Time). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(YiR(strlit "vbuf")Ytz beg p caller(proj1(proj2(proj2 ProofBatch0064.QamP.pass_checked)))Tail);exact Buf).
destruct(Ydvo en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&B2&_).
apply(Ydvr _ _ _ hp).
apply(Ydvt _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End QaqF.
Module QaqG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qao6 Qanz QaoT QaoJ QaoN Qanf Qao4 QaoB QaoK QanF Qu7 Qvu QbG QbE Qai Qan QdD QhC Qao3 Qah Qao7.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qd0 QaoI QaoD QaoE Qapo QaqD QaqF Qch Qan5.
Theorem Ydyz {F}(start en fin caller:state 64 F)cache upper bs row storage ws lo hi q outcome external:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->YaP en cache row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yx row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yx storage) ->w2n upper<=w2n cache ->Ybd en upper storage ->Yau storage=20 ->Yoz start en ws lo hi ->hi<=w2n(Yx storage) ->hi<=w2n upper ->YgJ start ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->YN0 en(strlit "out")32(w2n upper) ->q<>replay ->q<>YDN ->lreach replay en q caller ->exists roots,Ya caller(strlit "new_roots")roots/\YdvQ en cache roots upper hi caller.
Proof.
intros M B Constants P S En Whole H Al Lim Row Size Bs Slot Fit Sw Upper Ready Width Layout Floor Early Sites Hi Older Space Low Sspace Ws External Gap Placed D1 D2 At.
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YdtT en caller cache row bs q Me H Al Lim Row Size Bs Slot D1 D2 At)as(copied&gate&roots&Copy&New&Cache&Roots&Order&Mg&Init&Tail).
destruct(YdvA en copied gate Copy New)as(E1&E2).
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Copy New)as Begin.
pose proof Layout as(Sponge&_&_&Nibble&_).
assert(Enough:112<=hi)by(change(w2n YG)with 2701132496 in Sponge;lia).
assert(Alloc:YaJ(w2n upper)(globals en))by(exists cache;exact(conj H(conj Upper Lim))).
pose proof(YdtI false start en fin upper hi 0 outcome M B Constants P S En Whole(N.le_0_l _)Sponge Nibble Early Alloc)as Opt.
exists roots;split.
{ unfold Ya;rewrite(YiR(strlit "new_roots")YpD gate q caller ltac:(vm_compute;reflexivity)Tail);exact Roots. }
refine(YdvH YpD gate(YdvQ en cache roots upper hi)YdiP(proj1 ProofBatch0065.Qao4.pair_sites_checked)_ _ _ q caller Tail).
- intros a b Frame(Tables&Old);split;[exact(YduC _ _ _ a b Frame Tables)|].
exact(YdiQ en a b upper hi(f_equal(@Yy F)Frame)Old).
- intros p f args Family Here s pc ls rt ret t Site Own Enter Run History.
destruct(bool_decide(f=strlit "htab_set"))eqn:IsSet.
{ apply bool_decide_spec in IsSet;subst f.
exact(YdvR start en copied gate cache roots upper bs row storage hi p args M B En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width ltac:(lia)ltac:(lia)Floor E1 E2 Cache Roots Order Here s pc ls rt ret t Site Own Enter Run History). }
pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin Site)as All.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ All))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
assert(StepTime:clock t<clock s)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock clock set_clock]in*;lia).
assert(Setter:forall x final fence q operands callee vars result val,lreach YpD gate q x ->YN q(strlit "mpt_set")operands ->QJ.entry_call x(strlit "mpt_set")operands callee vars result ->evaluate(callee,set_locals vars(dec_clock x))=(Some(panSem.Return val),final) ->clock t<=clock final ->YF5 cache roots(YFE cache)fence x ->Yp4 en upper hi x ->YF5 cache roots(YFE cache)fence final/\Yp4 en upper hi final).
{ intros x final fence q0 operands callee vars result val Visit Call In Body Time Cur I.
exact(YdyT start en copied gate x final cache roots upper bs row storage ws lo hi fence q0 operands callee vars result val M B Constants P S Sites En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)Visit Call In Body(fun v z V T=>History v z V ltac:(lia))Cur I). }
destruct Own as(Tables&Old).
destruct(bool_decide(f=strlit "mpt_set"))eqn:IsTrie.
{ apply bool_decide_spec in IsTrie;subst f;pose proof Tables as(hp&a&b&Ptr&_).
destruct(Setter s t hp p args pc ls rt ret Site Here Enter Run(N.le_refl _) (Ydvq _ _ _ hp s Ptr Tables)Old)as(Updated&I).
exact(conj(Ydvr _ _ _ hp t Updated)I). }
destruct(bool_decide(f=strlit "mpt_root"))eqn:IsRoot.
{ apply bool_decide_spec in IsRoot;subst f;pose proof Tables as(hp&a&b&Ptr&_).
destruct(Ydyw start en copied gate s t cache roots upper bs row storage ws lo hi hp external p args pc ls rt ret M B Constants P S Sites En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Site Here Enter Run History(Ydvq _ _ _ hp s Ptr Tables)Old)as(Updated&I).
exact(conj(Ydvr _ _ _ hp t Updated)I). }
split.
+destruct(Ydvm f)eqn:Enc.
{ apply(Ydyy en gate s t cache roots(YFE cache)p f args pc ls rt ret Me Begin Site Enc Here Enter Run(fun q x V Time=>proj1(History q x V Time))).
intros fence q0 operands Call x callee vars result val final Visit Cur In Body Bound.
assert(Time:clock t<clock x)by(pose proof(evaluate_clock _ _ _ _ Body);cbn[set_locals dec_clock clock set_clock]in*;lia).
exact(proj1(Setter x final fence q0 operands callee vars result val Visit Call In Body ltac:(lia)Cur(proj2(History q0 x Visit Time)))). }
destruct(Ydif f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
exact(YduC _ _ _ s t(ProofBatch0063.Qal3.Ydii f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)Tables). }
destruct(YdiZ f)eqn:Allocates;[exact(YduD s t cache roots _ f args pc ls rt ret Ms Allocates Tables Enter Run)|].
refine(Ydvd start en gate cache roots ws lo hi M B Constants P S En Layout ltac:(lia)Begin Order p f args _ _ Here s pc ls rt ret t Site Tables Enter Run(fun q x V Lt=>proj1(History q x V Lt))).
{ unfold Ydvb,Ydvm in*;cbn[List.map existsb]in*;repeat rewrite Bool.orb_false_iff in*;intuition congruence. }
unfold YdvI;rewrite Family,Read,Allocates,IsSet;reflexivity.
+refine(Ydw8 start en fin ws lo hi upper 0 outcome p f args M B P S En Whole(N.le_0_l _)ltac:(lia)Layout Early Alloc Opt Family Here _ s pc ls rt _ t All Old Enter Run Logic.I).
intro Writer;exfalso.
unfold Ydw5 in Writer;apply existsb_exists in Writer as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[discriminate IsSet|discriminate IsTrie|discriminate IsRoot].
- split;[exact Init|].
destruct(YdwW en copied gate cache hi Me H Lim E1 E2)as((top&Ptr&Grow&Cap) &Words).
split;[exists top;split;[exact Ptr|lia]|intros w Lower End;apply Words;lia].
Qed.
End QaqG.
Module QaqH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qao6 Qao1 QgT QaoN Qvu QbG QbE Qai Qan Qu7 QhC.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qao4 QaoE QanM Qan5 QanV QaqG Qapo QaqD Qanz QaoS Qch Qfb QdT.
Theorem Ydz0 {F}(start en:state 64 F)cache upper bs storage ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->Ya en(strlit "out")upper ->YN0 en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y2Q start en upper ws lo hi bs storage ->YdwH en cache/\YdwG en cache/\
forall p f args,YdwF f ->YN p f args ->Yhn replay en(Yp4 en ws hi)p f args.
Proof.
intros M B Constants P S Sites En H Al Cap External Placed Gap(_&Low&Sp&Hi&Older&Ws&Layout&Bs&BsFit& (top&row&Hp&Slot&Row&Size) &Sw&Ready&Width&Floor).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(path_mapped _ _ _ _ M En)as Me.
assert(All:forall q caller,q<>replay ->q<>YDN ->lreach replay en q caller ->exists r,Ya caller(strlit "new_roots")r/\YdvQ en cache r upper hi caller).
{ intros q caller D E Path;exact(Ydyz start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P S En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path). }
split.
- exists bs,row;split;[exact Row|split;[exact Size|split;[exact Bs|split;[exact Slot|]]]].
intros p x Item At;destruct(All p x ltac:(destruct Item as[->| ->];discriminate)ltac:(destruct Item as[->| ->];discriminate)At)as(r&_&_&Interval).
destruct(YdvC en x cache upper bs row storage hi p Me H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Floor Item At Interval)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)).
- assert(Call:forall p f args caller pc ls rt ret t fence,YdwF f ->YN p f args ->lreach replay en p caller ->QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->exists roots,Ya caller(strlit "new_roots")roots/\
(YF5 cache roots(YFE cache)fence caller ->YF5 cache roots(YFE cache)fence t) /\Yp4 en upper hi t).
{ intros p f args caller pc ls rt ret t fence Name Here At Enter Run.
assert(D1:p<>replay)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
assert(D2:p<>YDN)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
destruct(YdtT en caller cache row bs p Me H Al Cap Row Size Bs Slot D1 D2 At)as(copied&gate&roots&Copy&New&Cache&Roots&Order&_&_&Tail).
destruct(YdvA en copied gate Copy New)as(E1&E2);pose proof(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Copy New)as Begin.
assert(Every:forall q st,lreach YpD gate q st ->YdvQ en cache roots upper hi st).
{ intros q st V;destruct(YdwU gate st q V)as(D&E).
destruct(All q st D E(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin V))as(r&Actual&Own).
pose proof(YdtS gate st roots q Roots V)as R;unfold Ya in R,Actual;rewrite R in Actual;injection Actual as<-;exact Own. }
destruct(Every _ _ Tail)as(Pair&Reg).
assert(Keep:forall b,YF5 cache roots(YFE cache)b caller ->YF5 cache roots(YFE cache)b t/\Yp4 en upper hi t).
{ intros b Tables;destruct Name as[->| ->].
- exact(YdyT start en copied gate caller t cache roots upper bs row storage ws lo hi b p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg).
- exact(Ydyw start en copied gate caller t cache roots upper bs row storage ws lo hi b upper p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg). }
exists roots;split;[exact(YdtS gate caller roots p Roots Tail)|split;[intro Tables;exact(proj1(Keep fence Tables))|]].
pose proof Pair as(hp&a&b&Ptr&_);exact(proj2(Keep hp(Ydvq _ _ _ hp caller Ptr Pair))). }
split.
+intros gate roots p f args Begin Roots Name Here b caller pc ls rt ret t At Tables Enter Run.
destruct(Call p f args caller pc ls rt ret t b Name Here(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Begin At)Enter Run)as(r&Actual&Keep&_).
pose proof(YdtS gate caller roots p Roots At)as R;unfold Ya in R,Actual;rewrite R in Actual;injection Actual as<-;exact(Keep Tables).
+intros p f args Name Here caller pc ls rt status t At Reg Enter Run Flow.
assert(Quiet:YeH f=true)by(destruct Name as[->| ->];vm_compute;reflexivity).
destruct(YcD caller t f args pc ls rt status(Yc2 _ _ _ _(proj1 Me)At)Quiet Enter Run Flow)as(ret& ->).
destruct(Call p f args caller pc ls rt ret t upper Name Here At Enter Run)as(r&_&_& (hp&Pt&Grow&Limit) &Words).
split;[exists hp;split;[exact Pt|lia]|intros w L U;exact(Words w L ltac:(lia))].
Qed.
End QaqH.
Module QaqI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QapE Qal8 Qap3 Qaog Qaod QamE Qalh Qaoh QamF QamG Qalf Qd0 QcA QbE Qai Qan QdD Qalz Qalb QRR Qal9 QanH QaoV Qcp QCh Qvi Qi3 QfR Qj1 Qeq.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydz1 {F}(start en s t:state 64 F)cache h out sec addr buf len xs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(Ydoq addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->Ygy out<=w2n cache ->Ydwl s cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)) ->Ya s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->evaluate(Ydoq addr buf len xs,s)=(None,t) ->Ydwl t cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)).
Proof.
intros M B En At Operand Early(hp&row&root&live&kinds&Addr&Size&Row&G&Paths&Apart)Handle Diff Bh Lh Run.
destruct(ProofBatch0064.QamE.Ydor _ _ _ _ _ _ _ Run)as(a&als&art&ptr&mid&last&Alloc&Returns&E1&EncRun& ->).
destruct(ProofBatch0064.QamE.Ydor _ _ _ _ _ _ _ EncRun)as(b&bls&brt&rv&z&endstate&Encode&Enc&E2&SetRun& ->).
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W&I&Init).
destruct(YB1 Y4L W I Init eq_refl eq_refl start s(Ydoq addr buf len xs)M B eq_refl Actual)as(top&Ptr&_&Lim&Al).
pose proof(proj1 G)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
set(region:=OutsideInterval(Ygy out)(w2n h)(w2n h+16)).
destruct(YdxW s mid z cache h hp out root sec row live kinds region buf a als art ptr xs b bls brt rv(YP _ _(proj1 M)_ _ Actual)Lim Al Addr Size Row G Paths Apart ltac:(unfold Ygy in Early;lia)Alloc Returns Operand Encode Enc)as(PtrVal&Ready&Graph&Zone&Sep&bytes&Width&Ret&Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in*end.
assert(Args:Ya caller(strlit "state_mpt")h/\Ya caller buf hp/\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah&Ap&An).
apply(Ydws endstate);[reflexivity|].
exact(Ydxl start caller endstate cache h(Yab hp(n2w 128))out root sec row live kinds addr buf len hp bytes
M B(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Site))Ah Ap An Width Value Addr Size(Yib z caller _ _ eq_refl Ready)Graph Zone Sep Early SetRun).
Qed.
Theorem Ydz2 {F}(start en u:state 64 F)cache h out sec:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Y6S u ->Ygy out<=w2n cache ->Ya u(strlit "state_mpt")h ->forall p,Y4L p=true ->YRc Y6S u(fun st=>Ydwl st cache h out sec(OutsideInterval(Ygy out)(w2n h)(w2n h+16)))p.
Proof.
intros M B En Loop Early Handle p Alloc s t At Prior Run.
assert(In:List.In p(List.filter Y4L(subs Y6S)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
let one:=eval vm_compute in(List.filter Y4L(subs Y6S))in change(List.In p one)in In.
destruct In as[<-|[]].
assert(H:Ya s(strlit "state_mpt")h)by(unfold Ya;rewrite(YiR(strlit "state_mpt")Y6S u _ s ltac:(vm_compute;reflexivity)At);exact Handle).
eapply(Ydz1 start en s t);[exact M|exact B|exact En|exact(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Loop At)|reflexivity|exact Early|exact Prior|exact H|discriminate|discriminate|discriminate|exact Run].
Qed.
End QaqI.
Module QaqJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qap7 Qaog QamF QamG Qaod Qaoe Qu7 QaoM Qaob Qan QdD QbE Qai Qalz Qalb QCh Qam QhC QaoN QaoJ QaoL Qvu QbG.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Theorem Ydz3 {F}(start en s:state 64 F)cache ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->YdwH en cache ->YdwG en cache ->
(forall p f args,YdwF f ->YN p f args ->Yhn replay en(Yp4 en ws hi)p f args) ->lreach replay en account_tail s ->exists h out,Ya s(strlit "state_mpt")h/\Ya s(strlit "cache")cache/\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
Ydwl s cache h out(n2w 1)(OutsideInterval(Ygy out)(w2n h)(w2n h+16)).
Proof.
intros M B Constants P S Outer Floor Space H Al Lim Fit Hi Ws Layout Source Tables Trie Visit.
destruct(Ydxb en s Visit)as(caller&Earlier&Edge).
pose proof(YdwI start en ws cache lo hi M B Constants P S Outer H Al Lim Hi ltac:(lia)Layout Source Tables Trie)as Writers.
assert(A:YaJ(w2n ws)(globals en))by(exists cache;unfold Yo in H;split;[exact H|lia]).
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(proj1 Layout)as Room;change(w2n YG)with 2701132496 in Room.
pose proof(YdwC start en fin ws lo hi 0 res M B Constants P S Outer Whole(N.le_0_l _)ltac:(lia)Layout Hi A Writers)as Calls.
let args:=eval vm_compute in(match Y4M with DecCall _ _ _ a _=>a|_=>[]end)in
pose proof(YdiS en caller ws hi Y4M args(YP _ _(proj1 M)_ _ Outer)A Calls(Yac _ _ _ _ Earlier)(conj eq_refl eq_refl))as Reg.
destruct Source as(bs&row&Row&Size&Bs&Slot&Items).
destruct(Ydw4 start en caller cache row bs ws lo hi Y4M M B Constants P S Outer H Al Lim Row Size Bs Slot Layout ltac:(lia)Items Tables ltac:(discriminate)ltac:(discriminate)Earlier)as(roots&Cache&Roots&Wide&Pair).
let args:=eval vm_compute in(match Y4M with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;inversion Edge;subst;match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>destruct(Ydwm start en caller t cache roots(YFE cache)Y4M args pc ls rt ret ws cache lo hi
M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair(Yac _ _ _ _ Earlier)(conj eq_refl eq_refl)Enter Run)as(h&out& -> &Hash&Own)end.
exists h,out;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split];
[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cache|split;[exact Hash|apply(Ydws u);[reflexivity|exact Own]]].
Qed.
End QaqJ.
Module QaqK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qap7 Qaog QamF QamG Qaoe Qu7 QaoM Qaob Qan QdD QbE Qai Qalz Qalb QCh Qam QhC QaoN QaoJ QaoL Qvu QbG QaqI Qaok Qaoj QamE Qaoh QanH QaoV Qaod Qd0 QcA Qal8 QaqJ.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import Qal9 QRR.
Theorem Ydz4 {F}(start en s caller:state 64 F)cache ws lo hi h out:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yz ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yoz start en ws lo hi ->YdwH en cache ->YdwG en cache ->
(forall p f args,YdwF f ->YN p f args ->Yhn replay en(Yp4 en ws hi)p f args) ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->lreach account_tail s YXo caller ->YOn caller h out(n2w 1) ->exists hp root live kinds row,Ya caller(strlit "cache")(Yx row) /\
Ymn caller h hp out root(n2w 1)live kinds/\
YgL caller(w2n hp)(OutsideInterval(Ygy out)(w2n h)(w2n h+16))live kinds/\
Ybd caller hp row/\forall a,YBZ caller h hp root(n2w 1)live kinds a ->YDI hp row a.
Proof.
intros M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev.
destruct(Ydz3 start en s cache ws lo hi M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail)as(handle&buf&Handle&Cache&Hash&Init).
unfold Ya in Handle;rewrite H in Handle;injection Handle as<-.
destruct Layout as(Low&_&_&Nibs&HashRoom&_).
assert(Early:Ygy buf<=w2n cache)by(specialize(HashRoom buf Hash);unfold Ygy;lia).
destruct Source as(bs&table&Ready&Size&Bsp&Slot&Items).
assert(Block:forall u,lreach account_tail s Y6S u ->forall p,Qalf.Y4L p=true ->YRc Y6S u(fun st=>Ydwl st cache h buf(n2w 1)(OutsideInterval(Ygy buf)(w2n h)(w2n h+16)))p).
{ intros u Loop;apply(Ydz2 start en u cache h buf(n2w 1)M B En(ProofBatch0065.QanN.YLW _ _ _ _ _ _ Tail Loop)Early).
unfold Ya;rewrite(YiR(strlit "state_mpt")account_tail s Y6S u ltac:(vm_compute;reflexivity)Loop);exact H. }
destruct(Ydx0 start en s caller cache h buf(n2w 1)M B Constants P S En Tail Cache ltac:(lia)ltac:(intros ptr Found;pose proof(Nibs ptr Found);lia)Items Init Block Site)as(top&root&live&kinds&row&Tab&G&Paths&Row&Apart).
destruct Prev as(prior&r&ns&ks&Prev&_).
pose proof(proj1(proj2 G))as Hash1;pose proof(proj1(proj2 Prev))as Hash2;rewrite Hash2 in Hash1;injection Hash1 as<-.
exists top,root,live,kinds,row;exact(conj Tab(conj G(conj Paths(conj Row Apart)))).
Qed.
End QaqK.
Module QaqL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qap7 Qaog QamF QamG Qaoe Qu7 QaoM Qaob Qan QdD QbE Qai Qalz Qalb QCh Qam QhC QaoN QaoJ QaoL Qvu QbG QaqI Qaok Qaoj QamE Qaoh QanH QaoV Qaod Qd0 QcA Qal8 QaqJ QaqK Qamb Qamk QaoK.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Definition Ydz5 {F}(start:state 64 F):Prop:=forall en,reached QG.entry_call start replay en ->exists ws cache lo hi,w2n YG<=lo/\w2n YG+16<=hi/\Yo en cache/\aligned 3 cache/\w2n cache<=w2n Yz/\
w2n ws+8<=w2n cache/\hi<=w2n ws/\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\Yoz start en ws lo hi/\
YdwH en cache/\YdwG en cache/\
forall p f args,YdwF f ->YN p f args ->Yhn replay en(Yp4 en ws hi)p f args.
Theorem Ydz6 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Ydz5 start ->YdwD start/\Ydwy start.
Proof.
intros M B Constants P S Facts;split.
- intros en At;destruct(Facts en At)as(ws&cache&lo&hi&Floor&Room&Hp&Al&Lim&Fit&Hi&Ws&Layout&Source&Tables&Trie).
exists ws,cache,lo,hi;split;[exact Floor|split;[exact Room|split;[exact Hp|split;[exact Lim|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
exact(YdwI start en ws cache lo hi M B Constants P S At Hp Al Lim Hi ltac:(lia)Layout Source Tables Trie).
- intros en s caller h out At Tail H Site Prev;destruct(Facts en At)as(ws&cache&lo&hi&Floor&Room&Hp&Al&Lim&Fit&Hi&Ws&Layout&Source&Tables&Trie).
exact(Ydz4 start en s caller cache ws lo hi h out M B Constants P S At Floor ltac:(lia)Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev).
Qed.
End QaqL.
Module QaqM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm QtI QanQ QanR Qb2 QTc QanT QPl QaN Qet QmO QanS.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation system:=(Yi guestFn_process_unchecked_system_transaction).
Import QanU QanW QanV QanX.
Import SourceSemantics.
Import Qaj QrW Qjv Qank Qany Qlg Qam Qav QeR QbE Qai.
Local Opaque guestAst.
Theorem Ydz7 {F}(start entry:state 64 F):mapped start ->reached QG.entry_call start replay entry ->
(forall b sys,reached QG.entry_call start YaV b ->reached YaV b system sys ->YiX start b) ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Ydtm) ->exists ws lo hi bs storage upper cache,Yo entry cache/\aligned 3 cache/\w2n cache<=w2n Yz/\
Ya entry(strlit "out")upper/\YN0 entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y2Q start entry upper ws lo hi bs storage.
Proof.
intros M Visit Seed Calls.
assert(Assign:forall b,reached QG.entry_call start YaV b ->forall p,Ydtn p=true ->Ydtg YaV b(YiX start)p).
{ intros b _ p;destruct p;try discriminate;destruct v;try discriminate;cbn[Ydtn];intro Key;apply bool_decide_spec in Key;subst.
intros s t r _ E _ Own.
apply(Ytv start t(Yl t)eq_refl).
exact(Yduc start s t _ r E(Ytv start(Yl s)s eq_refl Own)). }
destruct(Ydtv start entry(YiX start)M Visit(fun b sys At Path=>Ytv start b(Yl b)eq_refl(Seed b sys At Path))Assign Calls)as(before&upper&Layout&H&Out&Hp&Mem&D&B&G&Grow&Cap).
destruct(proj1(Ytv start(Yl before)before eq_refl Layout))as(top&ws&lo&hi&bs&storage&Old&Fields).
unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
exact(Ydtw start before entry upper H Out Hp Mem D B G Grow Cap(ex_intro _ ws(ex_intro _ lo(ex_intro _ hi(ex_intro _ bs(ex_intro _ storage Fields)))))).
Qed.
Theorem Ydz8 input ctxt s0 k entry:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_compute_state_root)entry ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Yduf) ->exists ws lo hi bs storage upper cache,Yo entry cache/\aligned 3 cache/\w2n cache<=w2n Yz/\
Ya entry(strlit "out")upper/\YN0 entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y2Q start entry upper ws lo hi bs storage.
Proof.
intros D start Visit U P Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Seed:forall b sys,reached QG.entry_call start YaV b ->reached YaV b system sys ->YiX start b).
{ intros b sys At First;destruct(Ydv5 input ctxt s0 k sys 0 D(Yn _ _ _ _ _ _ At First)(N.le_0_l _)U P)as(b' &hp&ws&lo&hi&bs&storage&At' &_&H&Layout&O).
pose proof(YfH start b b'(proj1 M)At At')as ->.
exact(YduY start b' hp ws lo hi bs storage H Layout O). }
apply(Ydz7 start entry M Visit Seed).
exact(fun b At=>Ydug start b M(Yae _ _ _ D)U P At(Calls b At)).
Qed.
End QaqM.
Module QaqN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qap7 Qaog QamF QamG Qaoe Qu7 QaoM Qaob Qan QdD QbE Qai Qalz Qalb QCh Qam QhC QaoN QaoJ QaoL Qvu QbG QaqI Qaok Qaoj QamE Qaoh QanH QaoV Qaod Qd0 QcA Qal8 QaqJ QaqK Qamb Qamk QaoK.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QaqL QapO QapC Qapq QBS QamR Qal9 Qad Qaq4 Qan1 Qaoj Qaod QaqJ QamF QamE Qch QanI Qal7.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[Qapq.digest;Ydxy].
Proof. vm_compute;reflexivity. Qed.
Theorem Ydz9 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YgJ start ->Ydz5 start ->forall node h en site caller args,reached QG.entry_call start replay en ->lreach replay en site caller ->YN site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,YKe caller hp live kinds/\live node.
Proof.
intros M B Constants P S Sites Entry node h en site caller args Outer At Here Case Cell NZ.
destruct(Ydz6 start M B Constants P S Entry)as(Writers&Packets).
pose proof(YdwE start M B Constants P S Writers)as Registry.
assert(In:List.In site(List.filter root_call(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(Graph:YdkA caller h).
{ rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_& <-).
- destruct Case as[(_&Local)|(Bad&_)];[|discriminate Bad].
destruct(YdyX start en caller M B P S Sites Registry Outer At)as(g&hp&out&root&live&kinds&H&G).
unfold Ya in Local,H;rewrite H in Local;injection Local as<-.
exists hp,out,root,(n2w 1),live,kinds;exact G.
- destruct Case as[(Bad&_)|(_&Local)];[discriminate Bad|].
destruct(Ydxz en caller At)as(s&Visit&Path&Mark).
destruct(Entry en Outer)as(ws&cache&lo&hi&Floor&Space&Hp&Al&Lim&Fit&Hi&Ws&Layout&Source&Tables&Trie).
destruct(Ydz3 start en s cache ws lo hi M B Constants P S Outer Floor ltac:(lia)Hp Al Lim Fit Hi Ws Layout Source Tables Trie Visit)as(g&out&H&_&_&hp&row&root&live&kinds&_&_&_&G&Paths&_).
assert(Id:g=h)by(unfold Ya in Local,H;rewrite(YiR _ _ _ _ _(proj2 ProofBatch0064.QamF.account_checked)Path),H in Local;now injection Local);subst g.
destruct(Ydwz start M B Constants P S Sites Packets en s h out Outer Visit H)as(Plain&Opt).
destruct(Ydoz start en s h out(n2w 1)M B Outer Visit H Plain Opt)as(Atomic&Bind).
assert(Same:forall a b:state 64 F,Yl b=Yl a ->YOn a h out(n2w 1) ->YOn b h out(n2w 1)).
{ intros a b E;change(YOn(Yl a)h out(n2w 1) ->YOn(Yl b)h out(n2w 1));now rewrite E. }
assert(Init:YOn s h out(n2w 1))by(exists hp,root,live,kinds;auto).
destruct(Ydxj s caller _ _ Same Atomic Bind Init Path Mark)as(endhp&r&l&k&Graph&_).
exists endhp,out,r,(n2w 1),l,k;exact Graph. }
destruct Graph as(hp&out&root&sec&live&kinds&H&_&_&_&_&_&Blocks&Fd& (Data&_) & (Root&_) &Valid&_).
rewrite Cell in Root;injection Root as<-.
exists hp,live,kinds;split;[apply Ydk4;exact(conj H(conj Blocks(conj Fd Data)))|destruct Valid;congruence].
Qed.
End QaqN.
Module QaqO.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QaqL Qaoj QaoM Qvu QbG QbE Qai Qan1 Qamq Qapn QG QQ Qch QXs Qc8.
Open Scope N_scope.
Theorem YdzA {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YzQ ->YhR start key) ->YgJ start ->Ydz5 start ->YcHr start.
Proof.
intros M B Constants Driver Data.
destruct(YgD start M B(YgE _(proj1 M)Driver))as(P&S).
destruct(Ydz6 start M B Constants P S Data)as(Entry&Packets).
pose proof(YdwE start M B Constants P S Entry)as Registry.
pose proof(Ydwz start M B Constants P S Driver Packets)as Accounts.
exact(Ydrr start M B P S Registry(YdyS start M B Driver)
(YdsT start M B P S Registry Accounts)).
Qed.
End QaqO.
Module QaqP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm QtI QanQ QanR Qb2 QTc QanT QPl QaN Qet QmO QanS.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation system:=(Yi guestFn_process_unchecked_system_transaction).
Import QanU QanW QanV QanX.
Import SourceSemantics.
Import Qaj QrW Qjv Qank Qany Qlg Qam Qav QeR QbE Qai.
Local Opaque guestAst.
Import QaqH QaqL QaqM Qch QbG Qvu Qc8.
Theorem YdzB input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Yduf) ->Ydz5 start.
Proof.
intros D start Sites Writers en En.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(P&S).
destruct(Ydz8 input ctxt s0 k en D En P S Writers)as(ws&lo&hi&bs&storage&upper&cache&Hp&Al&Cap&Out&Buf&Gap&Prepared).
pose proof Prepared as(_&Low&Sp&Hi&Older&Ws&Layout&_).
exists ws,cache,lo,hi;split;[exact Low|split;[exact Sp|split;[exact Hp|split;[exact Al|split;[exact Cap|split;[lia|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]]].
exact(Ydz0 start en cache upper bs storage ws lo hi M B(YZG input ctxt s0 k D)P S Sites En Hp Al Cap Out Buf Gap Prepared).
Qed.
End QaqP.
Module Q9I.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Parameters.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QanK QanM QanL QanN Qvi QaS Qbh QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QanP Qalg Qan5 Qeq Qd0 QoW QcA QamQ QbL QQ Qo0 QbI Qdm QtI QanQ QanR Qb2 QTc QanT QPl QaN Qet QmO QanS.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation system:=(Yi guestFn_process_unchecked_system_transaction).
Import QanU QanW QanV QanX.
Import SourceSemantics.
Import Qaj QrW Qjv Qank Qany Qlg Qam Qav QeR QbE Qai.
Local Opaque guestAst.
Import QaqH QaqL QaqM Qch QbG Qvu Qc8 QaqN QaqO QXs QBS QaqP.
Theorem YdzC input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Yduf) ->YcHr start/\forall node h en site caller args,reached QG.entry_call start replay en ->lreach replay en site caller ->YN site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,YKe caller hp live kinds/\live node.
Proof.
intros D start Sites Writers.
pose proof(YdzB input ctxt s0 k D Sites Writers)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(P&S).
split;[exact(YdzA start M B(YZG input ctxt s0 k D)Sites Entry)|exact(Ydz9 start M B(YZG input ctxt s0 k D)P S Sites Entry)].
Qed.
End Q9I.
Module QaqQ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qcc Qbu QdN QagN Qax QaU Qbn Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QcR Qam Qbk QU Qab QaJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YdzD:=keeps_key(strlit "cur_cont")Ymw.
Fixpoint open_callee(fuel:nat)f:bool:=if bool_decide(f=strlit "frame_open")then true else if Ymw f then true else
match fuel with O=>false|S d=>match FLOOKUP Yh f with|Some(_, (b,_))=>YeN YdzD(open_callee d)b|None=>false end end.
Definition YdzE {F} root(start:state 64 F)rec:=exists en t v,reached root start(Yi guestFn_frame_open)en/\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return v),t) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Section Origins.
Context {F:Type}(root:prog 64)(start:state 64 F)(rec:word 64).
Hypothesis Code:code start=Yh.
Let P(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YdzE root start rec.
Local Lemma stable_origin q:YdzD q=true ->Yd0 root start P q.
Proof. intros Stable s r t At Prior Run Flow Cur;apply Prior;exact(eq_trans(eq_sym(Yar _ _(proj2 active_writer_table)(q,s)(YP _ _ Code _ _ At)Stable r t Run))Cur). Qed.
End Origins.
Import extra.
Import Qa9R.
End QaqQ.
Module QaqR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa9Q Qa9R Qag Qcc QaJ Qeh Qa62 QcW QbZ FrameIterationWork QN QT QJ Qaf Qac Qbk Qat QaE QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YdzF {F}(s z:state 64 F)(b:word 8)result:code s=Yh ->Ya s(strlit "op")(w2w b:word 64) ->YbMW(w2n b)=false ->evaluate(dispatcher,s)=(result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C Arg Ordinary Run.
destruct(YbMZ s(w2n b)(w2n_lt b)Arg)as(n&leaf&Route&Same& [Bad|(Keeps&_)]).
- congruence.
- rewrite Same in Run;exact(Yar _ _(proj2 active_writer_table)(leaf,s)C Keeps result z Run).
Qed.
End QaqR.
Module Qu1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhm Qay Qam Qdj QaEz QaB QcJ QU QQ QaL QaG QZ Qaa QaF Qi7 Q5z Qrn Qe2 QdL.
Open Scope N_scope.
Import Parameters.
Import QG QiY QadM QBZ QkZ QaC Qde Qbr Qg2 Qabv QgE QadN QadO Qaj Qai QbE Qab QAl Qau QjL QQ.
Import lemmas.
Local Opaque evaluate Yh.
Import QadP QoR QdY Qaw QaY Qak.
Lemma YdzG {F}(s t:state 64 F)ret:FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->evaluate(Yd3k,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YFP(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YFP in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in*.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(YapI s w G n)as(snap&size&L&Q&Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite Sync in Q;injection Q as<-;rewrite w2n_n2w in Less;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YdzH {F}(s t:state 64 F)arg:code s=Yh ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Size Call;destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(Yd3k,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdzG en z rv);[exact(Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma YdzI {F}(s t:state 64 F):code s=Yh ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->evaluate(QdY.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Size Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_epilogue")=Some([],(Yi guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
cbv[Yi guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydv _ _ _ _ _(fun x y v H=>Yiq p eq_refl x y _ H)Body)as(mid&Choose&End)end.
assert(Same:Yl mid=Yl en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YdzH en mid(Ya9(strlit "cur_cont")24)C Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;exact Same.
Qed.
End Qu1.
Module Qqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc.
Lemma YdzJ {F}(iter site mid:state 64 F):follows_route Ywd YU iter Yl8 site ->evaluate(YfX,Ya0 iter)=(None,mid) ->reached YU iter QdY.epilogue_call mid.
Proof.
intros(q1&s1& [= <-] &E1&q2&u& [= <-] &E2&q3&s3& [= <-] &E3&q4&p& [= <-] &E4&_)Step.
assert(S1:s1=Ya0 iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Eval)];[discriminate Bad|].
change(evaluate(YfX,Ya0 iter)=(None,u))in Eval;assert(Eq:u=mid)by(congruence);subst u.
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,p))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
eapply reached_child;[|apply seq_left_run];eapply reached_child;[|exact E4];eapply reached_child;[|exact E3];eapply reached_child;[|exact E2];eapply reached_child;[apply reached_root|exact E1].
Qed.
End Qqa.
Module QbO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcv QY Qak QQ Qap QcZ QN8 Qkf Qa8 Qbl QbV QLT Qv3 Qy7 QhO.
Open Scope N_scope.
Import QBs QpS Qjo QaMV.
Inductive nested_frames:word 64 ->list(word 64) ->list(word 64*word 64) ->Prop:=
|single_frame ev root:YH ev ->w2n root+104<=w2n ev ->nested_frames root[] [(ev,root)]
|allocated_child root stack parent prev tail child rec:nested_frames root stack((parent,prev)::tail) ->YH child ->w2n child+280<=w2n prev ->w2n rec+104<=w2n child ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail).
Lemma YaN root stack fs:nested_frames root stack fs ->match fs with[]=>False|(ev,rec)::tail=>Yjo ev rec tail/\ YcMT ev rec root stack end.
Proof.
intro Frames;induction Frames as[ev root Frame Gap|root stack parent prev tail child rec Old IH Frame Below Gap].
- split;[split;[exact Frame|split;[exact Gap|intros f I;contradiction]]|split;[now left|intros r I;contradiction]].
- destruct IH as(Geo&Root&Older).
pose proof(YbTy parent prev tail(w2n prev)Geo(N.le_refl _))as Above.
split.
+split;[exact Frame|split;[exact Gap|]].
refine(Yayb _ _ _ _ Above);intros a Bound;split;[right|];lia.
+destruct Geo as((Lo&End&Al) &ParentGap&_).
change(w2n parent+280<=2965299200)in End.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Extend:forall p,YcMS parent prev p ->YcMS child rec p).
{ intros p[->|(Upper&Space)];right;lia. }
split;[exact(Extend _ Root)|intros p[->|I];[now left|exact(Extend _(Older _ I))]].
Qed.
Import QT QN QU Qau QZ Qmy.
Theorem YdzK {F}(s t:state 64 F)root stack parent prev tail kind msg sp ret:mapped s ->Y8 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n prev ->nested_frames root stack((parent,prev)::tail) ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail).
Proof.
intros M(hp&fp&scratch& (_&Fp&Sp) &_&_&Floor&Order&_)Ev Cur K Msg S Below Stack Run.
rewrite S in Sp;injection Sp as<-.
destruct(YaN _ _ _ Stack)as((Parent&Gap&_) &_).
destruct(Y5z s t parent fp sp ret(proj1 M)Ev Fp S Floor Order ltac:(lia)Parent Run)as(child&Ret&Kid&Place&_).
destruct(YbPh s t parent kind msg ret M Ev(ex_intro _ prev Cur)K Msg Run)as(actual&rec&A&EvT&RecT&End);rewrite Ret in A;injection A as<-.
exists child,rec;split;[exact Ret|split;[exact EvT|split;[exact RecT|]]].
apply allocated_child;try assumption;lia.
Qed.
End QbO.
Module QaqS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qcc Qbu QdN QagN Qax QaU Qbn Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QcR Qam Qbk QU Qab QaJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaqQ Qut Qcv Qhr FrameIterationWork.
Local Abbreviation previous_operand:=(panLang.Load One(increment(strlit "rec")(n2w 8)) :exp 64).
Definition pop_origin {F} root(start:state 64 F)rec:=exists en,reached root start YWx en/\eval en previous_operand=Some(ValWord rec).
Import asm.
Import QgP.
Definition YdzL(p:prog 64):=match p with|Assign Global k(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c]))=>bool_decide(k=strlit "cur_cont") &&bool_decide(r=strlit "rec") &&bool_decide(c=n2w 8)
|_=>false end.
Definition pop_leaf p:=YdzD p||YdzL p.
End QaqS.
Module QgC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Fixpoint callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>callees b|Seq a b|If _ a b=>callees a++callees b|DecCall _ _ g _ b=>g::callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Fixpoint rawstores(p:prog 64):nat:=match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>rawstores b|Seq a b|If _ a b=>rawstores a+rawstores b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>rawstores h|panLang.Store de _=>match Yju de with Some _=>0|None=>1 end|StoreByte _ _=>1|_=>0 end.
Definition bodyof f:=match FLOOKUP Yh f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Fixpoint reach(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reach n seen rest else if isW1 f then reach n seen rest else reach n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootS r:=filter(fun f=>negb(isW1 f))(reach 5000[] [r]).
 
Fixpoint alook(al:list(varname*option(varname*N)))(x:varname):option(varname*N):=match al with[]=>None|(y,o)::r=>if bool_decide(y=x)then o else alook r x end.
Definition resolve al e:=match pform e with Some(x,c)=>match alook al x with Some(p,o)=>Some(p,o+c) |None=>None end|None=>None end.
Fixpoint ilook(ix:list(varname*N))(i:varname):option N:=match ix with[]=>None|(j,b)::r=>if bool_decide(j=i)then Some b else ilook r i end.
Definition one al e n:=match resolve al e with Some(x,o)=>[(x,o+n)] |None=>[]end.
Definition onei al(ix:list(varname*N))e n:=match resolve al e with Some(x,o)=>[(x,o+n)]
|None=>match ipat e with Some(x,i,k,_)=>match alook al x,ilook ix i with Some(p,o),Some b=>[(p,o+b*w2n k)] |_,_=>[]end|None=>[]end end.
Section Inf.
Variable sp:funname->list(nat*N).
Definition callreq al ix f args:=if isW1 f then match wreq1 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs|None=>[]end
else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[]end)(sp f).
Fixpoint ireq al ix(se:senv)(p:prog 64):list(varname*N):=match p with|Seq a b|If _ a b=>ireq al ix se a++ireq al ix se b|While g b=>ireq al(ixadd g ix)se b|Dec y sh e b=>ireq((y,resolve al e)::al)ix((y,sh)::se)b|DecCall y sh f args b=>callreq al ix f args++ireq((y,None)::al)ix((y,sh)::se)b|panLang.Call o f args=>callreq al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq((key,None)::al)ix se h|_=>[]end|panLang.Store de dv=>match Yju de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[]end end|StoreByte de _=>onei al ix de 1|_=>[]end.
End Inf.
Definition maxreq(rs:list(varname*N))(x:varname):N:=fold_left(fun m r=>if bool_decide(fst r=x)then N.max m(snd r)else m)rs 0.
Fixpoint idx {A}(l:list A)(n:nat):list(nat*A):=match l with[]=>[] |a::r=>(n,a)::idx r(S n)end.
Definition YdzM(sp:funname->list(nat*N))(f:funname):list(nat*N):=let ps:=params f in let rs:=ireq sp(map(fun p=>(fst p,Some(fst p,0)))ps)[]ps(bodyof f)in
filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint tlook(t:list(funname*list(nat*N)))(f:funname):list(nat*N):=match t with[]=>[] |(g,s)::r=>if bool_decide(g=f)then s else tlook r f end.
Fixpoint iter(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t|S n=>iter n fs(map(fun f=>(f,YdzM(tlook t)f))fs)end.
Definition roots:=map strlit["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";
"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_p256verify"].
Definition allS:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS r))roots[].
Definition T:=iter 30 allS[].
Definition spT:=tlook T.
Definition rootok(r:funname):bool:=let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)[] [] [] [] (bodyof r) &&forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)[])calleesHere.
Definition closed:=map strlit["pre_identity";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp2_to_g2";"pre_bls_map_fp_to_g1"].
Example closed_ok:forallb rootok closed=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed.
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YdzN:rootok r=true.
Proof. pose proof closed_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YdzO f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))[]f=true.
Proof. intro M;pose proof YdzN as A;apply andb_true_iff in A as(_&A);rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
Lemma YdzP:chk isW1 wreq1 spT(fun g=>memb g(rootS r))[] [] [] [] (bodyof r)=true.
Proof. pose proof YdzN as A;apply andb_true_iff in A;tauto. Qed.
Lemma okH0:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok0:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Lemma okG0 q(u:state 64 F):reached(bodyof r)start q u ->okG H[]u.
Proof. intros _ g c p I;destruct I. Qed.
Theorem YdzQ b0 e0 de dv(s:state 64 F)dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(YdjV isW1 wreq1 spT _[]H(bodyof r)start[] []C Hd HS HAall YdzP okG0 okH0 sok0 YdzO b0 e0 de dv s dst). Qed.
Theorem YdzR b0 e0 q(s:state 64 F)f args:act isW1(bodyof r)start b0 e0 q s ->YN q f args ->isW1 f=true ->exists rs,wreq1 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(YdjW isW1 wreq1 spT _[]H(bodyof r)start[] []C Hd HS HAall YdzP okG0 okH0 sok0 YdzO b0 e0 q s f args). Qed.
End Closed.
End QgC.
Module QJZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ Qq6 Qun Qd0 QJf SiteTracker Qci Qbt QbX.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YdzS:renv:=[(strlit "u256_ws",216)].
Example dk_checked:itrk dv_rl YdzS[]dv_env dv_ie YZj=true/\
forallb(fun q=>match q with panLang.Store de _=>match Yju de with None=>true|_=>false end|StoreByte _ _=>false|_=>true end)(subs YZj)=true/\
Ypt YZj=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdzT {F}(en out:state 64 F)rv(q r m n ws addr:word 64):code en=Yh ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->1<=w2n n ->w2n n<=w2n m ->w2n n<=8 ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->evaluate(Yi guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hq Hr Hm Hn N1 Nm N8 M16 Bq Br Gw Bw E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct dk_checked as(A&Syn&Chk).
destruct dv_checked as(_&Kmn&Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km&Nm') &Kn) &Nn').
assert(O:okH H dv_env en).
{ intros x c p[Eq|[Eq|[]]]L;injection Eq as<- <-;[unfold Ya in Hq;rewrite Hq in L|unfold Ya in Hr;rewrite Hr in L];injection L as<-;unfold H;lia. }
assert(Oi:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m;split;[exact Hm|lia]|exists n;split;[exact Hn|lia]]. }
assert(R:rok dv_rl en).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;unfold Ya in Hm,Hn;rewrite Hm in La;rewrite Hn in Lb;injection La as<-;injection Lb as<-;exact Nm. }
assert(Kw:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))YZj=true).
{ unfold root_keeps in Rk;rewrite forallb_forall in Rk;exact(Rk(strlit "u256_ws",640)(or_introl eq_refl)). }
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YGJ _ 640(or_introl eq_refl)).
assert(HG:forall p(x:state 64 F),lreach YZj en p x ->okG H YdzS x).
{ intros p x Rx g c p0[Eq|[]]L;injection Eq as<- <-.
rewrite(proj2(Yal _ _ Cl YZj en p x C Kw(Yac _ _ _ _ Rx)))in L;rewrite Gw in L;injection L as<-;unfold H;lia. }
assert(RK:forall p(x:state 64 F),lreach YZj en p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as<- <-.
rewrite(YiR _ _ en p x(proj2(andb_true_iff _ _)(conj Km Nm'))Rx)in La.
rewrite(YiR _ _ en p x(proj2(andb_true_iff _ _)(conj Kn Nn'))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
assert(So:sok[]en)by(intros x sh G;discriminate G).
destruct dvC_ok as(A1&A2&A3).
assert(Split:forall q0(u:state 64 F),reached YZj en q0 u ->lreach YZj en q0 u \/exists g,In g dvC/\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(Ydjx YZj en dvC C(fun f I=>Yru f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>Yru f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:Ye0 YZj en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g&Ig&Iq)].
+pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(Yju de)eqn:Ko;[discriminate K|].
pose proof(Ydjt dv_rl YdzS H YZj en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK[]dv_env dv_ie de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply YYd;unfold H in Bd;lia.
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g&Ig&Iq)].
+pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(Yg3 YZj en addr C Lay(YZj,en)(reached_root _ _)Chk _ out E).
Qed.
End QJZ.
Module QaqT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ Qq6 Qun Qd0 QJf SiteTracker Qci Qbt QbX QJZ QaXm QCr QaXl QGP Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Example scan_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_suffix=true.
Proof. vm_compute;reflexivity. Qed.
 
Example body_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End QaqT.
Module QKO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ Qq6 Qun Qd0 QJf SiteTracker Qci Qbt QbX QJZ QaXm QCr QaXl QGP Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaqT Qay QaB QAA QCr QGL QaXj QaXk QfI QQ QaY QaXl QaXm.
Import extra.
Local Opaque Yh guestAst evaluate dispatcher.
 
Theorem YdzU {F}(s t:state 64 F)q r m n addr:code s=Yh ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached YXJ s(Yi guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yi guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->evaluate(YXJ,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&L&Body&_& ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn YXJ)in Bad;cbn[YXJ evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yh(strlit "divmnu")=Some(Yazh,(Yi guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(Yct3 _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:Ya en(strlit "q")q/\Ya en(strlit "r")r/\Ya en(strlit "m")m/\Ya en(strlit "n")n)by(unfold en,Ya;cbn[Yazh set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe&Re&Me&Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite<-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(Yctg en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
Theorem YdzV {F}(s t:state 64 F)q r m n addr ret:mapped s ->YU7 s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s(Yi guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yi guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaD YbTa _ s t ret eq_refl Run)as(a&Reset&Rest).
assert(L1:YU7 a q r m n)by(eapply(Yctj YbTa s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YTh _(Ytn 4)YbTa eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YQ _ _ _ _ Reset M).
destruct(Ycti(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b&Clear&Body&W).
assert(L2:YU7 b q r m n)by(eapply(Yctj YbTb a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb&Rb&Mb&Nb);pose proof(YQ _ _ _ _ Clear Ma)as MapB.
destruct(YaD YXJ Yazg b t ret eq_refl Body)as(v&Divide&Finish).
assert(Reach:reached division_tail s YXJ b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(YdzU b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv(Yn _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YTh _(Ytn 4)Yazg ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
Theorem YdzW {F}(s t:state 64 F)q r m n addr ret:mapped s ->YU7 s q r m n ->0<w2n n ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s(Yi guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->evaluate(Yi guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite QGL.YaO0 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Lh:YU7 h q r m n)by(unfold h,YU7,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(Ycti(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g&Clear&GE&ClearMem).
assert(Lg:YU7 g q r m n)by(eapply(Yctj YbTZ h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YQ _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YTh _(Ytn 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(YbTe g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> &Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite QGL.YaO0;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(YdzV g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(Yn _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia||assumption.
Qed.
 
Theorem YdzX {F}(s t:state 64 F)q r m n ws addr ret:mapped s ->YU7 s q r m n ->0<w2n n ->w2n n<=8 ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M L Pn N8 Mm Bq Br Gw Bw E.
refine(YdzW s t q r m n addr ret M L Pn Mm Bq Br _ E).
intros en out rv Re Hq Hr Hm Hn Nm Ev.
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YGJ _ 640(or_introl eq_refl)).
pose proof(proj2(Yal _ _ Cl scan_suffix s _ en(proj1 M)scan_keeps_ws Re))as Gen.
rewrite Gw in Gen.
exact(YdzT en out rv q r m n ws addr(YP _ _(proj1 M)_ _ Re)Hq Hr Hm Hn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bq Br Gen Bw Ev).
Qed.
End QKO.
Module QHI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ Qq6 Qun Qd0 QJf SiteTracker Qci Qbt QbX QJZ QaXm QCr QaXl QGP Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaqT Qay QaB QAA QCr QGL QaXj QaXk QfI QQ QaY QaXl QaXm.
Import extra.
Import QKO QIU QIc QaX QaO Qbw QaKf QG QEZ QaKv Qab QaC Qa0.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YdzY(key:mlstring)i:exp 64:=RField i(Var Local key).
Definition zero_guard(key:mlstring)(ret:exp 64):prog 64:=If(Cmp asm.Equal(Op asm.Or[YdzY key 0;YdzY key 1;YdzY key 2;YdzY key 3])(panLang.Const(n2w 0)))
(panLang.Return ret)panLang.Skip.
Lemma YdzZ {F}key ret(s t:state 64 F):evaluate(zero_guard key ret,s)=(None,t) ->YPA s key.
Proof.
unfold zero_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YdzY key 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YdzY key 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YdzY key 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YdzY key 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|unfold YdzY in A;auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|unfold YdzY in B;auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|unfold YdzY in C;auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|unfold YdzY in D;auto]].
change(evaluate(panLang.Return ret,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s ret);[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
 
Fixpoint never_normal(p:prog 64):bool:=match p with|Call None _ _|panLang.Return _=>true|Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>never_normal b|_=>false end.
Lemma Ydza {F} p:never_normal p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Ck st fin E.
- destruct(YdV _ _ _ _ _ _ E)as(val&u&_&Body&_);exact(IHp Ck _ _ Body).
- destruct(Ya3 _ _ _ _ E)as(u&_&Body);exact(IHp2 Ck _ _ Body).
- destruct o;[discriminate Ck|exact(Yb92 _ _ _ _ E)].
- destruct(YcHl _ _ _ _ _ _ _ E)as(en&last&_&Body&_);exact(IHp Ck _ _ Body).
- exact(Yazs(panLang.Return e)eq_refl st fin E).
Qed.
Fixpoint framed_t key(p:prog 64):bool:=never_normal p||framed key p||match p with|If _ a b|Seq a b=>framed_t key a&&framed_t key b|_=>false end.
Lemma Ydzb key p:framed_t key p=(never_normal p||framed key p||match p with|If _ a b|Seq a b=>framed_t key a&&framed_t key b|_=>false end).
Proof. destruct p;reflexivity. Qed.
Lemma Ydzc {F} key p:framed_t key p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intros Ck st fin E;rewrite Ydzb in Ck;
(destruct(never_normal _)eqn:Nn;[destruct(Ydza _ Nn _ _ E)|]);
(destruct(framed key _)eqn:Fr;[exact(Ybi key _ Fr st fin None E Logic.I)|]);cbn[orb]in Ck;try discriminate Ck;apply andb_true_iff in Ck as(A&B).
- destruct(Ya3 _ _ _ _ E)as(u&Ea&Eb);rewrite(IHp2 B _ _ Eb);exact(IHp1 A _ _ Ea).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;lazymatch type of E with context[if ?c then _ else _]=>destruct c end;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
Qed.
Fixpoint slot_t(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed_t key a&&slot_t key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_t key rest b|conditional_yes::rest,If _ a _=>slot_t key rest a|conditional_no::rest,If _ _ b=>slot_t key rest b|seq_first::rest,Seq a b=>framed_t key b&&slot_t key rest a|_,_=>false end.
Theorem Ydzd {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->slot_t key ds p=true ->code s=Yh ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yh)by(exact(Yfi _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;first[apply andb_true_iff in Frame as(Safe&Next)|rename Frame into Next];rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];exact(Ydzc _ _ Safe _ _ ltac:(eassumption)).
+inversion Edge;subst;[reflexivity|];exact(Ydzc _ _ Safe _ _ ltac:(eassumption)).
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y2o;exact Safe.
+destruct(Yma _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y2o;exact Safe.
Qed.
Definition Ydze:=Yi guestFn_u256_mulmod.
Example mulmod_guard_shape:exists x sh e rest,Ydze=Seq(zero_guard(strlit "m")(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))(Dec x sh e rest).
Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Definition Ydzf(k:word 64):prog 64:=TailCall(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local(strlit "m")].
Definition Ydzg k(p:prog 64):=match p with Call None f[Var Local u;panLang.Const w;Var Local b]=>bool_decide(f=strlit "digits_divmod") &&bool_decide(u=strlit "u") &&bool_decide(b=strlit "m") &&bool_decide(w=k)|_=>false end.
Definition Ydzh:=[seq_second;declaration_tail;seq_first;conditional_yes;binding_tail;seq_second;seq_second].
Definition Ydzi:=[seq_second;declaration_tail;seq_second;binding_tail;seq_second;seq_second].
Example small_site_route:unique_route Ydzh(Ydzg(n2w 4))Ydze(Ydzf(n2w 4)) /\
slot_t(strlit "m")Ydzh Ydze=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example full_site_route:unique_route Ydzi(Ydzg(n2w 16))Ydze(Ydzf(n2w 16)) /\
slot_t(strlit "m")Ydzi Ydze=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma Ydzj {F}(call:state 64 F)key k pc ls sh:code call=Yh ->YPA call key ->QJ.entry_call call(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local key]pc ls sh ->pc=scan_body/\Ya(set_locals ls(dec_clock call))(strlit "m")k/\YPA(set_locals ls(dec_clock call))(strlit "d").
Proof.
intros Cc(j&limb&J&Read&Nz)(vs&Args&Lookup&Cl).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)key)as[b|]eqn:B;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Cc in Lookup;destruct(Yct3 _ _ _ _ Fn _ _ _ _ Lookup)as(-> & ->).
split;[reflexivity|split].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
 
 
End QHI.
Module QK7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ Qq6 Qun Qd0 QJf SiteTracker Qci Qbt QbX QJZ QaXm QCr QaXl QGP Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaqT Qay QaB QAA QCr QGL QaXj QaXk QfI QQ QaY QaXl QaXm.
Import extra.
Import QKO QKk QKN QGP QHY QaZ Qaa QaN QIU QIc QG QHI.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Ydzk {F} k sh e p root(start s t:state 64 F)ret:reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(Some(panSem.Return ret),t) ->exists v last,eval s e=Some v/\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros Site Run;destruct(YDD _ _ _ _ _ _ _ _ _ Site Run)as(v&last&Read&_&At&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final);rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
exists v,last;split;[exact Read|split;[exact At|split;[exact Tail|rewrite Final;reflexivity]]].
Qed.
Theorem Ydzl {F}(s t:state 64 F)ws m up addr ret:mapped s ->Ya s(strlit "u")up ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "m")m ->w2n m<=16 ->YPA s(strlit "d") ->w2n ws+640<=dimword 64 ->w2n ws+624<=w2n addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Hu Ws Hm Mb Nz Room Above E.
destruct(Ydzk _ _ _ _ _ _ _ _ _(reached_root scan_body s)E)as(q&z1&Q&R1&T1&F1).
change(eval s(YctD 216)=Some q)in Q;rewrite(YctE s ws 216 Ws)in Q;injection Q as<-.
destruct(Ydzk _ _ _ _ _ _ _ _ _ R1 T1)as(r&z2&Rr&R2&T2&F2).
lazymatch type of Rr with eval ?st _=_=>change(eval st(YctD 352)=Some r)in Rr;rewrite(YctE st ws 352 Ws)in Rr end;injection Rr as<-.
destruct(Ydzk _ _ _ _ _ _ _ _ _ R2 T2)as(v&z3&Pv&R3&T3&F3).
lazymatch type of Pv with eval ?st _=_=>change(eval st(YctD 560)=Some v)in Pv;rewrite(YctE st ws 560 Ws)in Pv end;injection Pv as<-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Lh:Ya head(strlit "v")(ws+n2w 560)%w/\Ya head(strlit "m")m/\Ya head(strlit "q")(ws+n2w 216)%w/\
Ya head(strlit "r")(ws+n2w 352)%w/\FLOOKUP(locals head)(strlit "d")=FLOOKUP(locals s)(strlit "d")).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Lh as(Vh&Mh&Qh&Rh&Dh).
assert(Nh:YPA head(strlit "d"))by(destruct Nz as(j&limb&J&Read&Nz);exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite Dh;exact Read|exact Nz]]).
assert(Memh:memory head=memory s)by reflexivity.
assert(Ch:code head=Yh)by exact(proj1 M).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560)by(apply Yq;lia).
destruct(YaD YbTk _ head z3 ret eq_refl T3)as(a&Pack&Pair).
destruct(Yctm head a _ addr Ch Vh Nh ltac:(rewrite W560;lia)Pack)as(Ka&i&dg&I&Dom&Cell&Dnz).
pose proof(YhL _ _ _ _ Pack)as La.
assert(Ca:code a=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pack)Ch).
assert(Ra:reached scan_body s Yazb a)by(eapply Yn;[exact R3|eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]]).
assert(Va:Ya a(strlit "v")(ws+n2w 560)%w)by(unfold Ya;rewrite La;exact Vh).
destruct(Yctn a z3 "n" "v" (panLang.Const(n2w 8))_ _(n2w 8)ret Ca Va eq_refl Pair)as(n&mid&last&Nb&MG&Clause&Rb&Eb&Mt).
pose proof(Clause i dg eq_refl I Dom Cell Dnz)as Npos.
lazymatch type of Eb with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yh)by(rewrite<-(YP _ _ Ca _ _ Rb);reflexivity).
assert(Mmb:eval b(local_arg "m")=Some(ValWord m))by(unfold b;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE,La,Mh;reflexivity).
assert(Ub:Ya b(strlit "u")up)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hu).
destruct(Yctn b last "mm" "u" (local_arg "m")scan_suffix up m ret Cb Ub Mmb Eb)as(mm&mid2&last2&Mb2&MG2&_&Ru&Eu&Mt2).
lazymatch type of Eu with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Ru':reached scan_body s scan_suffix u)by(eapply Yn;[eapply Yn;[exact Ra|exact Rb]|exact Ru]).
assert(Lu:YU7 u(ws+n2w 216)%w(ws+n2w 352)%w mm n).
{ unfold YU7;repeat split;unfold Ya,u,b;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE,?La;try reflexivity;first[exact Qh|exact Rh]. }
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Ru').
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YGJ _ 640(or_introl eq_refl)).
pose proof(proj2(Yal _ _ Cl scan_body s scan_suffix u(proj1 M)body_keeps_ws Ru'))as Gu;rewrite Ws in Gu.
assert(Wq:w2n(ws+n2w 216)%w=w2n ws+216)by(apply Yq;lia).
assert(Wr:w2n(ws+n2w 352)%w=w2n ws+352)by(apply Yq;lia).
change(w2n(n2w 8:word 64))with 8 in Nb.
pose proof(YdzX u last2 _ _ mm n ws addr ret Mu Lu ltac:(lia)ltac:(lia)ltac:(lia)ltac:(rewrite Wq;lia)ltac:(rewrite Wr;lia)Gu ltac:(lia)Eu)as K.
rewrite F1,F2,F3,Mt,Mt2,K.
change(memory u)with(memory mid2);rewrite(f_equal fst MG2:memory mid2=memory b).
change(memory b)with(memory mid);rewrite(f_equal fst MG:memory mid=memory a);exact Ka.
Qed.
 
End QK7.
Module QzN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP Qag QCQ Qq6 QgC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition rootok2(r:funname):bool:=let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)statT[] [] [] (bodyof r) &&forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)statT)calleesHere&&root_keeps(bodyof r).
Definition closed2:=map strlit["pre_ecrecover";"pre_p256verify"].
Example closed2_ok:forallb rootok2 closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed2.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis Start:okG H statT start.
Lemma Ydzm:rootok2 r=true.
Proof. pose proof closed2_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma Ydzn f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))statT f=true.
Proof. intro M;pose proof Ydzm as A;apply andb_true_iff in A as(A&_);apply andb_true_iff in A as(_&A);rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
Lemma c2_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))statT[] [] [] (bodyof r)=true.
Proof. pose proof Ydzm as A;apply andb_true_iff in A as(A&_);apply andb_true_iff in A;tauto. Qed.
Lemma Ydzo:root_keeps(bodyof r)=true.
Proof. pose proof Ydzm as A;apply andb_true_iff in A;tauto. Qed.
Lemma c2_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C Ydzo Start q u). Qed.
Lemma okH2:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok2:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem Ydzp b0 e0 de dv(s:state 64 F)dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(YdjV isW1 wreq1 spT _ statT H(bodyof r)start[] []C Hd HS HAall c2_chk c2_HG okH2 sok2 Ydzn b0 e0 de dv s dst). Qed.
Theorem Ydzq b0 e0 q(s:state 64 F)f args:act isW1(bodyof r)start b0 e0 q s ->YN q f args ->isW1 f=true ->exists rs,wreq1 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(YdjW isW1 wreq1 spT _ statT H(bodyof r)start[] []C Hd HS HAall c2_chk c2_HG okH2 sok2 Ydzn b0 e0 q s f args). Qed.
End Closed2.
End QzN.
Module QvT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP Qag QCQ Qq6 QgC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QHI QK7 QIU QIc QaX Qbw Qcl QaT Qax QbC QcP QG QzN QGP QCr QGL QKO QHY QKk QIb QHC QaZ QQ QIt QaO QAA Qab Qun QJf Qci.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=match collect_sites(Yi4 mark)root with[]=>true|_=>false end&&excludes_site(YhY mark(Yi4 mark))(fun _=>true)root&&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F)q:YpW mark parent ->root_ok root mark=true ->code start=Yh ->reached root start q s ->mark q=true ->exists x,reached root start parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_)Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Ro&Off);apply andb_true_iff in Ro as(Cs&Initial);apply negb_true_iff in Off.
destruct(Yf2 mark _ _ D P root start s q C Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C R Matched)as I.
assert(G:YeY(Yi4 mark)root=[parent]).
{ unfold YeY in*;destruct(collect_sites _ root);[exact Only|discriminate Cs]. }
rewrite G in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(YNY rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=Yh ->reached root start goal last ->exists entry,reached root start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route route_root_ok]in H,Ro;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail);apply andb_true_iff in Ro as(Ro1&Ro2).
destruct(IH b Tail Ro2 C R)as(u&At&Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Parents Ro1 C At(YbQg _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Lemma entry_sok {F}(s:state 64 F)f args bd ls rt:code s=Yh ->QJ.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs&Av&L&_);unfold lookup_code in L;rewrite C in L;unfold params.
destruct(FLOOKUP Yh f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YO8 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdjP;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(YdjQ ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdjR _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YO8 _ _ Rel);lia.
Qed.
 
Definition is_if(p:prog 64):bool:=match p with If _ _ _=>true|_=>false end.
Lemma Ydzr {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->is_if a=true ->is_if b=false ->evaluate(a,s)=(None,u).
Proof. intros E Ia Nb;inversion E;subst;[congruence|assumption]. Qed.
Lemma Ydzs {F} root body key ret rest ds mark goal(start s:state 64 F):code start=Yh ->body=Seq(zero_guard key ret)rest ->is_if rest=false ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->slot_t key ds body=true ->hd_error ds=Some seq_second ->reached root start goal s ->YPA s key.
Proof.
intros C Shape NI U Ro Slot Hd At.
destruct(recover_route_at _ _ _ _ _ _ _ U Ro C At)as(v&V&Path).
pose proof(Ydzd _ _ _ _ _ _ _ U Slot(YP _ _ C _ _ V)Path)as Same.
destruct ds as[|d ds];[discriminate Hd|injection Hd as ->].
destruct Path as(q&u&Desc&Edge&_).
rewrite Shape in Edge,Desc;injection Desc as<-.
pose proof(Ydzr _ _ _ _ Edge eq_refl NI)as Selected.
destruct(YdzZ _ _ _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
Definition Ydzt:=Yi guestFn_u256_addmod.
Definition Ydzu:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example addmod_site_route:unique_route Ydzu(Ydzg(n2w 10))Ydzt(Ydzf(n2w 10)) /\
slot_t(strlit "m")Ydzu Ydzt=true/\slot_t(strlit "b")Yq1 YctT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Ydrt:exists x sh f a t,YctT=Seq(zero_guard(strlit "b")(panLang.RStruct(repeat(panLang.Const(n2w 0))8)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example addmod_shape:exists x sh f a t,Ydzt=Seq(zero_guard(strlit "m")(panLang.RStruct(repeat(panLang.Const(n2w 0))4)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example sites_root_ok:forallb(fun r=>route_root_ok(bodyof r)Yq1 YctY YctT&&route_root_ok(bodyof r)Ydzu(Ydzg(n2w 10))Ydzt&&route_root_ok(bodyof r)Ydzh(Ydzg(n2w 4))Ydze&&route_root_ok(bodyof r)Ydzi(Ydzg(n2w 16))Ydze)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yh.
Lemma Ydzv:route_root_ok(bodyof r)Yq1 YctY YctT=true/\
route_root_ok(bodyof r)Ydzu(Ydzg(n2w 10))Ydzt=true/\
route_root_ok(bodyof r)Ydzh(Ydzg(n2w 4))Ydze=true/\route_root_ok(bodyof r)Ydzi(Ydzg(n2w 16))Ydze=true.
Proof. pose proof sites_root_ok as A;rewrite forallb_forall in A;pose proof(A r Ir)as B;repeat rewrite andb_true_iff in B;tauto. Qed.
Lemma Ydzw s:reached(bodyof r)start YctX s ->YPA s(strlit "b").
Proof.
destruct Ydrt as(x&sh&f&a&t&Sh).
exact(Ydzs _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 reached_pack_route)(proj1 Ydzv)(proj2(proj2 addmod_site_route))eq_refl).
Qed.
Lemma Ydzx s:reached(bodyof r)start(Ydzf(n2w 10))s ->YPA s(strlit "m").
Proof.
destruct addmod_shape as(x&sh&f&a&t&Sh).
exact(Ydzs _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 addmod_site_route)(proj1(proj2 Ydzv))(proj1(proj2 addmod_site_route))eq_refl).
Qed.
Lemma Ydzy k s:(k=n2w 4 \/k=n2w 16) ->reached(bodyof r)start(Ydzf k)s ->YPA s(strlit "m").
Proof.
destruct mulmod_guard_shape as(x&sh&e&t&Sh).
intros[->| ->].
- exact(Ydzs _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 small_site_route)(proj1(proj2(proj2 Ydzv)))(proj2 small_site_route)eq_refl).
- exact(Ydzs _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 full_site_route)(proj2(proj2(proj2 Ydzv)))(proj2 full_site_route)eq_refl).
Qed.
End Sites.
 
Definition Ydzz(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Definition Ye00(f:funname):bool:=bool_decide(f=strlit "digits_divmod").
Definition sb_mark(p:prog 64):bool:=match p with Dec k _(Op asm.Add[Var Global g;panLang.Const c])_=>bool_decide(k=strlit "q") &&bool_decide(g=strlit "u256_ws") &&bool_decide(c=n2w 216)|_=>false end.
Example sb_origin:forallb(YqQ sb_mark Ye00)(functions guestAst)=true/\
forallb(YaG(YhY sb_mark YlH)(fun _=>true))(functions guestAst)=true/\sb_mark QCr.scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_roots:forallb(fun r=>excludes_site(YhY sb_mark YlH)(fun _=>true)(bodyof r) &&negb(sb_mark(bodyof r)) &&match collect_sites Ydzz(bodyof r)with[]=>true|_=>false end)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Example dd_sites_eq:List.flat_map(YbN3 Ydzz)(functions guestAst)=[YctX;Ydzf(n2w 10);Ydzf(n2w 4);Ydzf(n2w 16)].
Proof. vm_compute;reflexivity. Qed.
Example pcs_shape:exists t,YctX=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "digits_divmod")
[Var Local(strlit "u");panLang.Const(n2w 8);Var Local(strlit "b")]t.
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Ye01 {F} r(start en:state 64 F):In r closed2 ->code start=Yh ->reached(bodyof r)start QCr.scan_body en ->exists k,(k=n2w 8 \/k=n2w 10 \/k=n2w 4 \/k=n2w 16) /\Ya en(strlit "m")k/\YPA en(strlit "d").
Proof.
intros Ir C R.
destruct sb_origin as(D&P&Mk).
pose proof sb_roots as A;rewrite forallb_forall in A;pose proof(A r Ir)as B;repeat rewrite andb_true_iff in B;destruct B as((Initial&Off) &Cs);apply negb_true_iff in Off.
destruct(Yf2 sb_mark YlH Ye00 D P(bodyof r)start en _ C Initial Off R Mk)as(p&u&Rp&Edge& [Bad|(f&args&ls&rt&Al&Here&En& ->)]);[discriminate Bad|].
apply bool_decide_spec in Al;subst f.
assert(Sel:Ydzz p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ydzz];apply bool_decide_spec;reflexivity).
pose proof(Yc4 Ydzz _ _ _ _ C Rp Sel)as I.
assert(G:YeY Ydzz(bodyof r)=[YctX;Ydzf(n2w 10);Ydzf(n2w 4);Ydzf(n2w 16)]).
{ unfold YeY;destruct(collect_sites Ydzz(bodyof r));[exact dd_sites_eq|discriminate Cs]. }
pose proof(YP _ _ C _ _ Rp)as Cu.
rewrite G in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(Ydzw r start Ir C u Rp)as Nz.
destruct pcs_shape as(t&Sh);rewrite Sh in Here;destruct Here as(_& <-).
destruct(Ydzj u(strlit "b")(n2w 8)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 8);auto.
- pose proof(Ydzx r start Ir C u Rp)as Nz.
destruct Here as(_& <-);destruct(Ydzj u(strlit "m")(n2w 10)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 10);auto.
- pose proof(Ydzy r start Ir C(n2w 4)u(or_introl eq_refl)Rp)as Nz.
destruct Here as(_& <-);destruct(Ydzj u(strlit "m")(n2w 4)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 4);auto 6.
- pose proof(Ydzy r start Ir C(n2w 16)u(or_intror eq_refl)Rp)as Nz.
destruct Here as(_& <-);destruct(Ydzj u(strlit "m")(n2w 16)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 16);auto 6.
Qed.
 
Definition Ye02:=[declaration_tail;declaration_tail;declaration_tail;seq_second;binding_tail;binding_tail;declaration_tail;seq_second;seq_second;seq_second;seq_second;seq_first].
Definition Ye03(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "divmnu")|_=>false end.
Example div_route_ok:unique_route Ye02 Ye03 QCr.scan_body YXJ/\
forallb(fun r=>route_root_ok(bodyof r)Ye02 Ye03 QCr.scan_body)closed2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_shape:QCr.scan_body=Dec(strlit "q")One(YctD 216)(Dec(strlit "r")One(YctD 352)
(Dec(strlit "v")One(YctD 560)(Seq YbTk Yazb))).
Proof. vm_compute;reflexivity. Qed.
Definition ptag(p:prog 64):nat:=match p with Seq _ _=>1|If _ _ _=>2|While _ _=>3|Call _ _ _=>4|DecCall _ _ _ _ _=>5|Dec _ _ _ _=>6|_=>0 end.
Lemma Ye04 {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->ptag a<>ptag b ->evaluate(a,s)=(None,u).
Proof. intros E N;inversion E;subst;[exfalso;apply N;reflexivity|assumption]. Qed.
Definition pargs(p:prog 64):nat:=match p with Call _ _ a=>length a|_=>0 end.
Lemma Ye05 {F} a b(s u:state 64 F):child_run(Seq a b)s a u ->pargs a<>pargs b ->u=s.
Proof. intros E N;inversion E;subst;[reflexivity|exfalso;apply N;reflexivity]. Qed.
Lemma dec_child {F} x sh e p(s u:state 64 F):child_run(Dec x sh e p)s p u ->exists v,eval s e=Some v/\u=set_var x v s.
Proof. intro E;inversion E;subst;eauto. Qed.
Lemma hw_other {F}(s:state 64 F)k x v w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;intros H N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[E|_];[contradiction|exact H]. Qed.
Lemma hw_same {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|E];[reflexivity|contradiction E;reflexivity]. Qed.
Lemma Ye06 {F}(s:state 64 F)x v:mapped s ->mapped(set_var x v s).
Proof. intros(Cm&Dm);split;[exact Cm|exact Dm]. Qed.
Lemma Ye07 {F}(s:state 64 F)off v:eval s(YctD off)=Some v ->exists ws,FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) /\v=ValWord(ws+n2w off)%w.
Proof.
intro E;destruct(FLOOKUP(globals s)(strlit "u256_ws"))as[g|]eqn:G.
- destruct g as[[w]|vs|nm fs].
+exists w;split;[reflexivity|];rewrite(YctE s w off G)in E;injection E as<-;reflexivity.
+cbn[YctD eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
+cbn[YctD eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
- cbn[YctD eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
Qed.
Theorem Ye08 {F} root(start en s:state 64 F)k:code start=Yh ->mapped en ->reached root start QCr.scan_body en ->(forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64) ->Ya en(strlit "m")k ->w2n k<=16 ->YPA en(strlit "d") ->follows_route Ye02 QCr.scan_body en YXJ s ->exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros C M R Room Hm K16 Nz Fol.
pose proof(proj1 div_route_ok)as U.
rewrite sb_shape in Fol,U.
unfold Yazb,Yaza in Fol,U.
rewrite QGL.YaO0 in Fol.
rewrite QGL.YaO0 in U.
cbn[follows_route descend Ye02]in Fol.
destruct Fol as(b1&u1&D1&E1&b2&u2&D2&E2&b3&u3&D3&E3&b4&u4&D4&E4&b5&u5&D5&E5&b6&u6&D6&E6&b7&u7&D7&E7&b8&u8&D8&E8&b9&u9&D9&E9&b10&u10&D10&E10&b11&u11&D11&E11&b12&u12&D12&E12& -> & ->).
injection D1 as<-;injection D2 as<-;injection D3 as<-;injection D4 as<-;injection D5 as<-;injection D6 as<-;injection D7 as<-;injection D8 as<-;injection D9 as<-;injection D10 as<-;injection D11 as<-;clear D12.
 
destruct(dec_child _ _ _ _ _ _ E1)as(v1&V1& ->);destruct(Ye07 _ _ _ V1)as(ws&Ws& ->).
destruct(dec_child _ _ _ _ _ _ E2)as(v2&V2& ->).
destruct(dec_child _ _ _ _ _ _ E3)as(v3&V3& ->).
pose proof(Room ws Ws)as Rws.
lazymatch type of V3 with eval ?st _=_=>rewrite(YctE st ws 560 Ws)in V3 end;injection V3 as<-.
lazymatch type of E4 with child_run _ ?st _ _=>set(h:=st)in*end.
assert(Mh:mapped h)by(unfold h;repeat apply Ye06;exact M).
assert(Vh:Ya h(strlit "v")(ws+n2w 560)%w)by exact(hw_same _ _ _).
assert(Dh:FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals en)(strlit "d")).
{ unfold h;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _)as[E|_];[discriminate E|]);reflexivity. }
assert(Mmh:Ya h(strlit "m")k)by(unfold h;repeat apply hw_other;first[exact Hm|discriminate]).
assert(Nh:YPA h(strlit "d"))by(destruct Nz as(j&limb&J&Read&Nz);exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite Dh;exact Read|exact Nz]]).
 
pose proof(Ye04 _ _ _ _ E4 ltac:(discriminate))as Pack.
assert(W624:w2n(ws+n2w 624)%w=w2n ws+624)by(apply Yq;lia).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560)by(apply Yq;lia).
destruct(Yctm h u4 _(ws+n2w 624)%w(proj1 Mh)Vh Nh ltac:(rewrite W560,W624;lia)Pack)as(_&i&dg&I&Dom&Cell&Dnz).
pose proof(YhL _ _ _ _ Pack)as L4.
assert(M4:mapped u4)by exact(YQ _ _ _ _ Pack Mh).
 
destruct U as(_&_&_&_&U5).
destruct(Yma _ _ _ _ _ _ _ _ _ _ U5(proj1 M4)E5)as(bd5&ls5&rt5&val5&z5&En5&Run5& ->).
destruct En5 as(vs5&Args5&L5&_).
unfold QCr.local_arg in Args5;cbn[extra.OPT_MMAP eval]in Args5;rewrite L4 in Args5;unfold Ya in Vh;rewrite Vh in Args5;injection Args5 as<-.
assert(Dl:FLOOKUP Yh(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite(proj1 M4)in L5;destruct(Yct3 _ _ _ _ Dl _ _ _ _ L5)as(-> & ->).
lazymatch type of Run5 with evaluate(_,?st)=_=>set(c5:=st)in*end.
assert(P5:Ya c5(strlit "p")(ws+n2w 560)%w/\Ya c5(strlit "n")(n2w 8))by(split;unfold c5,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct P5 as(P5&N5).
destruct(YctK c5 z5 _ i dg val5(proj1 M4)I P5 N5 Dom Cell Dnz Run5)as(n& -> &Npos&N8).
assert(Mz5:mapped z5)by exact(YQ _ _ _ _ Run5(conj(proj1 M4)(proj2 M4))).
 
destruct U5 as(_&U6).
lazymatch type of E6 with child_run _ ?st _ _=>set(h6:=st)in*end.
assert(M6:mapped h6)by(unfold h6;apply Ye06;destruct Mz5 as(Cz&Dz);split;[exact Cz|exact Dz]).
assert(Hm6:Ya h6(strlit "m")k)by(unfold h6;apply hw_other;[unfold Ya;cbn[set_locals locals];rewrite L4;exact Mmh|discriminate]).
assert(Hn6:Ya h6(strlit "n")n)by exact(hw_same _ _ _).
destruct(Yma _ _ _ _ _ _ _ _ _ _ U6(proj1 M6)E6)as(bd6&ls6&rt6&val6&z6&En6&Run6& ->).
destruct En6 as(vs6&Args6&L6&_).
unfold QCr.local_arg in Args6;cbn[extra.OPT_MMAP eval]in Args6;unfold Ya in Hm6;rewrite Hm6 in Args6.
destruct(FLOOKUP(locals h6)(strlit "u"))as[uv|];[injection Args6 as<-|discriminate Args6].
rewrite(proj1 M6)in L6;destruct(Yct3 _ _ _ _ Dl _ _ _ _ L6)as(-> & ->).
lazymatch type of Run6 with evaluate(_,?st)=_=>set(c6:=st)in*end.
assert(N6:Ya c6(strlit "n")k)by(unfold c6,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YazX c6 z6 k val6 N6 Run6)as(mm& -> &Mmk).
assert(Mz6:mapped z6)by exact(YQ _ _ _ _ Run6(conj(proj1 M6)(proj2 M6))).
 
destruct(dec_child _ _ _ _ _ _ E7)as(v7&_& ->).
assert(Fq1:framed(strlit "mm")YbTZ=true)by(vm_compute;reflexivity).
assert(Fq2:framed(strlit "n")YbTZ=true)by(vm_compute;reflexivity).
assert(Fi1:framed(strlit "mm")YbTa=true)by(vm_compute;reflexivity).
assert(Fi2:framed(strlit "n")YbTa=true)by(vm_compute;reflexivity).
assert(Fr1:framed(strlit "mm")YbTb=true)by(vm_compute;reflexivity).
assert(Fr2:framed(strlit "n")YbTb=true)by(vm_compute;reflexivity).
lazymatch type of E8 with child_run _ ?st _ _=>set(h8:=st)in*end.
assert(CL8:YbTX h8 mm n).
{ split;[unfold h8;apply Ye06;apply Ye06;destruct Mz6 as(Cz&Dz);split;[exact Cz|exact Dz]|split].
- unfold h8;apply hw_other;[exact(hw_same _ _ _)|discriminate].
- unfold h8;apply hw_other;[|discriminate];apply hw_other;[|discriminate];unfold Ya;cbn[set_locals locals];exact Hn6. }
pose proof(Ye04 _ _ _ _ E8 ltac:(discriminate))as Q8.
pose proof(YbTc _ _ _ _ _ Fq1 Fq2 CL8 Q8)as CL9.
pose proof(Ye04 _ _ _ _ E9 ltac:(discriminate))as Q9.
destruct(YbTe _ _ _ _ CL9 Q9)as(-> &Le).
pose proof(Ye04 _ _ _ _ E10 ltac:(discriminate))as Q10.
pose proof(YbTc _ _ _ _ _ Fi1 Fi2 CL9 Q10)as CL10.
pose proof(Ye04 _ _ _ _ E11 ltac:(discriminate))as Q11.
pose proof(YbTc _ _ _ _ _ Fr1 Fr2 CL10 Q11)as CL11.
pose proof(Ye05 _ _ _ _ E12 ltac:(vm_compute;discriminate))as ->.
destruct CL11 as(_&Hmm&Hnn).
exists mm,n;repeat split;try assumption;lia.
Qed.
 
Example dv_sites_eq:List.flat_map(YbN3 Ye03)(functions guestAst)=[YXJ] /\
forallb(fun r=>match collect_sites Ye03(bodyof r)with[]=>true|_=>false end)closed2=true.
Proof. vm_compute;split;reflexivity. Qed.
Example divmnu_req:wreq1(strlit "divmnu")division_args=Some[(local_arg "q",128);(local_arg "r",64)].
Proof. vm_compute;reflexivity. Qed.
Section Closed2Divmnu.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
Lemma Ye09 b0 e0 p(s:state 64 F)args:act isW1(bodyof r)start b0 e0 p s ->YN p(strlit "divmnu")args ->p=YXJ/\args=division_args/\exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros A Here.
pose proof(YjX isW1 _ _ _ _ _ _ A)as Rp.
assert(Sel:Ye03 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ye03];apply bool_decide_spec;reflexivity).
pose proof(Yc4 Ye03 _ _ _ _ C Rp Sel)as I.
destruct dv_sites_eq as(Sites&Roots);rewrite forallb_forall in Roots;pose proof(Roots r Ir)as Cs.
assert(G:YeY Ye03(bodyof r)=[YXJ])by(unfold YeY;destruct(collect_sites Ye03(bodyof r));[exact Sites|discriminate Cs]).
rewrite G in I;destruct I as[<-|[]].
split;[reflexivity|split;[destruct Here as(_& <-);reflexivity|]].
destruct div_route_ok as(U&RO);rewrite forallb_forall in RO.
destruct(recover_route_at _ _ _ _ _ _ _ U(RO r Ir)C Rp)as(en&Ren&Fol).
destruct(Ye01 r start en Ir C Ren)as(k&Ks&Hm&Nz).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Mst Ren).
assert(Room:forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64).
{ intros ws W;pose proof(okG_reached H(bodyof r)start C(Ydzo r Ir)Start _ _ Ren(strlit "u256_ws")640 ws(or_introl eq_refl)W);lia. }
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
exact(Ye08 _ start en s k C Men Ren Room Hm K16 Nz Fol).
Qed.
Theorem Ye0A b0 e0 p(s:state 64 F)args bd ls rt de dv(u:state 64 F)dst v:act isW1(bodyof r)start b0 e0 p s ->YN p(strlit "divmnu")args ->QJ.entry_call s(strlit "divmnu")args bd ls rt ->reached bd(set_locals ls(dec_clock s))(panLang.Store de dv)u ->Yju de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A Here En Rs K D V.
destruct(Ye09 _ _ _ _ _ A Here)as(-> & -> &mm&n&Hmm&Hn&N18&Nm&M16).
pose proof(YjX isW1 _ _ _ _ _ _ A)as Rp.
pose proof(YP _ _ C _ _ Rp)as Cs.
destruct(Ydzq r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs&Req&Rooms).
rewrite divmnu_req in Req;injection Req as<-.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs&Args&L&Cl).
unfold division_args in Args;cbn[List.map QCr.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as<-.
assert(Dd:FLOOKUP Yh(strlit "divmnu")=Some(Yazh,(Yi guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(Yct3 _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in*end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY|++ZIP(MAP fst Yazh,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH H dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as<- <-;rewrite Le in Lx;cbn[Yazh List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yazh List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yazh List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as<-;injection Lb as<-;exact Nm. }
assert(G:okG H statT e)by exact(okG_reached H(bodyof r)start C(Ydzo r Ir)Start _ _ Rp).
exact(Ydjy e u H de dv dst v Cs Hd O Oi Rl So G Rs K D V).
Qed.
 
End Closed2Divmnu.
End QvT.
Module QDn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qcc Qbu QdN QagN Qax QaU Qbn Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QcR Qam Qbk QU Qab QaJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaqQ Qut Qcv Qhr FrameIterationWork.
Import QaqS QadR QadQ Qjr QaX QvT Qpz QbE QY QaC Qbf Qpj QaJ QbZ Qak.
Import QdY QL2 Qa9P Qbj Qde Qeh Qba QaF.
Lemma Ye0B {F}(s fin:state 64 F)key:
(key=strlit "ev" \/key=strlit "cur_cont") ->code s=Yh ->reached YU s Qcv.finish_body fin ->FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu))s Qcv.finish_body fin)in Inside.
destruct(Ya2 _ _ _ _ Inside)as[(Bad&_)|(q&en&Edge&More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s(panLang.Const _) =Some _|- _=>injection R as<- end.
change(reached(Seq YfX Ybu)(Ya0 s)Qcv.finish_body fin)in More.
destruct(Ya2 _ _ _ _ More)as[(Bad&_)|(q&v&Next&Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _(YbME(Ya0 s)fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(YbMG _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected)C).
destruct(YbMM mid fin Cm Tail)as(ep&Run&Child).
pose proof(f_equal snd(YbML ep fin(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cm)Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ destruct Key as[->| ->];[exact(Yar _ _(proj1 active_writer_table)(epilogue_call,mid)Cm eq_refl _ _ Run)|exact(Yar _ _(proj2 active_writer_table)(epilogue_call,mid)Cm eq_refl _ _ Run)]. }
rewrite Same.
change(FLOOKUP(globals(Yl mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
Lemma Ye0C {F}(s fin:state 64 F):code s=Yh ->reached YU s Qcv.finish_body fin ->FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof. apply Ye0B;auto. Qed.
Import QkA Qbt QbX.
End QDn.
Module QjA.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QsU QT5 QJ Qap Qd5 Qaw QN QT QY QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YgX {F}(s:state 64 F)ev(a:word 64):Prop:=exists l data,w2n a<w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev/\
Yj s ev 88=panSem.Word l/\Yj s l 0=panSem.Word data/\
Yj s l 8=panSem.Word(n2w 0) /\Yj s l 16=panSem.Word(n2w 4).
Lemma Ye0D {F}(s:state 64 F)ev a:YcNC s ev ->
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n a<w2n data) ->YgX s ev a.
Proof.
intros(l&data&_&Buf&Header&List&Data&Count&Capacity)Earlier.
exists l,data;exact(conj(Earlier l data List Data)(conj Buf(conj Header(conj List(conj Data(conj Count Capacity)))))).
Qed.
Local Example append_decl:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Theorem Ye0E {F}(s t:state 64 F)args body ls rt ev a ret:code s=Yh ->QJ.entry_call s(strlit "log_append")args body ls rt ->
(exists owner value,args=[owner;value] /\eval s owner=Some(ValWord ev)) ->YH ev ->YgX s ev a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code Entry(owner&value& -> &Owner)Record(l&data&Below&Buffer&Header&List&Data&Count&Capacity)Run.
destruct Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite Owner in Args.
destruct(eval s value)as[val|]eqn:Read;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,append_decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shapes);apply bool_decide_spec in Shapes.
assert(Scalar:One=shape_of val).
{ inversion Shapes as[|? ? ? ? ? Tail];subst.
inversion Tail;subst;assumption. }
destruct val as[[log]|fields|name fields];cbn[shape_of]in Scalar;try discriminate Scalar.
lazymatch type of Run with evaluate(_,?en)=_=>set(callee:=en)in Run end.
assert(E:Ya callee(strlit "e")ev).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Log:Ya callee(strlit "log")log).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Spare:w2n(n2w 0:word 64)<w2n(n2w 4:word 64))by(change(0<4);lia).
refine(YcMp callee t ev log l data(n2w 0)(n2w 4)ret
Code E Log List Data Count Capacity Spare Run a _ _).
- intro Eq;apply(f_equal w2n)in Eq.
rewrite YvZ in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia.
Qed.
End QjA.
Module QjW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QjA QT5 QgE Qb4 Qap Qd5 QY Qaw QN QT.
Open Scope N_scope.
Lemma YtJ {F}(s t:state 64 F)ev a:YH ev ->YgX s ev a ->
(forall cell,w2n a<w2n cell ->memory t cell=memory s cell) ->YgX t ev a.
Proof.
intros Record(l&data&Below&Buffer&Header&List&Data&Count&Capacity)Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold Yj in*;repeat rewrite Keep by(rewrite YvZ by lia;lia);auto.
Qed.
Definition Ye0F(ev cell:word 64):Prop:=w2n cell<w2n ev \/cell=(ev+n2w 88)%w.
Lemma Ye0G {F}(s t:state 64 F)ev a:YH ev ->YgX s ev a ->
(forall cell,w2n a<w2n cell ->Ye0F ev cell ->memory t cell=memory s cell) ->YgX t ev a.
Proof.
intros Record(l&data&Below&Buffer&Header&List&Data&Count&Capacity)Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold Yj in*;repeat rewrite Keep by
first[rewrite YvZ by lia;lia|right;reflexivity|left;rewrite YvZ by lia;lia];auto.
Qed.
End QjW.
Module QaqU.
Import Base.
Import words.
Import panSem.
Import Qdj QaEy QjA QjW Qap QJ QQ Qah Qat QaE QaK QN QT.
Open Scope N_scope.
Theorem Ye0H {F}(u s:state 64 F)ev a:code u=Yh ->YH ev ->YgX u ev a ->
(forall en z value,reached preparation u YaY en ->Yy en=Yy u ->evaluate(YaY,en)=(Some(panSem.Return value),z) ->forall cell,w2n a<w2n cell ->Ye0F ev cell ->memory z cell=memory en cell) ->evaluate(preparation,u)=(None,s) ->YgX s ev a.
Proof.
intros Code Record Logs Depth Run.
destruct(QaE.YaL YI preparation u)as(cost&Work).
destruct(YBp u s cost Code Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&_&Visit)].
- exact(YtJ u s ev a Record Logs(fun cell _=>f_equal(fun m=>m cell)(f_equal fst Same))).
- apply(Ye0G u s ev a Record Logs).
intros cell Later Region.
rewrite(f_equal fst Out:memory s=memory z),<-(f_equal fst In:memory en=memory u).
exact(Depth en z value Visit In Call cell Later Region).
Qed.
End QaqU.
Module QaqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Definition Ye0I {F}(en:state 64 F)a:Prop:=forall site f args s body ls rt result z,YDt f=true ->YN site f args ->reached YaY en site s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(result,z) ->Yaf result ->memory z a=memory s a.
Local Lemma Ye0J {F}(s t:state 64 F)ev a off value:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdT ev ->off<=216 ->w2n a<w2n ev+off ->evaluate(Store(Yfs(strlit "ev")off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Current(Room&Cells)Off Below Run.
assert(Later:w2n ev+off<=w2n(ev+n2w off)%w)by(rewrite YvZ by lia;lia).
exact(Yr6 s t _ _ _(w2n ev+off)Map(YdC s _ ev off Current)Later Run a Below).
Qed.
Theorem Ye0K {F}(en t:state 64 F)ev msg ret a:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->YdT ev ->w2n msg+176<=scratchStart ->scratchStart<=w2n a ->w2n a<w2n ev+192 ->Ye0I en a ->evaluate(YaY,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells MsgFit Above Below Calls Run.
set(P:=@YmB F a(memory en a)).
assert(Plan:Yd0 YaY en P YaY).
{ refine(Yyp YaY en P(Yw5 a(memory en a))YZh YbQc _ _ YaY direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold YZh in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(Yw5 _ _ s z);[|exact Prior].
exact(Ydq no_reads Yhb p Pure s z outcome(proj1 Ms)Eval).
+apply YbQb in Stores;unfold P,YmB in*.
pose proof(proj2(Yal _ _(proj1 active_writer_table)YaY en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YKn _ _ _ _ _ Eval Flow)as ->.
*rewrite(Ye0J s z ev a 200 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
*rewrite(Ye0J s z ev a 192 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YboX en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YeI s ev 72 w Current Slot Read)as Value.
destruct(YbK s z _ _ _ _(Ybe s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YvZ in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,YmB in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yw5 _ _ s z);[|exact Prior].
exact(Ydq _ Yhb(Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
Import QjW QjA.
End QaqV.
Module QjG.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab Qmy QbY QNd QQB Qdj QaL QaG QaE.
Import Parameters.
Import Qaa Q2q QvS QacL QaZZ Q9h Qw3 Qc8 Qai Qcw Qav Qau Qch QaEy Qkl Qe9 Qno Qc7 Qik QLN QT5 QjA QjW QaqU QaqV QY Qap Qd5.
Local Example depth_prepare_keeps_active_pair:keeps_key(strlit "ev")Ymw YaY=true/\
keeps_key(strlit "cur_cont")Ymw YaY=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Ye0L {F}(u s:state 64 F)key:code u=Yh ->forallb(Qag.entry_ok key Ymw)(functions guestAst)=true ->keeps_key key Ymw YaY=true ->evaluate(preparation,u)=(None,s) ->FLOOKUP(globals s)key=FLOOKUP(globals u)key.
Proof.
intros Code Closed Keep Run.
destruct(QaE.YaL YI preparation u)as(cost&Work).
destruct(YBp u s cost Code Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&_&Visit)].
- rewrite(f_equal snd Same:globals s=globals u);reflexivity.
- rewrite(f_equal snd Out:globals s=globals z).
rewrite(Yar key Ymw Closed(YaY,en)Ce Keep _ _ Call).
change(FLOOKUP(globals en)key=FLOOKUP(globals u)key).
rewrite(f_equal snd In:globals en=globals u);reflexivity.
Qed.
Import QVN QV2 QkV.
Local Lemma Ye0M {F}(en z:state 64 F)value cap:code en=Yh ->Yd8 cap(globals en) ->evaluate(YaY,en)=(Some(panSem.Return value),z) ->Yd8 cap(globals z).
Proof.
intros Code Order Run.
assert(Marks:Ybq9 en cap 0).
{ intros s sh tail Path _;exact(YbqG en s cap _ Code Order Path eq_refl). }
exact(YbqC en cap 0 Code Marks(YaY,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Local Lemma Ye0N {F}(s t:state 64 F)cap:code s=Yh ->Yd8 cap(globals s) ->evaluate(preparation,s)=(None,t) ->Yd8 cap(globals t).
Proof.
intros Code Order Run.
destruct(QaE.YaL YI preparation s)as(cost&Work).
destruct(YBp s t cost Code Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&_&Visit)].
- rewrite(f_equal snd Same:globals t=globals s);exact Order.
- rewrite(f_equal snd Out:globals t=globals z).
apply(Ye0M en z value cap Ce);[rewrite(f_equal snd In:globals en=globals s);exact Order|exact Call].
Qed.
Theorem Ye0O {F}(start x:state 64 F):code start=Yh ->reached QG.entry_call start Yce x ->exists rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
Yd8(w2n rec)(globals x).
Proof.
intros Code At.
destruct(YbdZ start x Code At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(Ybda start s Code Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind&Msg&InData&OutData&Path&Prep).
pose proof(YP _ _ Code _ _ Enter)as Cf.
destruct(Ybpf frame done_ ret Cf Run)as(_&rec&Cur&Cap).
pose proof(YP _ _ Code _ _ Path)as Cu.
assert(U:globals u=globals done_)by exact(f_equal snd OutData).
assert(P:Yd8(w2n rec)(globals s)).
{ exact(Ye0N u s _ Cu ltac:(rewrite U;exact Cap)Prep). }
pose proof(Ye0L u s(strlit "cur_cont")Cu(proj2 active_writer_table)(proj2 depth_prepare_keeps_active_pair)Prep)as Current.
assert(G:globals x=globals s).
{ destruct(Ybl _ _ _ _ Store)as(_&SameStore).
exact(eq_trans SameStore(f_equal snd Same)). }
exists rec;rewrite G;split;[rewrite Current,U;exact Cur|exact P].
Qed.
End QjG.
Module QtU.
Import QaV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qu1 Qns Qiq Qcv QdY QlL QG QaX QJ Qaf Qab QQ QN QT FrameIterationWork QbZ QU QY Qad Qac Qde QaJ QZ Qdm Qbz Qbx Qcg Qa1 Qba QaF QbG Qaj QbD QpK Qqa Qag Qcc QkA Qaa QaK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbO QbV QP1 Qyu Qa8 QaJu Qjo QaF Qbl QDn Qja QaM Qai QAP Qkr QcZ Qh4 QfZ QbX Qjr.
Import Qa9P QL2 Qbj Qao Qhr QaqQ Qpz QaqS QdY Qkp Qax QkV QNw Qno Qc7 Qmz Qdu QbZ Qak Qan Qcg QJ QKF QjG Qmh Qb4 Qap QaY Qa2.
Local Example root_start_cap:excludes_site YDc neutral Qb4.start_call=true/\check_live false Qb4.start_call=true/\Yqq Qb4.start_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example epilogue_cursor_keys:forallb(fun k=>call_global_check k(preserves_key k 18)QdY.epilogue_call)
[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye0P {F}(start head:state 64 F):code start=Yh ->reached QG.entry_call start driver head ->Ybpe(globals head).
Proof.
intros C At;destruct(YcME _ _ C At)as(x&y&_&_&Xt&Run&End).
destruct(Ye0O start x C Xt)as(rec&Cur&Order).
pose proof(YP _ _ C _ _ Xt)as Cx;destruct root_start_cap as(Ex&Live&Safe).
rewrite(f_equal snd End:globals head=globals y);exists rec;split.
- rewrite(Yar _ _(proj2 active_writer_table)(Qb4.start_call,x)Cx eq_refl _ _ Run);exact Cur.
- exact(YY7 Qb4.start_call x y(w2n rec)None Cx Ex Live Safe Order Run I).
Qed.
Lemma Ye0Q {F}(s fin:state 64 F)key:List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"] ->code s=Yh ->reached YU s Qcv.finish_body fin ->FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu))s Qcv.finish_body fin)in Inside.
destruct(Ya2 _ _ _ _ Inside)as[(Bad&_)|(q&en&Edge&More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s(panLang.Const _) =Some _|- _=>injection R as<- end.
change(reached(Seq YfX Ybu)(Ya0 s)Qcv.finish_body fin)in More.
destruct(Ya2 _ _ _ _ More)as[(Bad&_)|(q&v&Next&Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _(YbME(Ya0 s)fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(YbMG _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected)C).
destruct(YbMM mid fin Cm Tail)as(ep&Run&Child).
pose proof(f_equal snd(YbML ep fin(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cm)Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ pose proof epilogue_cursor_keys as All;rewrite forallb_forall in All.
exact(YbI key _(Ybx key 18)QdY.epilogue_call(All key Key)mid ep None Cm Run). }
rewrite Same.
change(FLOOKUP(globals(Yl mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
End QtU.
Module QaqW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa9Q Qa9R Qag Qcc QaJ Qeh Qa62 QcW QbZ FrameIterationWork QN QT QJ Qaf Qac Qbk Qat QaE QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc7 Qno Qss Qkp Qmz Qdu Qco Qsc QkV Qax Qbk Qpw QbL QaqR.
Definition Ye0R n:=match YfU(n2w(N.of_nat n))dispatcher with|Some(_,Some p)=>excludes_site YDc neutral p&&check_live false p&&forallb(fun key=>keeps_key key(fun _=>true)p)YIz|_=>false end.
Example classified_cursor_routes:forallb(fun n=>YbMW(N.of_nat n)||Ye0R n)YzK=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye0S {F}(s t:state 64 F)(b:word 8)r:code s=Yh ->Ya s(strlit "op")(w2w b:word 64) ->YbMW(w2n b)=false ->Ybpe(globals s) ->evaluate(dispatcher,s)=(r,t) ->Y7z r ->Ybpe(globals t).
Proof.
intros C Op Ordinary(rec&Cur&Order)Run Res.
assert(Lim:w2n b<256)by exact(w2n_lt b).
assert(Ok:Ye0R(N.to_nat(w2n b))=true).
{ assert(In:List.In(N.to_nat(w2n b))YzK)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))classified_cursor_routes _ In)as Q;change(YbMW(N.of_nat(N.to_nat(w2n b)))||Ye0R(N.to_nat(w2n b))=true)in Q;now rewrite N2Nat.id,Ordinary in Q. }
unfold Ye0R in Ok;rewrite N2Nat.id in Ok.
destruct(YbMZ s(w2n b)Lim Op)as(n&body&Path&Same&_);rewrite Path in Ok.
apply andb_true_iff in Ok as[Both Keys];apply andb_true_iff in Both as[Ex Live].
exists rec;split;[rewrite(YdzF s t b r C Op Ordinary Run);exact Cur|].
rewrite Same in Run;exact(YY7 body s t(w2n rec)r C Ex Live((proj1(forallb_forall _ _))Keys)Order Run Res).
Qed.
Import Qa1 Qba Qao Qaa QtU Qbx Qcg QKF QaK.
End QaqW.
Module QaqX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qcc Qbu QdN QagN Qax QaU Qbn Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QcR Qam Qbk QU Qab QaJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaqQ Qno Qc7 Qsc Qkp Qss Qdu Qmz QkV Qco Qa2.
Definition cursor_leaf p:=YdzD p&&excludes_site YDc neutral p&&check_live false p&&forallb(fun key=>keeps_key key(fun _=>true)p)YIz.
Fixpoint cursor_callee fuel f:bool:=if bool_decide(f=strlit "frame_open" \/f=strlit "alloc")then true else
match FLOOKUP Yh f with Some(_,(p,_))=>match fuel with O=>cursor_leaf p|S d=>YeN cursor_leaf(cursor_callee d)p end|None=>false end.
Section Activation.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yh.
Let P(s:state 64 F):=Ybpe(globals s).
End Activation.
Import FrameIterationWork Qeh QaqW QtU QcW Qa62 QaJ QbZ Qat QaE Qba Qa1 Qcg QKF Qao Qbx QaK.
End QaqX.
Module QaqY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqX Qcc Qaf QoR QtU Qno QaV Qhr QiD Qa1 Qba Qcg FrameIterationWork Qac QN QJ Qao Qbx QKF QaK QG Qcv Qss Qkp Qmz Qag Qdu Qax QkV QU Qsc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QT QA5 Qut Qbu Qbn QaU Qxw Qmn Qag QaV QEW QcA Qfb Qno Qc7 Qco Qa2 QaC Qak Qaw Qah QaY QZ.
Import lemmas.
Local Definition frame_call:=Y2f(strlit "frame_mem_release")(Yb5P continuation_pair).
Section Writes.
Context {F:Type}(en:state 64 F).
Let P(s:state 64 F):=Ybpe(globals s).
Let keeps:=Yd0 finish_body en P.
Hypothesis C:code en=Yh.
Definition Ye0T:=forall s old v,reached finish_body en YWx s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord old) ->eval s(panLang.Load One(increment(strlit "rec")(n2w 8)))=Some v ->exists prev,v=ValWord prev/\w2n old<=w2n prev.
Local Lemma ordered_pop:Ye0T ->keeps YWx.
Proof.
intros Pop s r t At(old&Cur&fp&sp&Fp&Sp&Range)Run Flow.
rewrite evaluate_eqn in Run;cbn[YWx evaluate_body]in Run.
destruct(eval s _)as[v|]eqn:V in Run;[|injection Run as<- <-;contradiction].
destruct(Pop s old v At Cur V)as(prev& -> &Bound).
destruct(is_valid_value _ _ _ _)in Run;[|injection Run as<- <-;contradiction];injection Run as<- <-;exists prev;split.
- cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists fp,sp;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Writes.
Import Qai QjL QKF QfZ Qbx Qcg Qaa QaK.
End QaqY.
Module Qw7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Open Scope N_scope.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q9I Qjv QrW Qet Qb2.
Local Opaque Yc9j baselineSubmission YV2.
Import QaqX QaqY QXI Qct.
Definition Ye0U {F}(start:state 64 F)credit:=forall lower,YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall h,lower<=clock h+1 ->reached QG.entry_call start driver h ->exists n,Yzn 1 h=Some n/\n<=credit.
Lemma Ye0V {F}(start:state 64 F):YcMG start ->Ye0U start YUF.
Proof.
intros Roots lower U P h Time Head;pose proof(Roots lower U P h Time Head)as Root.
destruct(YbMi h Root)as(n&Pot&Max);exists n;split;[|exact Max].
destruct Root as(ev&rec&E&R&K).
assert(Chain:spill_chain h ev rec[(ev,rec)])by(now constructor).
assert(Eq:Ygt h[(ev,rec)]=n).
{ apply(YG9 h);[exists ev,rec,[(ev,rec)];auto 8|exact Pot]. }
unfold Yzn,YcBX;rewrite E,R;cbn[ValWord].
rewrite(YcBZ _ _ _ _ Chain 1 ltac:(reflexivity));cbn[option_map];now rewrite YcBd,Eq.
Qed.
End Qw7.
Module QaqZ.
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
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qj5 QcE Qan Qcy.
Local Definition Ye0W(p:prog 64):bool:=match p with|DecCall k _ f _(panLang.Return(Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k)
|_=>false end.
Definition Ye0X:=outside_names(map strlit["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:forallb(cut_entry Yd4 Ye0W Ye0X)(functions guestAst)=true/\
Yfc Yd4 Ye0W Ye0X QG.entry_call=true/\
Yfc Yd4 Ye0W Ye0X after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ye0Y input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read sys ->reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaH=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycx2 input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
destruct(YcTH input ctxt s0 k st D Visit)as(hp&H&Hi&owner&tab&B' &Slot&Floor&_);rewrite B in B';injection B' as<-.
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End QaqZ.
Module Qaqa.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEv Qc6 Qgg QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo Qcz Qgn Qgc Qcy QaEu QaP QbE QfY QaN Qya QaYV Qax.
Section BeforeTarget.
Variable key:mlstring.
Variables(allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qag.entry_ok key allow)(functions guestAst)=true.
Fixpoint Yz9(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>Yz9 q|Seq a q=>keeps_key key allow a&&Yz9 q|DecCall _ _ f _ q=>allow f&&Yz9 q|_=>false end.
Lemma Ye0Z {F} goal(u:state 64 F)p s:caller_path mark goal u p s ->code s=Yh ->Yz9 p=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[Yz9]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[Yz9]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(Yar key allow Closed(a,s)C A _ _ H0).
- cbn[Yz9]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(Yar key allow Closed(pc,set_locals ls(dec_clock s))C(YAn key allow Closed _ _ _ _ _ _ C H0 A)_ _ H1).
Qed.
End BeforeTarget.
Definition Ye0a:=Eval vm_compute in grow_preparation 14[strlit "ws_account_leaf";strlit "alloc"].
Definition Ye0b f:=existsb(fun g=>bool_decide(f=g))Ye0a.
Definition Ye0c:=Yi guestFn_ws_get_account_optional.
Example predecode_key_checks:forallb(Qag.entry_ok(strlit "scratch_ptr")Ye0b)(functions guestAst)=true/\
Yz9(strlit "scratch_ptr")Ye0b YcNm Ye0c=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ye0d f:=YqG f&&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:forallb(YaG YcNm Ye0d)(functions guestAst)=true/\
checked_spine YcNm Ye0d Ye0c=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ye0e {F}(s u:state 64 F):code s=Yh ->reached after_block_read s YvV u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(Ycwu YHt YcNk s u YvV(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya2 _ _ _ _ Visit)as[(Bad&_)|(q&v&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Ye0c,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(Ye0Z _ _ _(proj1 predecode_key_checks)_ _ _ _(YUs _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YcNk C Tail eq_refl)C(proj2 predecode_key_checks)).
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&z&Bad&_)];[discriminate Bad|inversion Bad].
Qed.
End Qaqa.
Module Qaqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QzG Qcy Qvr Qax QaP QaU QaZ QeA QfH QQ Qaw Qga Qaf Qao QJ Qkx QN QG Qzk Qan Qaa.
Open Scope N_scope.
Example only_witness_hash:excludes_site YbpJ Yob after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yh ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_dispatch_hash)_ _ _ _ C only_witness_hash At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpJ ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye0f {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ynd 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YbpL start s M Base All)as(out&Out&Fit).
destruct(YbpN start s YJ5 M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpF=Some vs)in A;cbn[YbpF extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmn entry t Yc9 Yc8 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yx3,Yin,YnF;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qaqb.
Module QZ9.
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
Import Qya Qcy Qag QaMn Qvr Qav Qaj QaP QaMu Qvu QQ QQ7 Qcz Qai Qaqa Qaf QfZ Qao QJ Qaa QN Qae QaU QaMo QG Qam Qgc QaYX Qaqb Qad Qgn.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Theorem Ye0g input ctxt s0 k st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read st ->scratchStart<=w2n addr ->Yo st base ->w2n base<=w2n Yz ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
apply(YjW st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcwZ in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+refine(Ye0f start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(YiE addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcP1 start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YHt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Ywm _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycx0 start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcOO(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(Ye0e st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcON(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yh)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOY start u field_state YvV xs _ ls rt i e val(proj1 M)
(YZG input ctxt s0 k D)All Here Enter Seen Read). }
unfold YmB in*;rewrite(YcOQ start u t YvV xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yal YaH YqG(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycx5 st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End QZ9.
Module Qaqc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
|_=>false end.
Local Example witness_observer_checked:forallb(YaG observe_account_witness Yl4)(functions guestAst)=true/\
forallb(YaG observe_account_witness Qi3.writer_family)(functions guestAst)=true/\
forallb(YaG observe_account_witness Yjn)(functions guestAst)=true/\
excludes_site observe_account_witness Yjn Yf3=true/\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example prologue_scratch_checker:excludes_site YDc neutral prologue=true/\
check_live false prologue=true/\Yqq prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh.
Theorem Ye0h {F}(en st:state 64 F)cap:code en=Yh ->Yd8 cap(globals en) ->reached prologue en after_block_read st ->Yd8 cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed&_&_&_&Mark).
destruct prologue_scratch_checker as(Stable&Live&Safe).
exact(YdBS prologue en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.
Theorem Ye0i {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read st ->Ygg st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_&Writers&Init&First&Mark).
exact(Ydct start st observe_account_witness after_block_read Map Base Writers Init
eq_refl eq_refl First Mark Visit).
Qed.
End Qaqc.
Module QX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
|_=>false end.
Local Example witness_observer_checked:forallb(YaG observe_account_witness Yl4)(functions guestAst)=true/\
forallb(YaG observe_account_witness Qi3.writer_family)(functions guestAst)=true/\
forallb(YaG observe_account_witness Yjn)(functions guestAst)=true/\
excludes_site observe_account_witness Yjn Yf3=true/\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qc9 Qag QaqZ QZ9 Qaqc Qai QbE QaI Qaj Qav QfX QG QbL Qan QN Qaa.
Local Definition deposit:=Yi guestFn_create_finish.
End QX0.
Module Qrk.
Import Qch.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QAP Qyu Qh4 QL5 Qc8 QJ Qaf Qaa Qau Qaj Qav Qba FrameIterationWork Qcg Qbx QiD Qiq Qcv Qns Qja QdY QlL Qwj QoR Qdm Qbz QbE Qmn Qkf QnJ Qac QQ Qab QN QT QaX Qcc Qkr QaK QaM QDm QY QU Qak QaF Qa1 Qah Qag QET.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import QaKA QjL Qap Qby QZ QbD Qad QDn QX0 QfZ QbG QtU Qiz Qmh Qb4 Qkr QL5 QjG QnZ.
 
Definition YYL(sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&YcCk sp fp.
Definition Y1n {F}(s:state 64 F):=exists ev rec,YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\
(Yj s rec 16=Word(n2w 0) \/YYL(Yaa(memory s)rec 48)(Yaa(memory s)rec 56)=true).
Definition Ye0j {F}(start:state 64 F):=forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->forall head pre,reached QG.entry_call start driver head ->Qbx.driver_prefix head pre ->Yam Yap pre=true ->lower+1<=clock pre ->Y1n pre.
Lemma Ye0k sp fp:YYL sp fp=true ->w2n sp<=scratchEnd/\aligned 3 sp/\YW8 sp fp.
Proof. unfold YYL;rewrite !andb_true_iff,N.leb_le,YcCl;tauto. Qed.
End Qrk.
