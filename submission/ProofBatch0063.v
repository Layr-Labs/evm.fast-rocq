From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0041 ProofBatch0057 ProofBatch0062 ProofBatch0004 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0005 ProofBatch0009 ProofBatch0026 ProofBatch0060 ProofBatch0008 ProofBatch0019 ProofBatch0061 ProofBatch0059.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From InitE.Baseline Require Submission.
Module Q8w.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3 QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr.
Import QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax Qa7 Qbi Qf3.
Import QG QbC QbE QfC Qay QQ Qam QaZ Qah Qak Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qco Qcs QdA Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qbm Qc0 QTi Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Q1J QXZ QwN Qr1 Qgl QNG QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H Qat QaE QpL Qgk QhO QcY Qbl Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL QbY Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy QBP QkI QHd QjI Qf1 Qpa Qk7 QbU Qpg QEk Qbu QbX QadZ QaMj QadY Qbt QE0 Qada Qbe Qadn Qado QcQ QAs QXY QEB QE1 Qhy Q2z Qadl Qbc Q5g Qads QYF Qadt QCe QajN QajS QVu QbK Qd3 QajW QgB QG6 Q8L Qaja.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QHu.
Definition Ydet(rest:prog 64):=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "code_address")]rest.
Definition Ydeu op:=match YdGu op with DecCall _ _ _ _ rest=>rest|_=>panLang.Skip end.
Lemma Ydev op:op=244 \/op=250 ->YdGu op=Ydet(Ydeu op).
Proof. intros[->| ->];reflexivity. Qed.
End Q8w.
Module Qajb.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN Qbp QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt Qak QE0 Qada Qbe Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Q5g Qads QAs QXY QK6 Q8g QHu QaL QaG QbU Qa5 QaF Qd3 QbK QajM.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>Yvv[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdGs(YgV op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(YgV op)(YdGu op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YdGs(YgV op) \/p=price_and_warm(YgV op)(YdGu op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)YdGV(Yog op)=true/\
keeps_operand_on_descent(YgV op)(buffer_warm_leaf op)(Yog op)=true/\
fallthrough_check buffer_setup_leaf YdGV(YdGu op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Lemma Ydew {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->YdFa(Yog op)s(fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad u ev)q.
Proof.
intros M Fr Root Order Q x y R(Px&B)Run.
assert(Ex:YF x ev)by exact(proj1(proj1(proj2(proj2 Px)))).
split.
{ refine(YdGW op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order _ x y R Px Run).
unfold YdFe;apply orb_true_iff in Q as[Store|Read];apply orb_true_iff;[left|now right].
destruct q;try discriminate Store;unfold Yvv in*;destruct(frame_offset _)as[w|];try discriminate Store.
apply andb_true_iff in Store as[I S];apply andb_true_iff;split;[|exact S];cbn[existsb]in I|- *;repeat rewrite orb_true_iff in*;tauto. }
apply orb_true_iff in Q as[Store|Read].
+destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) =_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAq _ _ _ x ev dst v Store Ex A V)as(i&scalar&J& -> & ->);apply(YiV x y ev);[rewrite(proj2(Ybl _ _ _ _ Run));reflexivity|intros j I;unfold Yj;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro Bad;apply Yds in Bad;unfold YmO in I;cbn in J;change(dimword 64)with 18446744073709551616 in*;intuition lia|exact B].
+exact(Yem x y ev(Ydq _(YbV 5)q Read x y None(YP _ _(proj1 M)_ _ R)Run)B).
Qed.
End Qajb.
Module Qajc.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN Qbp QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt QbU Qak QE0 Qada Qbe Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Qa5 Q5g Qads QAs QXY QK6 Q8g QHu QbK Qd3 QajM.
Lemma Ydex {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s name(ev+n2w 240)%w ->evaluate(YdGs name,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root P Live Word E Buf;destruct(Yc5 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6O s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:P en)by exact(YnU s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(Yem z t ev(f_equal(@Yy _)Frame)).
exact(YdeJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen(YdGQ en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)Run Buf).
Qed.
End Qajc.
Module Qajd.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qbe.
Definition Ydey(p:prog 64):=(match p with panLang.Store a e=>Yvv[184]a e|_=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition Ydez f:=Ydx(List.map strlit["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of"])f||arithmetic_reader 12 f.
Fixpoint Ydf0(p:prog 64):bool:=if excludes_site YPG YdHL p then true else negb(YPG p) &&match p with|Seq a b=>Ydf0 a&&Ydf0 b&& (excludes_site YPG YdHL b||fallthrough_check Ydey Ydez a)
|If _ a b=>Ydf0 a&&Ydf0 b|Dec _ _ _ b=>Ydf0 b|DecCall _ _ f _ b=>YdHL f&&Ydez f&&Ydf0 b|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "extend_memory")
|_=>false end.
Section Transfer.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis leaves:forall q,Ydey q=true ->YdFa root start P q.
Hypothesis calls:forall q f args,Ydez f=true ->YN q f args ->YdFb root start P q f args.
End Transfer.
End Qajd.
Module Qaje.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt QaB QaG QaL Qah Qbe Qak QcY Qap QbY QY QadZ Qadw.
Local Opaque Yh evaluate.
Lemma Ydf1 {F}(s t:state 64 F)k sh es p rv:mapped s ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->exists val(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (k,val) /\evaluate(p,mid)=(Some(panSem.Return rv),last) /\Yy t=Yy last.
Proof.
intros M Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail& ->).
assert(L:lookup_code Yh(strlit "extend_memory_cost1")vs=Some(pc,(ls,rt)))by(now rewrite<-(proj1 M)).
set(en:=set_locals ls(dec_clock s))in*.
assert(Check:arithmetic_reader 12(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
pose proof(YbV 12 _ Check vs pc ls rt L en z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists val,mid,u end.
split;[exact(YQ _ en z _ Body M)|];split;[exact Data|auto].
Qed.
Lemma Ydf2 {F}(s t:state 64 F)g e tail rv:code s=Yh ->evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->Yy t=Yy s \/evaluate(tail,s)=(Some(panSem.Return rv),t).
Proof.
intros C Run;destruct(Y5B _ _ _(panLang.Return e)_ _ eq_refl Run)as(w&_&E).
destruct(bool_decide(w=n2w 0));[now right|left].
eapply(Ydq _(YbV 0) (panLang.Return e)eq_refl s t _);[exact C|exact E].
Qed.
End Qaje.
Module Qajf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt QaB QaG QaL Qah Qbe Qak QcY Qap QbY QY QadZ Qadw.
Local Opaque Yh evaluate.
Import Qaje QaF Qbl QhO QZ QaMj Qd3 QbK Qbt Qac.
Theorem Ydf3 {F}(s t:state 64 F)ev rv:mapped s ->YH ev ->YF s ev ->evaluate(Y7p,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Ev Run;destruct(Ydf1 _ _ _ _ _ _ _ M Run)as(a&m&u&Mm&Dm&Lm&Tail&End).
unfold Yj;rewrite(f_equal fst End:memory t=memory u).
destruct(Ydf2 _ _ _ _ _ _(proj1 Mm)Tail)as[Du|Cont].
{ rewrite(f_equal fst Du:memory u=memory m),(f_equal fst Dm:memory m=memory s);reflexivity. }
destruct(returned_decl _ _ _ _ _ _ _ Cont)as(saved&q&Read&B& ->).
destruct(Yj m ev 32)as[len]eqn:Len.
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
change(eval m(Ygp 32)=Some saved)in Read.
rewrite(YeI m ev 32 len Em(Ycg m ev 32 Mm Fr ltac:(lia)eq_refl)Len)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
pose proof(YQ _ entry v _ First Mm)as Mv.
destruct(Ydf1 _ _ _ _ _ _ _ Mv After)as(b&m2&u2&Mm2&D2&L2&Rest&End2).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest)as(fin&Second&Last)end.
destruct(Ybl _ _ _ _ First)as(Lv&Gv).
assert(Em2:YF m2 ev)by(unfold YF;rewrite(f_equal snd D2:globals m2=globals v),Gv;exact Em).
assert(Saved:Ya m2(strlit "saved")len)by(unfold Ya;rewrite L2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbK m2 fin _(Var Local(strlit "saved"))_ len(YdC m2 _ ev 32 Em2)Saved Second)as(_&Restored&_).
pose proof(YQ _ m2 fin _ Second Mm2)as Mf.
assert(Done:Yy u2=Yy fin)by(eapply(Ydq _(YbV 0)_ _ fin u2 _(proj1 Mf)Last);reflexivity).
change(memory q(ev+n2w 32)%w=memory s(ev+n2w 32)%w).
rewrite(f_equal fst End2:memory q=memory u2),(f_equal fst Done:memory u2=memory fin),Restored.
unfold Yj in Len;rewrite<-(f_equal fst Dm:memory m=memory s);symmetry;exact Len.
Unshelve. all:reflexivity.
Qed.
End Qajf.
Module Qajg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt QaB QaG QaL Qah Qbe Qak QcY Qap QbY QY QadZ Qadw.
Local Opaque Yh evaluate.
Import Qaje QaF Qbl QhO QZ QaMj Qd3 QbK Qbt Qac Qajf Qaf QJ.
Theorem Ydf4 {F}(s t:state 64 F)ev rv:mapped s ->YH ev ->YF s ev ->evaluate(Y7p,s)=(Some(panSem.Return rv),t) ->Yy t=Yy s.
Proof.
intros M Fr Ev E;unfold Yy;f_equal;[|exact(YdFn s t _ _(or_introl eq_refl) (proj1 M)E)].
apply functional_extensionality;intro a;destruct(decide(a=(ev+n2w 32)%w))as[->|Away];[exact(Ydf3 s t ev rv M Fr Ev E)|].
exact(Yg3 Y7p s a(proj1 M) (YdFm s ev a(proj1 M)Ev Away) (Y7p,s) (reached_root _ _)eq_refl _ t E).
Qed.
End Qajg.
Module Qajh.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Lemma Ydf5 {F}(s t:state 64 F)fp sp amount rv:code s=Yh ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->Ya s(strlit "n")amount ->evaluate(Yi guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->w2n fp+w2n amount<=w2n sp.
Proof.
intros C Fp Sp Order Bytes Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&u&Read&First&_).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in Read;rewrite Fp in Read;injection Read as<-.
apply Y2M in First;[|exact C];destruct First as(Test&_).
destruct(YOy _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8W _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg;rewrite Bytes in Narg;injection Narg as<-.
rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Order);lia.
Qed.
End Qajh.
Module Qaji.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import Qajh QWv Q69 Qpg Qah.
Lemma Ydf6 {F}(s t:state 64 F)fp rv:code s=Yh ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->evaluate(Yi guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->memory t=memory s/\exists q,globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some p)in P;rewrite Fp in P;injection P as<-.
apply Y2M in First;[|exact C];destruct First as(Test&Next).
destruct(YOy _ _ _ Test)as(avail&n&_&Narg&_).
cbn[eval set_var set_locals locals]in Narg;rewrite FLOOKUP_UPDATE in Narg.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(q&v&Q&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert(E:q=ValWord(Yab fp n))by(unfold Yab;rewrite align_bitwise_and;injection Q as<-;reflexivity).
subst q;apply Y2M in Second;[|exact C];destruct Second as(_&Done).
apply(YavJ _ _ _ fp(Yab fp n)_)in Done;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&Mem&G);split;[exact Mem|exists(Yab fp n);exact G].
Qed.
Definition Ydf7 e:prog 64:=panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[e].
Theorem Ydf8 {F}(s t:state 64 F)e fp sp amount:code s=Yh ->Y8 s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->eval s e=Some(ValWord amount) ->evaluate(Ydf7 e,s)=(None,t) ->w2n fp+w2n amount<=w2n sp/\Y8 t/\locals t=locals s/\memory t=memory s/\
exists q,globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Arenas Fp Sp Order Arg E.
assert(Fn:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[Ydf7 evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yi guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
split;[exact(Ydf5 entry u fp sp amount _ C Fp Sp Order eq_refl Run)|].
split;[exact(YazG entry u _ C Arenas Run)|split;[reflexivity|exact(Ydf6 entry u fp _ C Fp Run)]].
Qed.
End Qaji.
Module Qajj.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import Qajh QWv Q69 Qpg Qah Qae3 Qaji.
Theorem Ydf9 {F}(s t:state 64 F)e fp sp amount:code s=Yh ->w2n sp<=scratchEnd ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->eval s e=Some(ValWord amount) ->evaluate(Ydf7 e,s)=(None,t) ->globals t=globals s|+ (strlit "frame_mem_ptr",ValWord(Yab fp amount)) /\w2n fp+w2n amount<=w2n(Yab fp amount)<=w2n sp.
Proof.
intros C Roof Fp Sp Order Arg E.
assert(Fn:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[Ydf7 evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yi guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
destruct(YdIK entry u fp sp amount _ C Fp Sp Order Roof eq_refl Run)as(_&_&G&Fit);exact(conj G Fit).
Qed.
End Qajj.
Module Qajk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Import Qaji Q3H Qa0 Qnh Qhy QZ Qacp QM1.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Ygp 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(Yfs(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(Ydf7 capacity_delta)(Seq(YFt slack_start capacity_delta)install_capacity).
Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.
Lemma YdfA {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap nc:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t/\locals t=locals s/\Yj t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya3 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya3 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydf8 s u _ fp sp(nc-cap)%w(proj1 M)(proj1 Live)Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YQ _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Ygp 24)=Some(ValWord base)).
{ apply(YeI u ev);[exact Ev|apply(Ycg u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Ygp 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YPC u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybl _ _ _ _ Store))as Lt;pose proof(proj2(Ybl _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfs(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdC;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbK _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y8 t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaK;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdH3 s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+intros k I;rewrite Gt,Gv;apply Keys;exact I.
+split;[intros a H;rewrite Wt by(apply Yqj;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yj;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa5.Yds ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End Qajk.
Module Qajl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Import Qaji Q3H Qa0 Qnh Qhy QZ Qacp QM1.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Ygp 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(Yfs(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(Ydf7 capacity_delta)(Seq(YFt slack_start capacity_delta)install_capacity).
Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.
Import Qajj Qajk Qad.
Definition YdfB {F}(s:state 64 F)ev(base required:word 64):=exists cap fp,Yj s ev 24=Word base/\Yj s ev 40=Word cap/\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n base/\w2n required<=w2n cap/\w2n base+w2n cap<=w2n fp.
Lemma YdfC {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap nc:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YdfB t ev base nc.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
pose proof(YdfA s t ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run Live)as(_&_&Bt&_).
destruct(Ya3 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya3 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydf8 s u _ fp sp(nc-cap)%w(proj1 M)(proj1 Live)Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YQ _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Ygp 24)=Some(ValWord base)).
{ apply(YeI u ev);[exact Ev|apply(Ycg u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Ygp 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YPC u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybl _ _ _ _ Store))as Lt;pose proof(proj2(Ybl _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfs(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdC;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(Ydf9 s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp&FitQ).
exists nc,(Yab fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbK _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.
End Qajl.
Module Qajm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import QY QZ Qby QU Qbe QaF Qadu Qajl QbK Qd3 Qa5.
Lemma YdfD {F}(s t:state 64 F)dst len addr size base newlen rv ev:mapped s ->YH ev ->YF s ev ->eval s dst=Some(ValWord addr) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n addr ->w2n addr+size<=w2n ev ->Ya s(strlit "nlen")newlen ->YdfB s ev base newlen ->evaluate(YdH6 dst len,s)=(Some(panSem.Return rv),t) ->Yad t ev.
Proof.
intros M Fr Ev D N Low High New(cap&fp&Base&Cap&Fp&Floor&Fit&EndCap)Run.
destruct(YaD(YFt dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaD(panLang.Store(Yfs(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YPC s u dst len addr size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc&Gl&W).
assert(A:eval u(Yfs(strlit "ev")32)=Some(ValWord(ev+n2w 32)%w))by(apply YdC;now rewrite Gl).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
destruct(YbK _ _ _ _ _ _ A V Store)as(_&Length&Other).
assert(Gv:globals v=globals s)by exact(eq_trans(proj2(Ybl _ _ _ _ Store))Gl).
assert(Data:Yy t=Yy v)by(exact(Ydq _(YbV 0) (panLang.Return(panLang.Const(n2w 0)))eq_refl v t _(proj1(YQ _ _ _ _ Store(YQ _ _ _ _ Clear M)))End)).
apply(Yem v t ev Data);unfold Yad,Yaa;exists fp;rewrite Gv.
assert(Keep:forall i,i=24 \/i=40 ->memory v(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite Other;[apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia|intro E;apply Yds in E;change(dimword 64)with 18446744073709551616 in*;intuition lia]. }
unfold Yj in Base,Cap;rewrite(Keep 24(or_introl eq_refl)),(Keep 40(or_intror eq_refl)),Length,Base,Cap;cbn[theWord];auto.
Qed.
End Qajm.
Module Qajn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Import Qaji Q3H Qa0 Qnh Qhy QZ Qacp QM1 Qajk QaC.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition proposed_capacity(c len:word 64):=if w2n c<? w2n len then(len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=if w2n c<? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F)cap:Ya s(strlit "cap")cap ->eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm Yda Yi guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:Ya s cap_name c ->Ya s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen")))
(Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c<+len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c<? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as<-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c<? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.
Theorem YdfE {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap newlen:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t/\Yj t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\
(forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yy after=Yy s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
pose proof(YnU s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YdfA after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu&Lu&Bu&Room).
split;[unfold P;apply(YnU u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcI;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End Qajn.
Module Qajo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Import Qaji Q3H Qa0 Qnh Qhy QZ Qacp QM1 Qajk QaC Qajn Qajl.
Theorem YdfF {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(fp sp base cap newlen:word 64):mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YdfB t ev base newlen.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yy after=Yy s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
pose proof(YnU s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YdfC after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(c&f&Bc&Cc&PtrFinal&Low&Le&Fits).
exists c,f;repeat split;try assumption;lia.
Qed.
End Qajo.
Module Qajp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Ygp 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match Yda with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(YdH6 clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Ygp 32)(Dec(strlit "cap")One(Ygp 40)
(Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:Yda=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
Import Qby QY Q3H Qajm Qajo Qajl QbK.
Theorem YdfG {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Yda,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYm in Run by(rewrite YVd by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycg s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygp 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycg s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4Q "len" "expand_by")=Some v3)in R3.
rewrite(Y2H _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbYm in B3 by(rewrite YVd by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI entry ev 24 _ Ev(Ycg s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Ygp 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(YnU s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
assert(R:YdfB entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f&Fp&_&_&EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold Yaa in EndCap;unfold Yj in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap|- *by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yad u3 ev);exact(YdfD entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.
End Qajp.
Module Qajq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Import Q3H Qajn QaF Qajm Qajo Qajl QbK.
Theorem YdfH {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Yda,s)=(Some(panSem.Return rv),t) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYm in Run by(rewrite YVd by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycg s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygp 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycg s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4Q "len" "expand_by")=Some v3)in R3.
rewrite(Y2H _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(YnU s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(YdfE entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI mid ev 24 _(proj1(proj1(proj2(proj2 Pm)))) (Ycg mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Ygp 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(YdfF entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as Reservation.
change(Yad u3 ev).
exact(YdfD mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr(proj1(proj1(proj2(proj2 Pm))))A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End Qajq.
Module Qajr.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QbK Qajp Qajq.
Lemma YdfI {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->reached(Yog op)u Yda v ->YfV v ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(Yda,v)=(Some(panSem.Return val),out) ->Yad v ev ->Yad out ev.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand Buf;pose proof Buf as(fp&Fp&Floor&Len&Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(YdHU op u v Op(proj1 Mu)R)as(amount&Sz&Bound).
destruct(proj1(proj2 Pv))as(f&sp&Fp' &Sp&Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Yaa(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Yaa(memory v)ev 24)in*;set(len:=Yaa(memory v)ev 32)in*;set(cap:=Yaa(memory v)ev 40)in*.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybp).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybp).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybp).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite<-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(YdfG v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv Buf).
- exact(YdfH v out ev rec root bs pl rows n bo arr tx log builder msg fence first(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv Buf).
Qed.
End Qajr.
Module Qajs.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qbe QaF QQ QaMj Qd3 QbK QkP Qa5 QaL QaG Qcc Qadt QEB QajS QajM Qadn QVu Qajd Qajg Qada Qajr Qado Q8w Qajb.
Definition remaining_setup_call f:=YdGV f&&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yog op)=true/\
fallthrough_check buffer_setup_leaf remaining_setup_call(Ydeu op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End Qajs.
Module QAU.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3 QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr.
Import QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax Qa7 Qbi Qf3.
Import QG QbC QbE QfC Qay QQ Qam QaZ Qah Qak Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qco Qcs QdA Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qbm Qc0 QTi Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Q1J QXZ QwN Qr1 Qgl QNG QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H Qat QaE QpL Qgk QhO QcY Qbl Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL QbY Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy QBP QkI QHd QjI Qf1 Qpa Qk7 QbU Qpg QEk Qbu QbX QadZ QaMj QadY Qbt QE0 Qada Qbe Qadn Qado QcQ QAs QXY QEB QE1 Qhy Q2z Qadl Qbc Q5g Qads QYF Qadt QCe QajN QajS QVu QbK Qd3 QajW QgB QG6 Q8L Qaja.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q8w.
Import Qth QCz Qqi.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN Qbp QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt QbU Qak QE0 Qada Qbe Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Qa5 Q5g Qads QAs QXY QK6 Q8g QHu Qajc Qaja Qd3 QbK QiA Qajs Qajb Qaj6 QajJ Qby Qap.
Definition Ylq {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=YfV s ev rec root bs pl rows n bo arr tx log builder msg fence first/\YdR s bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles s bs msg.
Lemma Yoq {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ylq s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ylq t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(P&I&H);split;[eapply YnU;eassumption|split;[eapply Yis;eassumption|unfold ordered_message_handles in*;now rewrite(f_equal fst E:memory t=memory s)]].
Qed.
Theorem YdfJ {F}(u t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->Ylq u ev rec root bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Ylq t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y7p \/body=Yi guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y7p,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:Ye0 body en addr).
{ destruct B as[->| ->].
- apply(YdFm en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 Mu)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yg3 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdFn en t body r B(proj1 Mu)Run)as G.
split;[exact(YdFd u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep G Dom End W Live)|].
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory u a).
{ intros a Hi;apply W;intros i In Eq;rewrite Eq in Hi;destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia. }
assert(Key:Yd6 u bs tx Yz).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(Yddm u t bs pl rows n bo arr tx log builder msg fence first hp Yz Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory u)msg j).
{ intros j Off;unfold Yaa;f_equal;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End QAU.
Module Qfq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QSA Qce QmH QdV Qf1 QjI Qcf Qbp QaN QjF QhN QnT QeU QQR QbY QQ QP7 QQQ QpY Qak QaG Qby QgB Qgl Qaj6 QajJ QAU.
Definition Yet {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=YdR s bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles s bs msg.
Lemma YZZ {F}(s t:state 64 F)key f args ev cost bs pl rows n bo arr tx log builder msg fence first:YrO f=Some cost ->mapped s ->YH ev ->YF s ev ->YxF s t key f args ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Ev(vs&p&ls&sh&val&z&Args&Look&Run& ->) (Ix&Handles).
set(en:=set_locals ls(dec_clock s))in*.
assert(Transfer:Yet z bs pl rows n bo arr tx log builder msg fence first ->Yet(set_var key val(set_locals(locals s)z))bs pl rows n bo arr tx log builder msg fence first).
{ intros(Iz&Hz);split;[exact(Yis z(set_var key val(set_locals(locals s)z))bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)|exact Hz]. }
apply Transfer.
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=scratchStart)in Lim.
assert(Frame:globals z=globals s/\forall a,w2n a+8<=w2n hp ->memory z a=memory s a).
{ unfold YrO in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YCC en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;intro Eq;rewrite Eq,Yq in A by lia;lia].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwL en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;left;lia]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(Key:Yd6 s bs tx Yz).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(Yddm s z bs pl rows n bo arr tx log builder msg fence first hp Yz Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->Yaa(memory z)msg j=Yaa(memory s)msg j).
{ intros j Off;unfold Yaa;f_equal;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End Qfq.
Module Qajt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby.
Lemma YdfK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop(blk:bool)spec item:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,List.In i[104;112;120;168] ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Yq;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| |]].
+unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in*;destruct blk;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Str b len Seg)as(_&_&Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold YV in Apart;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem YdfL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdfK s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(YdfK s t bs pl rows n bo arr tx log builder msg fence first hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(YdfK s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qajt.
Module Qaju.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD.
Lemma YdfM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->YcW t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((R&C&Ix) &Handles)G H Pt Al Span Bg Tg D B K.
pose proof(Yd8r s t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp stop(or_intror(conj eq_refl eq_refl))G H Pt Al Span Bg Tg D B K)as Gt.
pose proof(YdfL s t bs pl rows n bo arr tx log builder msg fence first hp stop R H Pt(proj1 Span)C Ix D B K)as CI.
split;[exact Gt|split;[exact(conj(Ycza t bs pl rows n bo arr tx log builder msg fence first Gt)CI)|]].
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Top&End&_);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Fit:forall j,j<=168 ->w2n(msg+n2w j)%w=w2n msg+j)by(intros j Off;apply Yq;pose proof(w2n_lt hp);lia).
assert(Slots:forall j,j=152 \/j=160 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j J;unfold Yaa;rewrite K;[reflexivity|rewrite Fit by lia;lia|].
intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Fit in Eq by lia;lia. }
unfold ordered_message_handles in*;rewrite(Slots 152(or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Handles.
Qed.
End Qaju.
Module Qajv.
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
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap QacF QaEx QaAa Qkx Qai QQ Qaw Qa5t Qi0 QaV QacE.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfD s ->lower<=clock(snd(evaluate(YfD,s))) ->w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->YcF YfD s(YmB addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaO _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd8u start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Ynd 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbUw u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y2X(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold YmB in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)YfD)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QaA Qaju Qfq.
Theorem YdfN {F}(start en s t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->reached YaI en YfD s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcW t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P Root Ev Cells Fr Link At Ix G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbI k _(Ybx k 6)YfD Checks s t _(YP _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YdfM s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yd0 YfD s(YmB a(memory s a))YfD).
{ refine(Yyp _ _ _(Yw5 a(memory s a))Y1g _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y1g in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YmB in*;rewrite(Yd8G en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qajv.
Module Qajw.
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
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yd0 YaI en(YmB addr initial)Yoa.
Proof.
intros M Ev Cells V Away Below.
refine(Yyp _ _ _(Yw5 addr initial)Y1g _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y1g in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure s z o(YP _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold YmB in*;rewrite(Yd8G en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Yoa)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QaA Qaju Qfq.
Theorem YdfO {F}(en s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->reached YaI en Yoa s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yoa,s)=(None,t) ->YcW t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Cells Fr Link At Ix G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbI k _(Ybx k 0)Yoa Checks s t _(YP _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YdfM s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End Qajw.
Module Qajx.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw.
Theorem YdfP input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YaT ex bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->YeV ex floor child account storage ->Ybg ex child msg ->YH child ->w2n bs<=w2n(Yx account) ->w2n bs<=w2n(Yx storage) ->(forall f,f=168 \/f=176 ->Yge dispatch(child+n2w f)%w) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists top,YeV ef top child account storage/\Ybg ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd9W input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef&We).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(Lef:Ybg ef child msg)by(exact(Ydbw ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord We Links)).
destruct(Yd9C _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaT mark bs tx msg fence first owns)by(change(YaT(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yiv ex mark _ _ _ _ Entry R)as Rm;pose proof(Ynw ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(Ydby mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&La&ha&Ra).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:YaT result bs tx msg fence first owns/\Ybg result child msg/\exists h,YeV result h child account storage).
{ destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[change(YaT(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(Ynw after result _ _(f_equal(@memory _ _)Hit)La)(ex_intro _ ha(Yiv after result _ _ _ _ Hit Ra))).
- assert(G2:YaT m bs tx msg fence first owns)by(change(YaT(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Ydby m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(Yiv after m _ _ _ _ Fm Ra)(Ynw after m _ _(f_equal(@memory _ _)Fm)La)(or_introl eq_refl)A Fit Query W)as(G3&Lz&hz&Rz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yn _ _ _ _ _ _ LocalSite Where)as At.
destruct(Ydbx input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl&Rl&Ll).
pose proof(proj1(Yd9A input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(YaT(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(Ynw last result _ _(f_equal(@memory _ _)Final)Ll)(ex_intro _ hl(Yiv last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr&Lr&hr&Rr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YYq start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(YmG input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaT lookup bs tx msg fence first owns).
{ apply(YHE result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YdD3 result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(YEA result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&R').
assert(Eq:hp=h')by(change(Yo result hp)in H;unfold Yo in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(Yd9U input ctxt s0 k(Yi guestFn_ext_code_of)ex result lookup addr D(Yn _ _ _ _ _ _ Sys Site)Matched Above)).
pose proof(Ydbg result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:Ybg lookup child msg).
{ refine(Ydbw result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr[(Low&End)|(Above&_)];[apply Old;lia|exact(High addr Above)]. }
destruct(Ydbz lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top&Rc).
exists top;exact(conj(Yiv codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
End Qajx.
Module Q9j.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qce Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QD0 QSl QTw QgH QeQ QaA QaQ QcQ Qas Qaq QbF QbY QaF Qadc Qad0 QfF Q3d QnQ QAu QaI QjS Qad Qbh Qa3 Qdi QaH QdO QtF Qacz QTb Qad1 QuY Qadk Qbo Qrb Qbc QaB Qadp Qaby Qpm Qbb QdI Qbm Qap Qadr QVu QbK Qd3 QajJ QaS Qby.
Lemma YdfQ {F}(s t:state 64 F)bs msg:Yy t=Yy s ->ordered_message_handles s bs msg ->ordered_message_handles t bs msg.
Proof. intros D;unfold ordered_message_handles;now rewrite(f_equal fst D:memory t=memory s). Qed.
Lemma YdfR {F}(s t:state 64 F)name src rest bs msg ret:mapped s ->YaJ(w2n msg+176)(globals s) ->ordered_message_handles s bs msg ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists u last,mapped u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M(hp&Ptr&ML&Ceiling)Buf Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaD(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YQ _ _ _ _ Copy Mb)|split;[|split;[exact Tail|now rewrite Exit]]].
assert(Keep:forall i,i+8<=176 ->Yaa(memory u)msg i=Yaa(memory s)msg i).
{ intros i Small;unfold Yaa;f_equal;rewrite(Kept _);[exact(f_equal(fun m=>m _)Mem)|left].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Buf.
Qed.
End Q9j.
Module Qyh.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QgB Qfq Q9j QPA QO4 Qain.
Lemma YdfS {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:YdR s bs pl rows n bo arr tx log builder msg fence first ->w2n key+20<=w2n bs ->Yd6 s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y7t hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybn s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yet s bs pl rows n bo arr tx log builder msg fence first ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I&O)E D B;exact(conj(Yis s t bs pl rows n bo arr tx log builder msg fence first I E D B)(YdfQ s t bs msg E O)).
Qed.
End Qyh.
Module Qajy.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH QacA Qac1 QacH QZC QTi Qga Quw Qb5 Qi0 Qas Qajx QhF Qap Qae QBc Qby Qyh QG6 QgB Qfq QajJ.
Theorem YdfT input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaT warmed bs tx msg fence first owns ->Yet warmed bs pl rows n bo arr tx log builder msg fence first ->Yd6 warmed bs tx key ->Yak bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YeV warmed floor child account storage ->Ybg warmed child msg ->YH child ->w2n bs<=w2n(Yx account) ->w2n bs<=w2n(Yx storage) ->(forall f,f=168 \/f=176 ->Yge dispatch(child+n2w f)%w) ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\YaT post bs tx msg fence first owns/\Yet post bs pl rows n bo arr tx log builder msg fence first/\exists top,YeV post top child account storage/\Ybg post child msg.
Proof.
intros D start Sys Active At U P Time base owns G(Ix&Oh)Mode Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd9W input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(YdfP input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)child floor account storage D Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap) (Yiv warmed ex _ _ _ _ eq_refl Rows)Links Fr Fa Fb Ord Call)as(top&R&L)end.
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yddl input ctxt s0 k sys ex ef lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry))U P Time Floor(Yis warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)Order eq_refl(YCV warmed ex bs tx key Mode eq_refl eq_refl eq_refl)Call)as Ifin end.
assert(Ordfin:ordered_message_handles ef bs msg).
{ pose proof G as(h&_&_&_&_&_&_&_&_&_&Top&Lim&_).
assert(Slots:forall i,i+8<=176 ->Yaa(memory ef)msg i=Yaa(memory warmed)msg i).
{ intros i Off;unfold Yaa;rewrite Keep;[reflexivity|left;unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Oh. }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|split;[eapply(lookup_handles_data ef);[exact(conj Ifin Ordfin)|reflexivity|reflexivity|reflexivity]|];exists top;split;[eapply(Yiv ef);[reflexivity|exact R]|exact L]]]]].
Qed.
End Qajy.
Module Qajz.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qga QFj QZ Qbl Qky Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0 Qajx QhF Qb5 Quw Qby Qyh Qfq QajJ QacB QajT Qaj0 Qac1 QaI QgB Q1J.
Lemma YdfU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW t bs pl rows n bo arr tx log builder msg fence first ->Yd8T s t hp stop ->aligned 3 hp ->w2n hp+24<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yet t bs pl rows n bo arr tx log builder msg fence first/\Yd6 t bs tx hp.
Proof.
intros((G&C&A&B) &O)Gt(Ptr&Gl&Obs)Al Span Dom Byte.
assert(Pt:Yo t stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof G as(h&_&_&_&P&_&_&Bs&Tx&Fence&Msg&Hi&_);unfold Yo in P;rewrite Ptr in P;injection P as<-.
assert(Keep:forall x,w2n x+8<=w2n hp ->memory t x=memory s x)by(intros x H;apply Obs;now left).
split;[split;[split;[exact(Ycza t bs pl rows n bo arr tx log builder msg fence first Gt)|split]|]|].
- exact(Ydbv s t hp stop tx _ C Ptr Pt ltac:(lia)ltac:(lia)Dom Byte Keep).
- exact(YddY s t bs pl rows n bo arr tx log builder msg fence first hp stop G(conj A B)Ptr Pt ltac:(lia)Dom Byte(fun x _=>Keep x)).
- assert(Slots:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j L;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact O.
- right;exact(Ydej s t bs pl rows n bo arr tx log builder msg fence first hp stop G A B Ptr Pt Al ltac:(lia)Dom Byte Keep).
Qed.
End Qajz.
Module Qak0.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qga QFj QZ Qbl Qky Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0 Qajx QhF Qb5 Quw Qby Qyh Qfq QajJ QacB QajT Qaj0 Qac1 QaI QgB Q1J QaiW Qaj6.
Lemma YdfV {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yd6 s bs tx key ->evaluate(Yd8L fee,s)=(None,t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\Yd6 t bs tx key.
Proof.
intros M Fr Ev(Ix&Order)Key Run;destruct(returning_delegation_fee s t child fee M Ev Run)as(_&G&Words).
pose proof Ix as((hp&_&_&_&H&_&Lim&Bs&Tx&Fence&Msg&First&_) &_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fit;apply Words;intro Eq;rewrite Eq in Fit;rewrite Yq in Fit by(destruct Fr as(_&End&_);change(w2n child+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;pose proof(proj1 Fr);lia. }
destruct(Yddm s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H G Dom Byte Keep)as(It&Kt).
split;[split;[exact It|]|exact Kt].
assert(Slots:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j L;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End Qak0.
Module Qak1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 Qoy QnQ QTb QAu QeQ Qa9 Qbd Qain QO4 QPA QNG QgT QeI QajJ Qby.
Theorem YdfW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Yj s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoX s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykr s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfk _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i Off;unfold Yaa;f_equal;apply(W fence(w2n first-w2n fence));pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(L&Len&End);try assumption.
- exact(proj1(Yfk _ _)Away fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Idx.
Qed.
End Qak1.
Module Qak2.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QD0 QSl QTw QgH QeQ QaA QaQ QcQ Qas Qaq QbF QbY QaF Qbm QaB QgG Qih QaH Qak Qadb QC1 Qadl Qadm Qadc Qadn QbK Qd3 QO4 QPA Qgl Qaz QG6 QWV QV6 Qr1 QeI QajY QaI QgB Qyh Qfq Qak1 Q9j Quw.
Theorem YdfX {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yd6 s bs tx addr ->Ya s(strlit "addr")addr ->Yao t bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\Yd6 t bs tx addr.
Proof.
intros M Ev(D&Slot)Field0((Rs&Cache&Idx) &Order)Mode Addr Rt Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yao en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycm s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yj en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(Ydbr en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yxf s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(Ydep en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdO s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(YdfW en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
split;[split;[exact(conj Rt(conj(Yxf fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdO fin t _ _ FrT Ifin)))|exact(YdfQ fin t bs msg(f_equal(@Yy _)FrT)Ofin)]|].
destruct Mode as[High|(Acc&Block)];[now left|right].
destruct(Ydeo en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YKg true s en _ _ eq_refl Acc) (YDY s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af&Bf).
exact(conj(YKg true fin t _ _ FrT Af)(YDY fin t _ _ FrT Bf)).
Qed.
End Qak2.
Module Qak3.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QD0 QSl QTw QgH QeQ QaA QaQ QcQ Qas Qaq QbF QbY QaF Qbm QaB QgG Qih QaH Qak Qadb QC1 Qadl Qadm Qadc Qadn QbK Qd3 QO4 QPA Qgl Qaz QWV QV6 Qr1 QeI QajY QaI QgB Qyh Qfq Qak1 Q9j Quw QWJ Qak2 QG6.
Lemma YdfY {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yd6 s bs tx key ->Yao t bs pl rows n bo arr tx log builder msg fence first ->evaluate(delegated_warm,s)=(None,t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\Yd6 t bs tx key.
Proof.
intros M K Ev Slot Fld Ix Mode Rt Run.
destruct(Yc5 s t None _ _ Run)as(fn&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Rz:Yao z bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycm t z bs pl rows n bo arr tx log builder msg fence first(eq_sym Outer)Rt)).
destruct(YdfX entry z child tab key ret bs pl rows n bo arr tx log builder msg fence first M Ev Slot Fld(lookup_handles_data s entry bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)(YCV s entry bs tx key Mode eq_refl eq_refl eq_refl)eq_refl Rz Call)as(Iz&Kz).
split;[exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yy _)Outer)(f_equal(@memaddrs _ _)Outer)(f_equal(@be _ _)Outer))|exact(YCV z t bs tx key Kz(f_equal(@Yy _)Outer)(f_equal(@memaddrs _ _)Outer)(f_equal(@be _ _)Outer))].
Qed.
End Qak3.
Module Qak4.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QaQ QcC QqE Qly QaB QhO QcY QacA Qaca QI7 Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qac7 Qabx QWJ QaiW QhF Quw Qcp QjS Qap Qby Q5P Qak0 Qak3 QG6 Qyh Qfq QaI QgB.
Theorem YdfZ {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns floor hp account storage:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->
(forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->Yet copied bs pl rows n bo arr tx log builder msg fence first ->Yd6 copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->YeV copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yo copied hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\(Yet warmed bs pl rows n bo arr tx log builder msg fence first/\Yd6 warmed bs tx key) /\YaT warmed bs tx msg fence first owns/\(exists stop target,w2n floor<=w2n stop/\YeV warmed stop child target storage) /\forall a,YHy owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root Ykt copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8J c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(YCV copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YD7,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yo mid hp)by(unfold Yo;rewrite Gl;exact H).
assert(Rm:YeV mid floor child account storage).
{ destruct Rows as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
unfold YeV;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(YhF copied mid floor account Mem Dom Byte Ra)(conj(YhF copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaT mid bs tx msg fence first owns).
{ refine(YHE copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd8e mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact(YdfV mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].
destruct(Ydbf mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw&_).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya3 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8e mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd9o paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(YdfV mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip&Mp).
exact(YdfY paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Ip Mp(Ycza warmed bs pl rows n bo arr tx log builder msg fence first(YAY warmed bs tx msg fence first owns _ Cover Gw))Warm). }
destruct(Ydbf mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp&_).
assert(Hp:Yo paid hp)by(unfold Yo;rewrite GpGl;exact Hm).
destruct(YdCz paid warmed child tab key floor hp account storage(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_&stop&target&Span&Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qak4.
Module Qak5.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QaiY QaiX QwR QhF Qb5 Qby Qbg Qcx QacC QFY QaI Quw QaiZ Qaia QacI Qaib Qaic Qi0 Qajv Qajw Qajy Qajz Qak4 Qyh Qfq.
Theorem Ydfa input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->Yj en child 112=Word msg ->FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child) ->YH child ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yet gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->YeV gate floor child a b ->Ybg gate child msg ->w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->(forall f,f=168 \/f=176 ->Yge en(child+n2w f)%w) ->evaluate(Yfl,gate)=(Ydy raised rv,ended) ->Yet ended bs pl rows n bo arr tx log builder msg fence first/\exists hp acc,YeV ended hp child acc b/\Ybg ended child msg.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Ev Fr G Ig Order Floor Rows Links Fa Fb Ord Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Entry Guard)))as M.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u h acc,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->YcW u bs pl rows n bo arr tx log builder msg fence first ->YeV u h child acc b ->Ybg u child msg ->exists hp,YeV ended hp child acc b/\Ybg ended child msg).
{ intros u h acc At End Gu Ru Lu;exact(Ydbj start en u ended lower child bs tx msg fence first base rv pl rows n bo arr log builder h acc b Ms(Yae _ _ _ D)U P Root Ev0 Cells Fr Link At Reg Gu End Tm(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ Gu)Ru Lu Ord). }
assert(FinishIx:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->YcW u bs pl rows n bo arr tx log builder msg fence first ->Yet u bs pl rows n bo arr tx log builder msg fence first ->Yet ended bs pl rows n bo arr tx log builder msg fence first).
{ intros u At End Gu Iu;exact(proj2(YdfN start en u ended lower child bs pl rows n bo arr tx log builder msg fence first rv Ms(Yae _ _ _ D)U P Root Ev0 Cells Fr Link At Iu Gu End Tm)). }
destruct(YHv gate ended raised rv bs tx msg fence first base M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(-> &Next&End);destruct(Finish gate floor a(Yn _ _ _ _ _ _ Guard Next)End G Rows Links)as(h&R&L);split;[exact(FinishIx gate(Yn _ _ _ _ _ _ Guard Next)End G Ig)|];exists h,a;auto. }
pose proof(path_mapped _ _ _ _ M At)as Mc.
destruct(YEA gate bs pl rows n bo arr tx log builder msg fence first child floor a b(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ G)Rows(proj1 Links)(proj2 Links))as(h&H&_&Lim&Rh).
pose proof Obs as(Ptr&GcGl&_);assert(E:h=key)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
pose proof G as(h&_&_&_&Ph&_&_&_&_&_&MsgEnd&Bound&_).
assert(E:h=key)by(change(Yo gate h)in Ph;unfold Yo in Ph,Ptr;rewrite Ph in Ptr;now injection Ptr);subst h.
pose proof Gc as(h&_&_&_&Hp&Ah&Hi&_).
assert(Hc:Yo copied stop)by(unfold Yo;rewrite GcGl,FLOOKUP_UPDATE;reflexivity).
assert(E:h=stop)by(change(Yo copied h)in Hp;unfold Yo in Hp,Hc;rewrite Hp in Hc;now injection Hc);subst h.
assert(Rc:YeV copied key child a b)by(exact(Ydbh gate copied key key stop child a b Rh(N.le_refl _)Fr ltac:(lia)Obs ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbg.reached_byte_order _ _ _ _ At))).
pose proof(Ydbi gate copied msg child key stop Links Fr ltac:(lia)ltac:(lia)Obs)as Lc.
destruct(YdfU gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig(YAY copied bs tx msg fence first(Yah base key stop)base(fun b n O=>or_introl O)Gc)Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbg.reached_byte_order _ _ _ _ At))as(Ic&Mode).
destruct raised.
- change(end_arm=ended)in Same;subst end_arm.
pose proof(Yd8o copied last rv(proj1 Mc)Tail)as Data.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(f_equal fst Data:memory last=memory copied)as Mem.
pose proof(lookup_handles_data copied last bs pl rows n bo arr tx log builder msg fence first Ic Data Dom Byte)as Il.
split;[eapply(lookup_handles_data last);[exact Il|exact(f_equal(@Yy _)Exit)|exact(f_equal(@memaddrs _ _)Exit)|exact(f_equal(@be _ _)Exit)]|].
exists key,a;exact(conj(Yiv last ended _ _ _ _ Exit(child_rows_data copied last _ _ _ _ Mem Dom Byte Rc))(Ynw last ended _ _(f_equal(@memory _ _)Exit)(Ynw copied last _ _ Mem Lc))).
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Same;destruct Same as(Next&EndArm).
assert(Ec:FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child))by(rewrite GcGl,FLOOKUP_UPDATE;exact Ev).
set(tab:=Yaa(memory copied)child 168).
assert(Slot:Yan copied child 168 tab)by(split;[apply(Ycg copied child 168 Mc Fr);[lia|reflexivity]|apply Ybp]).
pose proof(proj1 Lc)as Field;change(tab=Yaa(memory copied)msg 152)in Field.
assert(Msg:Yj copied msg 152=Word tab)by(rewrite Field;apply Ybp).
set(owns:=Yah base key stop).
destruct(YdfZ copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns key stop a b Mc Fr Key Ec Slot Msg Gc(fun b n O=>or_introl O)Ic Mode ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rc(N.le_refl _)Al Hc Ah Hi ltac:(lia)Tail)as(warmed&fin&W&End&Back&Kw& (Iw&Mw) &Gw& (top&acc&Span&New) &Keep).
destruct(Ydbm copied warmed bs tx msg fence first owns child Gc(or_introl Reg)Fr Keep Lc)as(Lw&Pc).
assert(Ea:Yx acc=Yx a)by(rewrite(proj1 New),Pc;exact(eq_sym(proj1 Rc))).
pose proof(Yn _ _ _ _ _ _ At W)as Path.
destruct(YdfT input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child top acc b D Sys Entry(Yn _ _ _ _ _ _ Guard Path)U P Time Gw Iw Mw Order Floor Kw Al Gap New Lw Fr ltac:(now rewrite Ea)Fb Ord End)as(post&z&Stores&Done&Eq&Gz&Ip&t&Rz&Lz).
pose proof(Yn _ _ _ _ _ _ Guard(Yn _ _ _ _ _ _ Path Stores))as Pub.
assert(BasePost:YcW post bs pl rows n bo arr tx log builder msg fence first)by(exact(YAY post bs tx msg fence first owns base(fun b l O=>or_introl O)Gz)).
destruct(Ydbk en post z child bs tx msg fence first base pl rows n bo arr log builder t acc b Me Ev0 Cells Fr Link Pub Reg BasePost Done(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ BasePost)Rz Lz)as(h&Res&Lres).
destruct(YdfO en post z child bs pl rows n bo arr tx log builder msg fence first Me Ev0 Cells Fr Link Pub Ip BasePost Done)as(BaseZ&Iz).
assert(Fz:Yl end_arm=Yl z)by(now rewrite Exit,Back,Eq).
assert(BaseArm:YcW end_arm bs pl rows n bo arr tx log builder msg fence first)by(change(YaT(Yl end_arm)bs tx msg fence first base);now rewrite Fz).
destruct(Finish end_arm h acc(Yn _ _ _ _ _ _ Guard Next)EndArm BaseArm(Yiv z end_arm _ _ _ _ Fz Res)(Ynw z end_arm _ _(f_equal(@memory _ _)Fz)Lres))as(final&Rfin&Lfin).
split;[eapply(FinishIx end_arm);[exact(Yn _ _ _ _ _ _ Guard Next)|exact EndArm|exact BaseArm|eapply(lookup_handles_data z);[exact Iz|exact(f_equal(@Yy _)Fz)|exact(f_equal(@memaddrs _ _)Fz)|exact(f_equal(@be _ _)Fz)]]|].
exists final,acc;auto.
Qed.
End Qak5.
Module Qak6.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0 Qajx QhF Qb5 Quw Qby Qyh Qfq QgB QajJ.
Theorem Ydfb input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->Yet en bs pl rows n bo arr tx log builder msg fence first ->YcW en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->(forall f,f=168 \/f=176 ->Yge en(child+n2w f)%w) ->forall floor a b,YeV en floor child a b ->Ybg en child msg ->w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->evaluate(YaI,en)=(Ydy raised rv,ended) ->exists gate z hp,reached YaI en Yfl gate/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl ended=Yl z/\YcW gate bs pl rows n bo arr tx log builder msg fence first/\Yet gate bs pl rows n bo arr tx log builder msg fence first/\YeV gate hp child a b/\Ybg gate child msg.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Handles G Order Floor Ord low a b Rows Links LA LB Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YEq raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy raised rv,last))in Eval.
destruct(YEN raised YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcW ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycz ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros cell Owned;destruct(Yxw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9W input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Fex:Yl ex=Yl en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles(f_equal(@Yy _)Fex)(f_equal(@memaddrs _ _)Fex)(f_equal(@be _ _)Fex))as(Ix&Ox).
pose proof(Yddl input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Entry AtEx)U P Time Floor Ix Order Arg(YdfS ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->Yaa(memory ef)msg j=Yaa(memory ex)msg j).
{ intros j Off;unfold Yaa;rewrite Word;[reflexivity|left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Ox. }
assert(R0:YeV ex low child a b)by(apply(Yiv en ex);[now rewrite Frame,Eq|exact Rows]).
assert(L0:Ybg ex child msg)by(apply(Ynw en ex);[change(memory(Yl ex)=memory en);rewrite Frame,Eq;reflexivity|exact Links]).
destruct(YdfP input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)child low a b D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q R0 L0 Fr LA LB Ord Call)as(hp0&Re&Le).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfl gate/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfl gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd8E _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcW gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
exists gate,z,hp0;split;[exact Site|split;[exact R|split;[now rewrite Final,Exit,Z|split;[exact Gg|]]]].
assert(Eg:Yl gate=Yl ef)by(now rewrite Gp,FramePost).
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first(conj Iy Oy)(f_equal(@Yy _)Eg)(f_equal(@memaddrs _ _)Eg)(f_equal(@be _ _)Eg))|].
exact(conj(Yiv ef gate _ _ _ _ Eg Re)(Ynw ef gate _ _(f_equal(@memory _ _)Eg)Le)).
Qed.
End Qak6.
Module Qak7.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp QaYU QaF Qac QaEz Qam Qc5 QgP QPW Qaa Qkl QaF6 QVN Qc7 QaF3 Qno Qi0 Qga Qjx Qe2 Qah Qdj.
Theorem Ydfc {F}(start x en entry:state 64 F)lower child rec a:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x YaY en ->Yy en=Yy x ->reached YaY en YaI entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->Yge entry a.
Proof.
intros M B U P Rx T Layout Re Eq Visit Cur Above;pose proof(proj1 M)as C.
destruct(Yd9G start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YG7 op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y8 en).
{ exists hp,fp,sp;split;[unfold YaK;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(Yn _ _ _ _ _ _ Rx Re)as Depth;pose proof(YP _ _ C _ _ Depth)as Ce.
destruct(YE9 start en C Depth)as(_&other&R&Init);rewrite G,Cur in R;injection R as<-.
intros q u Seen Observer;pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbqM start en u q M B Depth A Path Observer)].
destruct(YbqG en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qak7.
Module Qak8.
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
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap QacF QaEx QaAa Qkx Qai QQ Qaw Qa5t Qi0 QaV.
Import QacG Qga QVq QBc QaG Qabw QacW QacE QacI QacZ.
Lemma Ydfd {F}(en:state 64 F)child msg a:mapped en ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->forall initial p,Y1g p=true ->forall s r t,reached YaI en p s ->YmB a initial s ->evaluate(p,s)=(r,t) ->YmB a initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure s t r(YP _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;assert(Msg:forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w).
{ intros i In Bad;assert(i<=168)by(repeat destruct In as[<-|In];try contradiction;lia);apply(f_equal w2n)in Bad;rewrite Yq in Bad by(change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Frame:forall i,List.In i[48;56;80] ->a<>(child+n2w i)%w).
{ intros i In Bad;assert(i<=80)by(repeat destruct In as[<-|In];try contradiction;lia);apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YmB in*;rewrite(Yd9j en s t child msg a _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma Ydfe {F}(en s t:state 64 F)child msg rv a:mapped en ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->Yge en a ->reached YaI en YfD s ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:Yd0 YaI en(YmB a(memory s a))YfD).
{ refine(Yyp _ _ _(Yw5 _ _)Y1g _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(Ydfd en child msg a M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbqO en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma Ydff {F}(en s t:state 64 F)child msg a:mapped en ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->reached YaI en Yoa s ->evaluate(Yoa,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:Yd0 YaI en(YmB a(memory s a))Yoa).
{ refine(Yyp _ _ _(Yw5 _ _)Y1g _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(Ydfd en child msg a M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qak8.
Module Qak9.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QacX QacW Qi0 QI7 QaF QacZ Qacb Qacc QOW QTi Qbb QaiP Qak8.
Theorem Ydfg input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->scratchStart<=w2n y<w2n child ->Yge en y ->Ydf gate child msg ->evaluate(Yfl,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136/\memory ended y=memory gate y).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YSe start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Old:Ykz en msg x/\Ykz en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Ydfe en u ended child msg rv y Me Ev Cells Fr Link Size J Ord AtF End). }
destruct(YHv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9p copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9r input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Ydff en post z child msg y Me Ev Cells Fr Link Size J AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykz en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YSg en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qak9.
Module QakA.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0 QacY Qacd QaiQ Qak9.
Theorem Ydfh input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->YcW en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->scratchStart<=w2n y<w2n child ->Yge en y ->evaluate(YaI,en)=(Ydy false rv,ended) ->memory ended y=memory en y.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YEq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy false rv,last))in Eval.
destruct(YEN false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcW ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycz ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9W input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfl gate/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfl gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy false rv,z) /\Yl end_post=Yl z).
{ exact(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcW gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split;[rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Ydfg input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first y D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(memory(Yl ended)y=memory en y);rewrite Final,Exit,Z;change(memory z y=memory en y).
rewrite Held;apply Obs;right;exact(conj(proj1 J)OrdLink).
Qed.
End QakA.
Module QakB.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QacX QacW Qi0 QI7 QaF QacZ Qacb Qacc QOW QTi Qbb.
Theorem Ydfi input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 112)%w ->Ydf gate child msg ->evaluate(Yfl,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 32=Yj gate msg 32/\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YSe start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w 32)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+32)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykz en msg x/\Ykz en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd9m en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YHv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9p copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9r input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd9n en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykz en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YSg en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QakB.
Module QakC.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0 QacY Qacd QakB.
Theorem Ydfj input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->YcW en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->Yge en(child+n2w 112)%w ->evaluate(YaI,en)=(Ydy false rv,ended) ->Yj ended msg 32=Yj en msg 32.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YEq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy false rv,last))in Eval.
destruct(YEN false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcW ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycz ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9W input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfl gate/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfl gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy false rv,z) /\Yl end_post=Yl z).
{ exact(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcW gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split;[rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Ydfi input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Recipient&_).
change(Yj(Yl ended)msg 32=Yj en msg 32);rewrite Final,Exit,Z;change(Yj z msg 32=Yj en msg 32);rewrite Recipient;unfold Yj;apply Obs;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QakC.
Module QakD.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QaQ QcC QqE Qly QaB QhO QacA Qaca QI7 Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qap Qac7 Qabx QWJ Qgd Qbl QcY Qa8 QiD Qby.
Lemma Ydfk {F}(s t:state 64 F)child fee:mapped s ->YH child ->YF s child ->fee<dimword 64 ->evaluate(Yd8L fee,s)=(None,t) ->Ybj t child 64+fee=Ybj s child 64.
Proof.
intros M Fr Ev Fit Run.
destruct(Yc5 s t None _ _ Run)as(b&ls&sh&v&u& (vs&Args&Lookup&_) &Call&Frame&_).
change(Some[ValWord(n2w fee)]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M),YaTE in Lookup;injection Lookup as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")(n2w fee))by(unfold entry,Ya;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yj s child 64)as[before]eqn:Gas.
pose proof(Y05 entry u child before(n2w fee)v Ev A(YeI entry child 64 before Ev(Ycg s child 64 M Fr ltac:(lia)eq_refl)Gas)Call)as(after&Paid&Eq).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)Frame).
unfold Ybj;rewrite Gas;unfold Yj;rewrite Mem,Paid;rewrite w2n_n2w,N.mod_small in Eq by exact Fit;exact Eq.
Qed.
Theorem Ydfl {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\exists fee,(fee=100 \/fee=3000) /\Ybj warmed child 64+fee=Ybj copied child 64/\Yj warmed child 192=Yj copied child 192.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root Ykt copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8J c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YD7,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaT mid bs tx msg fence first owns).
{ refine(YHE copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
assert(C64:Ybj mid child 64=Ybj copied child 64)by(unfold Ybj,Yj;rewrite Mem;reflexivity).
assert(Sep:forall j,List.In j[64;192] ->YHy owns(child+n2w j)%w).
{ intros j J;right;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top;change(2952790016<=w2n child)in Low;change(2952790016<=w2n(child+n2w j)%w);destruct J as[<-|[<-|[]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Apart:forall i,List.In i[64;184] ->(child+n2w 192)%w<>(child+n2w i)%w).
{ intros i[<-|[<-|[]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
destruct(negb _)in Branch.
- destruct(Yd8e mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exists 100;split;[now left|split].
+rewrite<-C64;exact(Ydfk mid warmed child 100 Mm Fr Em ltac:(change(100<18446744073709551616);lia)Branch).
+destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid).
unfold Yj;rewrite(Paid _(Apart 64 ltac:(cbn;auto)) (Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
- destruct(Ya3 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8e mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd9o paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
exists 3000;split;[now right|split].
+rewrite<-C64;unfold Ybj,Yj at 1;rewrite(Keep _(Sep 64 ltac:(cbn;auto)));exact(Ydfk mid paid child 3000 Mm Fr Em ltac:(change(3000<18446744073709551616);lia)Fee).
+destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid).
unfold Yj;rewrite(Keep _(Sep 192 ltac:(cbn;auto))),(Paid _(Apart 64 ltac:(cbn;auto))(Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
Qed.
End QakD.
Module QakE.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QacX QacW Qi0 QI7 QaF QacZ Qacb Qacc QOW QTi Qbb QaiP QakD QiD Qa8.
Theorem Ydfm input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->
(forall j,List.In j[64;192] ->Yge en(child+n2w j)%w) ->Ydf gate child msg ->evaluate(Yfl,gate)=(Some(panSem.Return rv),ended) ->exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybj ended child 64+fee=Ybj gate child 64/\Yj ended child 192=Yj gate child 192.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Orders Handle Run.
assert(Safe:forall i,List.In i[64;192] ->YXi i)by(intros i[<-|[<-|[]]];unfold YXi;cbn;intuition lia).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
assert(Fin:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->forall i,List.In i[64;192] ->Yj ended child i=Yj u child i).
{ intros u Edge E i J;exact(YdbY en u ended child msg rv i Me Ev Cells Fr Link Size(Safe i J)(Orders i J)Edge E). }
destruct(YHv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exists 0;split;[now left|split];[unfold Ybj;rewrite(Fin gate(Yn _ _ _ _ _ _ At Visit)End 64 ltac:(cbn;auto));lia|exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End 192 ltac:(cbn;auto))].
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
pose proof(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as Final.
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Ydfl copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&fee&Fee&Debit&Spill).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9r input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Below:forall j,List.In j[64;192] ->scratchStart<=w2n(child+n2w j)%w).
{ intros j[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Suffix:forall j,List.In j[64;192] ->Yj ended child j=Yj warmed child j).
{ intros j J;rewrite(Final j J);change(Yj(Yl end_arm)child j=Yj warmed child j);rewrite Frame,Eq,Back;change(Yj z child j=Yj warmed child j).
rewrite(YdbZ en post z child msg j Me Ev Cells Fr Link Size(Safe j J)AtStores Done).
unfold Yj;apply Wcode;right;exact(conj(Below j J)(Orders j J)). }
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall j,List.In j[64;192] ->Yj copied child j=Yj gate child j).
{ intros j J;unfold Yj;apply Wcopy;right;change(w2n Yz)with scratchStart in Hi.
pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey).
change(w2n Yz)with scratchStart in Limit;pose proof(Below j J);lia. }
exists fee;split;[now right|split].
+unfold Ybj in*;rewrite(Suffix 64 ltac:(cbn;auto)),<-(Copy 64 ltac:(cbn;auto));exact Debit.
+rewrite(Suffix 192 ltac:(cbn;auto)),Spill;exact(Copy 192 ltac:(cbn;auto)).
Qed.
End QakE.
Module QakF.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QWJ Qa9c QaMe Qkx Qnm QqJ Qabt QGi QhO Qabz Qak QZ QcY Qbl Qa8 QWG.
Lemma Ydfn {F}(s t:state 64 F)child n err:mapped s ->YH child ->YF s child ->n<dimword 64 ->evaluate(Yd8L n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Ybj s child 64<n.
Proof.
intros M Fr Ev Fit E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(rewrite(proj1 M);exact(gas_fee_lookup false)).
destruct(Yd8Q s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yi guestFn_charge_gas)_ err Fn eq_refl E)as(z&Call&_).
set(en:=unary_entry s(strlit "amount")(n2w n))in*.
destruct(Yj s child 64)as[bal]eqn:Bal.
pose proof(YeI en child 64 bal Ev(Ycg s child 64 M Fr ltac:(lia)eq_refl)Bal)as Read.
rewrite evaluate_eqn in Call;cbn[Yi guestFn_charge_gas body evaluate_body]in Call.
unfold Ygp,Ya9,Yfs in Read;rewrite Read in Call;destruct(bool_decide _)in Call;[|discriminate].
lazymatch type of Call with context[evaluate(Seq ?p ?q,?st)]=>set(stage:=st)in*;destruct(evaluate(Seq p q,stage))as[r last]eqn:Run in Call;injection Call as ->_;pose proof(YcMv p q stage last err(proj1 M)(Yd8P q eq_refl)Run)as Guard end.
assert(B:Ya stage(strlit "gl")bal/\Ya stage(strlit "amount")(n2w n))by(unfold stage,en,unary_entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct B as(G&Cost);rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite G,Cost in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
unfold Ybj;rewrite Bal;rewrite w2n_n2w,N.mod_small in Guard by exact Fit.
destruct(N.ltb_spec(w2n bal)n);[assumption|];cbn in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;discriminate.
Qed.
Lemma Ydfo {F}(copied last:state 64 F)err child:mapped copied ->YH child ->YF copied child ->evaluate(Ykt,copied)=(Some(Exception(strlit "EvmErr")err),last) ->Ybj copied child 64<3000.
Proof.
intros M Fr Ev Run;pose proof(proj1 M)as C;rewrite(proj1 cold_access_shape)in Run.
destruct(Yd81 _ _ _ _ _ _ _ _ _ _ C(YhT(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs&b&ls&rt&v&z&fin&Args&Look&_&Test&_&Tail&Exit).
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8J c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Cm:code mid=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(YcMv _ _ mid fin err Cm(Yd8P Yjm eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Em:YF mid child)by(unfold YF;rewrite(f_equal snd Data:globals mid=globals copied);exact Ev).
assert(Vm:mapped mid)by(split;[exact Cm|change(memaddrs z=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Test));exact(proj2 M)]).
assert(Eq:Ybj mid child 64=Ybj copied child 64)by(unfold Ybj,Yj;rewrite(f_equal fst Data:memory mid=memory copied);reflexivity).
destruct(negb _)in Branch.
- pose proof(Ydfn mid fin child 100 err Vm Fr Em ltac:(change(100<18446744073709551616);lia)Branch);lia.
- pose proof(Ydfn mid fin child 3000 err Vm Fr Em ltac:(change(3000<18446744073709551616);lia)(YcMv _ _ mid fin err Cm(Yd8P delegated_warm eq_refl)Branch));lia.
Qed.
End QakF.
Module QakG.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QacX QacW Qi0 QI7 QaF QacZ Qacb Qacc QOW QTi Qbb QaiP QakD QiD Qa8 QakF.
Theorem Ydfp {F}(gate ended:state 64 F)child rv bs tx msg fence first owns:mapped gate ->YH child ->YaT gate bs tx msg fence first owns ->Ydf gate child msg ->evaluate(Yfl,gate)=(Ydy true rv,ended) ->Ybj gate child 64<3000.
Proof.
intros M Fr G Handle Run.
destruct(YHv gate ended true rv bs tx msg fence first owns M G Run)as[(Bad&_)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)];[discriminate|].
destruct(YKL gate copied child bs tx msg fence first owns key stop Fr G Handle Obs)as(tab&Ec&_).
pose proof(Ydfo copied last rv child(path_mapped _ _ _ _ M Where)Fr Ec Rest)as Bound.
pose proof G as(hp&old&fresh&warm&Hptr&_).
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
unfold Ybj,Yj in*;rewrite Wcopy in Bound;[exact Bound|right].
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey).
change(w2n Yz)with scratchStart in Limit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QakG.
Module QakH.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Qcc QBc Qabw Qnm Qi0 QacY Qacd QaiQ QakE QiD Qa8 Q9b QakG.
Theorem Ydfq input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->YcW en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->
(forall j,List.In j[64;192] ->Yge en(child+n2w j)%w) ->evaluate(YaI,en)=(Ydy raised rv,ended) ->if raised then Ybj en child 64<3000 else exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybj ended child 64+fee=Ybj en child 64/\Yj ended child 192=Yj en child 192.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Orders Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YEq raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy raised rv,last))in Eval.
destruct(YEN raised YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcW ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycz ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9W input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfl gate/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfl gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd8E _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)|];exact(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcW gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split;[rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct raised.
- pose proof(Ydfp gate z child rv bs tx msg fence first base(path_mapped _ _ _ _ Me Site)Fr Gg Handle R)as Short.
unfold Ybj,Yj in Short;rewrite Obs in Short;[exact Short|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|apply Orders;cbn;auto]].
- destruct(Ydfm input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Orders Handle R)as(fee&Fee&Debit&Spill).
assert(Origin:forall j,List.In j[64;192] ->Yj gate child j=Yj en child j).
{ intros j J;unfold Yj;apply Obs;right;split;[destruct J as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact(Orders j J)]. }
assert(E:memory ended=memory z).
{ change(memory(Yl ended)=memory z);now rewrite Final,Exit,Z. }
exists fee;split;[exact Fee|split].
+unfold Ybj in*;unfold Yj at 1;rewrite E;rewrite<-(Origin 64 ltac:(cbn;auto));exact Debit.
+unfold Yj at 1;rewrite E;change(Yj z child 192=Yj en child 192);rewrite Spill;exact(Origin 192 ltac:(cbn;auto)).
Qed.
End QakH.
Module Q9k.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition Ydfr:=discard "memcpy"[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")].
Definition Ydfs:prog 64:=Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 152)])(Var Local(strlit "n")).
Definition Ydft:=Seq Ydfs(panLang.Return(panLang.Const(n2w 0))).
Definition Ydfu:=Seq Ydfr Ydft.
Definition Ydfv:=match Yi guestFn_set_retdata with Seq _ p=>p|_=>panLang.Skip end.
Definition Ydfw:=match Ydfv with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Example retdata_tail_site:Ydfv=Dec(strlit "cap")One(Ya9(strlit "ev")216)
(Dec(strlit "dst")One(Ya9(strlit "ev")144)(Seq Ydfw Ydfu)).
Proof. reflexivity. Qed.
Example retdata_publish_quote:YaEE YI 0 Ydft=Some 8.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydfx {F}(s t:state 64 F)ev dst len rv k:code s=Yh ->YF s ev ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->evaluate(Ydfu,s)=(Some(panSem.Return rv),t) ->source_work YI Ydfu s=Some k ->k<=51+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yj t ev 152=Word len/\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev D N Fit Room E W.
destruct(YaaS _ _ _ _ _ _(fun st en v Run=>Ymq Ydfr eq_refl st en v Run)E W)as(u&i&j&Copy&I&Rest&J& ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
pose proof(QeA.copy_call_range s u(Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))dst(w2n len)C D ltac:(rewrite n2w_w2n;exact N)Fit Room Copy)as Bytes.
pose proof(QgA.YaZA s(Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))(w2n len)C ltac:(rewrite n2w_w2n;exact N)Fit None u i Copy ltac:(discriminate)I)as Price.
pose proof(YQT YI 0 Ydft 8 retdata_publish_quote u j Cu J)as Tail.
assert(Keys:forall key,FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intro key;exact(YbI key _(Ybx key 3)Ydfr ltac:(vm_compute;reflexivity)s u None C Copy). }
destruct(YxZ _ _ _ _ Copy)as(Loc&_).
destruct(YcO _ _ _ _ _ _ Rest)as(v&Put&End).
apply Ypj in End;subst t.
destruct(Ybl _ _ _ _ Put)as(_&G).
assert(Eu:YF u ev)by(unfold YF;rewrite Keys;exact Ev).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Loc;exact N).
destruct(YbK u v _(Var Local(strlit "n"))_ len(YdC u _ ev 152 Eu)Nu Put)as(_&Len&Other).
split;[change(i<=4+(38+96*(w2n len/8+w2n len mod 8)))in Price;lia|].
cbn[empty_locals set_locals globals memory];split;[intro key;rewrite G;apply Keys|split;[exact Len|intros a Out Miss;rewrite Other by exact Miss;apply Bytes;exact Out]].
Qed.
End Q9k.
Module QakI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QaZ Qpm QeA Qbb.
Lemma Ydfy {F}(s t:state 64 F)ev rec tail dst src len base n:code s=Yh ->Yjo ev rec tail ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->w2n base+n<=w2n rec ->evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo D N Before Run a A;pose proof(proj1(Yayc _ _ _ Geo))as Room.
pose proof(proj1(proj2 Geo))as Gap.
apply(copy_call_range s t dst src len base n C D N ltac:(lia)ltac:(lia)Run);right.
lia.
Qed.
End QakI.
Module QQ3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import Qpm QakI Q6l QcX QjU Qv3 QaZ QaC QeA Qbb.
Definition Yw0 {F}(s:state 64 F)(floor roof:N):=exists size,Ya s(strlit "out_size")size/\forall len,eval s(Yk4 128)=Some(ValWord len) ->let copied:=N.min(w2n size)(w2n len)in copied=0 \/exists base off,eval s(Ya9(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\
floor<=w2n(base+off)%w/\w2n(base+off)%w+copied<=roof.
Theorem Ydfz {F}(s t:state 64 F)floor roof:code s=Yh ->roof+32<dimword 64 ->Yw0 s floor roof ->evaluate(Yso,s)=(None,t) ->forall a,w2n a+8<=floor \/roof<=w2n a ->memory t a=memory s a.
Proof.
intros C Fit(size&Size&Window)Run.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");Yk4 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(Yk4 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yg4 _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(Yad7 true)in Look.
pose proof(Yad9 true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yad8 in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCt F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yi guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YRA true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yl st=Yl s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite YadA;reflexivity).
specialize(Window len eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base&off&Base&Off&Lo&W)].
+change(N.min(w2n size)(w2n len)=0)in Z;rewrite Z in Bound;exfalso;apply NZ;rewrite<-(n2w_w2n actual);f_equal;lia.
+assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ya9(strlit "ev")24)=Some(ValWord base))by(change(eval(Yl st)(Ya9(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yh)by(change(code(Yl st)=Yh);rewrite Fr;exact C).
pose proof(YaL6 st(Ya9(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite<-Mem.
apply(QeA.copy_call_range st u _(Ya9(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Dst);[rewrite n2w_w2n;exact A|lia|lia|exact Body|lia].
Qed.
End QQ3.
Module Q8b.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW.
Definition Ydg0:exp 64:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)).
Definition Ydg1:exp 64:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "n")).
Lemma Ydg2 {F}(s:state 64 F)g yes q k:eval s g=Some(ValWord(n2w 0)) ->source_work YI q s=Some k ->source_work YI(Seq(If g yes panLang.Skip)q)s=Some(3+operand_steps g+k).
Proof.
intros G W;assert(Skip:evaluate(If g yes panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. }
rewrite Ya7;cbn[work_layer];rewrite Skip,G.
change(Yji 1(YoM(Some((1+operand_steps g)+1))(work_layer YI(source_work YI)q s))=Some(3+operand_steps g+k)).
rewrite<-Ya7,W.
change(Some(1+((1+operand_steps g+1)+k))=Some(3+operand_steps g+k));f_equal;lia.
Qed.
Theorem Ydg3 {F}(s t:state 64 F)ev dst cap len rv k:code s=Yh ->YF s ev ->Ya s(strlit "n")len ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya9(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->source_work YI(Yi guestFn_set_retdata)s=Some k ->k<=73+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yj t ev 152=Word len/\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
assert(Z:eval s Ydg0=Some(ValWord(n2w 0))).
{ cbn[Ydg0 eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
lazymatch type of E with _=>change(evaluate(Seq(If Ydg0 YcMs panLang.Skip)Ydfv,s)=(Some(panSem.Return rv),t))in E end.
apply(YaZ5 _ _ _ _ _ _ Z)in E.
rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c&a&EC&R& ->).
rewrite Cap in EC;injection EC as<-.
set(sc:=set_var(strlit "cap")(ValWord cap)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d&b&ED&Run& ->).
change(eval s(Ya9(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as<-.
set(sd:=set_var(strlit "dst")(ValWord dst)sc)in*.
assert(D:Ya sd(strlit "dst")dst/\Ya sd(strlit "n")len/\Ya sd(strlit "cap")cap)by(unfold sd,sc,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(D&N' &B).
assert(G:eval sd Ydg1=Some(ValWord(n2w 0))).
{ cbn[Ydg1 eval];rewrite B,N';cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_ge _ _)Reuse);reflexivity. }
apply(YaZ5 _ _ Ydg1 _ _ _ G)in Run.
destruct(YaL YI Ydfu sd)as(j&J).
destruct(Ydfx sd b ev dst len rv j C Ev D N' Fit Room Run J)as(Price&Results).
split;[|exact Results].
unfold Ydfw,Ydfv in Run||idtac.
let yes:=eval cbv[Ydfw Ydfv Yi guestFn_set_retdata body]in Ydfw in lazymatch yes with If _ ?a _=>pose proof(Ydg2 sd Ydg1 a Ydfu j G J)as EJ end.
change(source_work YI(Seq Ydfw Ydfu)sd=Some(6+j))in EJ.
destruct(YaL YI Ydfv s)as(h&H).
assert(PriceH:h=10+(6+j)).
{ rewrite retdata_tail_site in H.
destruct(YaaJ _ _ _ _ _ _ _ _ E H)as(c&x&v&EC&R1&V& ->);rewrite Cap in EC;injection EC as<-.
destruct(YaaJ _ _ _ _ _ _ _ _ R1 V)as(d&y&w&ED&R2&W2& ->).
change(eval s(Ya9(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as<-.
change(source_work YI(Seq Ydfw Ydfu)sd=Some w)in W2;rewrite EJ in W2;injection W2 as<-;change(5+(5+(6+j))=10+(6+j));lia. }
lazymatch type of W with _=>change(source_work YI(Seq(If Ydg0 YcMs panLang.Skip)Ydfv)s=Some k)in W end.
lazymatch type of W with context[If _ ?yes _]=>pose proof(Ydg2 s Ydg0 yes Ydfv h Z H)as K end.
rewrite K in W;injection W as<-;change(6+h<=73+96*(w2n len/8+w2n len mod 8));lia.
Qed.
Import QyS Qmf QQ3.
Theorem Ydg4 {F}(s t:state 64 F)ev dst cap len k:code s=Yh ->YF s ev ->eval s(Yk4 128)=Some(ValWord len) ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya9(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->evaluate(YoJ,s)=(None,t) ->source_work YI YoJ s=Some k ->k<=82+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yj t ev 152=Word len/\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
destruct(YCf _ _ _ _ _ E W)as(vs&pc&ls&sh&rv&z&j&Args&Look&Body&J& -> & ->).
change(extra.OPT_MMAP(eval s)[Yk4 120;Yk4 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(Yk4 120))as[v|]eqn:P in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(Ydg3 en z ev dst cap len rv j C Ev eq_refl Cap Dst NZ Reuse Fit Room Body J)as(Price&Frame)end.
split;[change(9+j<=82+96*(w2n len/8+w2n len mod 8));lia|exact Frame].
Qed.
End Q8b.
Module QakJ.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae.
Definition Ydg5:prog 64:=panLang.Call(Some(Some(Local,strlit "dst"),None))(strlit "alloc")
[QU.increment(strlit "n")(n2w 8)].
Definition Ydg6 i k:prog 64:=panLang.Store(Yfs(strlit "ev")i)(Var Local k).
Definition Y93 hp len:=Yab hp(len+n2w 8)%w.
Theorem Ydg7 {F}(s t:state 64 F)hp len:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")len ->w2n len+32<dimword 64 ->evaluate(Ydg5,s)=(None,t) ->let stop:=Y93 hp len in
Ya t(strlit "dst")hp/\ Ya t(strlit "n")len/\ memory t=memory s/\
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yz.
Proof.
intros C HP Lim Len Fit E stop;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&sh&out&u&Args&L&Call& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ybe s _ _ _ Len)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en u(len+n2w 8)%w out C eq_refl Call)as(base&P&Ext&Max& -> &Mem&G)end.
change(Yo s base)in P;unfold Yo in P,HP;rewrite HP in P;injection P as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len|].
split;[exact Mem|split;[exact G|specialize(Ext Lim);rewrite Yq in Ext by lia;unfold stop,Y93;lia]].
Qed.
Example retdata_grow_shape:Ydfw=If Ydg1(Seq Ydg5(Seq(Ydg6 144(strlit "dst"))(Ydg6 216(strlit "n"))))panLang.Skip.
Proof. reflexivity. Qed.
Theorem Ydg8 {F}(s t:state 64 F)ev hp len cap:code s=Yh ->YF s ev ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")len ->Ya s(strlit "cap")cap ->w2n cap<w2n len ->w2n len+32<dimword 64 ->w2n ev+280<=dimword 64 ->evaluate(Ydfw,s)=(None,t) ->let stop:=Y93 hp len in
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yz/\
Ya t(strlit "dst")hp/\Ya t(strlit "n")len/\ Yj t ev 144=Word hp/\Yj t ev 216=Word len/\
(forall a,a<>(ev+n2w 144)%w ->a<>(ev+n2w 216)%w ->memory t a=memory s a).
Proof.
intros C Ev HP Lim N Cap Small Fit Room E stop.
assert(G:eval s Ydg1=Some(ValWord(n2w 1))).
{ cbn[Ydg1 eval];rewrite Cap,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_lt _ _)Small);reflexivity. }
rewrite retdata_grow_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn iota in E.
destruct(Ya3 _ _ _ _ E)as(u&Alloc&Stores).
destruct(Ya3 _ _ _ _ Stores)as(v&Ptr&Count).
destruct(Ydg7 s u hp len C HP Lim N Fit Alloc)as(D&Nu&Mu&Gu&Bounds).
assert(Eu:YF u ev)by(unfold YF;rewrite Gu,FLOOKUP_UPDATE;exact Ev).
destruct(YbK u v _(Var Local(strlit "dst"))_ hp(YdC u _ ev 144 Eu)D Ptr)as(_&P&Other).
destruct(Ybl _ _ _ _ Ptr)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;rewrite Gv;exact Eu).
assert(Nv:Ya v(strlit "n")len)by(unfold Ya;rewrite Lv;exact Nu).
destruct(YbK v t _(Var Local(strlit "n"))_ len(YdC v _ ev 216 Ev')Nv Count)as(_&S&Other').
destruct(Ybl _ _ _ _ Count)as(Lt&Gt).
split;[now rewrite Gt,Gv,Gu|split;[exact Bounds|]].
split;[unfold Ya;rewrite Lt,Lv;exact D|split;[unfold Ya;rewrite Lt;exact Nv|]].
split;[unfold Yj;rewrite Other';[exact P|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|].
split;[exact S|intros a X Y;now rewrite Other',Other,Mu by assumption].
Qed.
End QakJ.
Module QakK.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Definition Ydg9 {F}(s t:state 64 F)ev hp len:=let stop:=Y93 hp len in(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s|+(strlit "heap_ptr",ValWord stop))key) /\
w2n hp+w2n len+8<=w2n stop<=w2n Yz/\
Yj t ev 144=Word hp/\Yj t ev 152=Word len/\Yj t ev 216=Word len/\
(forall a,(w2n a+8<=w2n hp \/w2n hp+w2n len<=w2n a) ->
(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
Theorem YdgA {F}(s t:state 64 F)ev hp len cap rv:code s=Yh ->YF s ev ->Yo s hp ->w2n hp<=w2n Yz ->w2n Yz<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "n")len ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ydg9 s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
assert(NZ:len<>n2w 0)by(intro Eq;subst len;change(w2n cap<0)in Grow;lia).
assert(Z:eval s Ydg0=Some(ValWord(n2w 0)))by(cbn[Ydg0 eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(evaluate(Seq(If Ydg0 YcMs panLang.Skip)Ydfv,s)=(Some(panSem.Return rv),t))in E.
apply(YaZ5 _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c&x&EC&R& ->);rewrite Cap in EC;injection EC as<-.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d&b&_&Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ydv Ydfw Ydfu entry b rv(fun a b v Run=>Yiq Ydfw eq_refl a b _ Run)Body)as(u&Put&Tail).
assert(B:Ya entry(strlit "n")len/\Ya entry(strlit "cap")cap)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(Ydg8 entry u ev hp len cap C Ev H Lim(proj1 B)(proj2 B)Grow Fit Room Put)as(G&Bound&D&Nu&Ptr&Size&Before).
assert(Eu:YF u ev)by(unfold YF;rewrite G,FLOOKUP_UPDATE;exact Ev).
destruct(YaL YI Ydfu u)as(k&W).
destruct(Ydfx u b ev hp len rv k(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu D Nu Fit ltac:(pose proof(w2n_lt(Y93 hp len));lia)Tail W)as(_&Keys&Len&After).
assert(Slots:forall i,List.In i[144;216] ->Yj b ev i=Yj u ev i).
{ intros i[<-|[<-|[]]];apply After;try(right;rewrite Yq by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Ydg9;split;[intro key;cbn[set_locals globals];rewrite Keys,G;reflexivity|split;[exact Bound|]].
split;[change(Yj b ev 144=Word hp);rewrite Slots by(cbn;auto);exact Ptr|split;[exact Len|]].
split;[change(Yj b ev 216=Word len);rewrite Slots by(cbn;auto);exact Size|].
intros a Out Away;change(memory b a=memory entry a);rewrite After by(auto;apply Away;cbn;auto);apply Before;apply Away;cbn;auto.
Qed.
Theorem YdgB {F}(s t:state 64 F)ev hp len cap:code s=Yh ->YF s ev ->Yo s hp ->w2n hp<=w2n Yz ->w2n Yz<=w2n ev ->w2n ev+280<=dimword 64 ->eval s(Yk4 128)=Some(ValWord len) ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(YoJ,s)=(None,t) ->Ydg9 s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
destruct(YaL YI YoJ s)as(k&W).
destruct(YCf _ _ _ _ _ E W)as(vs&pc&ls&sh&rv&z&j&Args&Look&Run&J& -> &_).
change(extra.OPT_MMAP(eval s)[Yk4 120;Yk4 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(Yk4 120))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(YdgA en z ev hp len cap rv C Ev H Lim High Room eq_refl Cap Grow Fit Run)end.
Qed.
End QakK.
Module QakL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby.
Lemma YdgC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop(blk:bool)spec item:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i Hi;apply Yq;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| |]].
+unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in*;destruct blk;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Str b len Seg)as(_&_&Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold YV in Apart;lia.
Qed.
Theorem YdgD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdgC s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(YdgC s t bs pl rows n bo arr tx log builder msg fence first hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(YdgC s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End QakL.
Module Qk9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv.
Lemma YSu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yet s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt&Cache&Idx) &Handles)Keys D B Keep.
pose proof Rt as(hp&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[split;[apply(YVH s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YdgD s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]]|].
assert(Slots:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j Off;unfold Yaa;rewrite W;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End Qk9.
Module QakM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ Qhy Qab Qa5 Qad5 QaI QhF Qb5 QdE Qk9 Qfq.
Lemma YdgE {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first:Ydx Y7Y f=true ->mapped s ->YF s ev ->YH ev ->Yet s bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Ywq _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Y5U ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YBO p en ev _ _ addr(proj1 M)Ev(Yy0 _ _ Globals) (Ywq _ _ Calls)Check Away)as Safe.
exact(Yg3 p en addr(proj1 M)Safe(p,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(YAn k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yar _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Yqj;try exact Fr;lia.
Qed.
Lemma YdgF {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YF s ev ->YH ev ->Yet s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_stack_pop,s)=(r,t) ->Yaf r ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YCC s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YEH s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YO4 s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YCC s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read);now rewrite(proj1(YEH s t ev sp rv Ev Read Run)).
+now rewrite(f_equal snd(YO4 s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Yqj;try exact Fr;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ QBq QGE Qhy Qgk Qad6 Qqe QdE QdZ Qap Qa5.
Lemma YdgG {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Ygu s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
{ intros k In;exact(globals_check_sound k _(Yv5 k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all:destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yqj;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(YdAU s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbUa s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QakM.
Module QnW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce Qyh Qfq QakM.
Definition Yee {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=Ya5 s ev rec/\Yet s bs pl rows n bo arr tx log builder msg fence first.
Lemma YjZ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Yl t=Yl s ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Frame(Stack&G).
assert(E:Yy t=Yy s)by(change(Yy(Yl t)=Yy(Yl s));now rewrite Frame).
split;[exact(Yh7 s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))].
Qed.
Lemma YdgH {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(Stack&G);split;[exact(Yh7 s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E D B)].
Qed.
Lemma YqR {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(stmt,s)=(r,t) ->YaX r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yee x ev rec bs pl rows n bo arr tx log builder msg fence first).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdgH x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(Yux stmt s P Transport _(Yo1 stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YBf f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAi x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdgE x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdgF(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdgG(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
End QnW.
Module QakN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF.
Lemma YdgI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yet s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt&Cache&Idx) &Order) [H P Al Span BG TG D B Old].
pose proof Rt as(h&_&_&_&Ph&_&_&_&_&_&Top&End&_).
unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
split;[split;[eapply YVH;eassumption|apply(YdgD s t bs pl rows n bo arr tx log builder msg fence first hp stop Rt H P(proj1 Span)Cache Idx D B);auto]|].
assert(Slots:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i Fit;unfold Yaa;rewrite Old;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End QakN.
Module Qd6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qbd QcK Qa9 Qaq Qas Qbh QaI QaQ Qae Qa3 Qdc Qbq QaW Qad.
Open Scope N_scope.
Definition Yh8 bs tx msg(items:list table_instance) (a:word 64):=YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/exists r b len,List.In r items/\YZ r b len/\YB b len a.
Definition Ygq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
Yc1 s hp owns((old++fresh)++warm) /\List.NoDup(map Yx((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma YqZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Ygq t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Stop Al Span BG TG Dom Byte Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Lemma Ytc {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp.
Proof.
intros(H&Al&Lim&Block&Tx&Msg&Top&End&_&_&_&_&_&Group&_)a[B|[T|[M|(r&b&len&I&Seg&W)]]];unfold YB in*;try lia.
destruct(proj1(proj1 Group r I))as(Base&Width&Stride&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Limit);lia.
Qed.
End Qd6.
Module QakO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qd6 Qaq.
Lemma YdgJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Member base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len;auto.
Qed.
Theorem YdgK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdgJ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(YdgJ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(YdgJ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
Lemma YdgL bs tx msg old fresh warm a:Yh8 bs tx msg(old++fresh)a ->Yh8 bs tx msg((old++fresh)++warm)a.
Proof. intros[H|[H|[H|(r&b&len&In&Seg&Cell)]]];[left;exact H|right;left;exact H|right;right;left;exact H|right;right;right;exists r,b,len;split;[apply in_or_app;auto|auto]]. Qed.
Lemma YdgM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros Layout Member base Off Slot R Grow Dom Byte Keep.
exact(YdgJ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm blk spec item Layout Member Off Slot R Grow Dom Byte(fun a In=>Keep a(YdgL bs tx msg old fresh warm a In))).
Qed.
Theorem YdgN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros Layout H P Grow Cache Idx Dom Byte Keep.
exact(YdgK s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout H P Grow Cache Idx Dom Byte(fun a In=>Keep a(YdgL bs tx msg old fresh warm a In))).
Qed.
End QakO.
Module QRV.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv Qbo QnW QaF Qd6 QakO QaP Qaq.
Definition YWC {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yet s bs pl rows n bo arr tx log builder msg fence first.
Lemma YAV {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yet s bs pl rows n bo arr tx log builder msg fence first ->exists hp old fresh warm,YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm.
Proof. intro H;pose proof H as(((hp&old&fresh&warm&Rest) &_) &_);exists hp,old,fresh,warm;split;assumption. Qed.
Theorem YdgO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YWC t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(Layout& ((_&Cache&Idx) &Order))P Al Span BG TG D B Keep.
pose proof(YqZ s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout P Al Span BG TG D B Keep)as New.
pose proof Layout as(H&_&_&_&_&_&Top&End&_).
split;[exact New|split;[split;[exists stop,old,fresh,warm;exact New|exact(YdgN s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout H P(proj1 Span)Cache Idx D B Keep)]|]].
assert(Slots:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i Fit;unfold Yaa;rewrite Keep;[reflexivity|right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
Definition YdgP {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first hp:word 64)(old fresh warm:list table_instance):heap_assertion.
Proof.
refine {|cells:=Yh8 bs tx msg((old++fresh)++warm);holds:=fun m=>YWC(set_memory m s)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm|}.
intros m m' Keep Layout;pose proof(proj1 Layout)as(H&Al&Lim&_).
exact(YdgO(set_memory m s)(set_memory m' s)_ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout H Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl Keep).
Defined.
End QRV.
Module QakP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QnW Qk9.
Lemma YdgQ {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YLG a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
Qed.
End QakP.
Module QakQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc QcY Qbl Qad8 QdV QakP QnW.
Lemma YdgR {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya9(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycg s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ya9(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ya9(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya9(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCX(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCZ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCY base sp i);set(pb:=YdCY base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCX(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCZ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRk _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRk _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCa base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdCa base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(YdgQ s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YjZ s s6 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)WriteA)as Lu.
destruct(Ybl _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YdgQ u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YjZ z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QakQ.
Module QakR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc Qkx QqJ Qei QGX QaZ QcY Qbl.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ya9(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yi guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import QdV Qad9 QnW QakQ.
Lemma YdgS {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(swap_call,s)=(r,t) ->YaX r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yi guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YjZ u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(YdgR en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YjZ s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yi guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YdgT {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "item")item ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_op_swap,s)=(r,t) ->Yaf r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YqR _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(YqR _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhL _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya9(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycg x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya9(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YjZ x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YdgS x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Flow).
*pose proof(YdgS x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(YqR swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End QakR.
Module QakS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM.
Import QdV QdE Qbh Qrb QaI QhF Qb5 QgB QnW Qaj6 Qfq QajJ Qby.
Theorem YdgU {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YPM,s)=(r,t) ->Yaf r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V&C&B&Stack) &Ix).
pose proof Ix as((G&Cache&Idx) &Handles).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCT s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCV s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCU x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCW x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Yee u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
assert(W:forall addr,w2n addr+8<=w2n hp ->memory u addr=memory s addr)by(intros;rewrite Outside by(left;assumption);now rewrite Mem).
assert(Key:Yd6 s bs tx Yz)by(left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]).
split;[exact(proj1(Yddm s u bs pl rows n bo arr tx log builder msg fence first hp Yz(proj1 Ix)Key Hp Gl ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)W))|].
pose proof G as(h&_&_&_&H&_&_&_&_&_&Top&Fin&_);unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(Slots:forall j,j+8<=176 ->Yaa(memory u)msg j=Yaa(memory s)msg j)by(intros j Off;unfold Yaa;rewrite W;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]).
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles. }
pose proof(YqR YQZ u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdgH z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QakS.
Module QakT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVB n)].
Import QdV QadB QGX QakS QnW.
Lemma YdgV {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_op_push,s)=(r,t) ->Yaf r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YbVC s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPM,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(YqR(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(YqR(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhL s u _ _ E);exact Arg).
exact(YdgU u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first(YQ _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem YdgW {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(YbtK b Range)as L.
unfold routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yi guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtN b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtg b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdgV en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A Size(YjZ s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body G)as Lu.
apply(YdgH u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End QakT.
Module Q9t.
Import QSV QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK Qacf Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU QaH Qbl Qf5 Qap QnZ Qd2 QbY QbD Qde Qbo Qag QaF Qad5 QaI QhF Qb5 QdE Qdv Qfq Qk9.
Lemma YdgX {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,YeF ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Yd0j s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k helpers _(YmF,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Q9t.
Module QVH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce QnW Q9t.
Theorem YdgY {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->Yee z ev rec bs pl rows n bo arr tx log builder msg fence first) ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YjZ z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YjZ z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YjZ u t ev rec bs pl rows n bo arr tx log builder msg fence first End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdgX entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YdgZ {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first:YwC YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(YdgY s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold YwC in Check;destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(YkY _ _ _ Path(YaZ s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(YqR leaf(YaZ s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(YjZ s(YaZ s op)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QVH.
Module QakU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq QdV Q9c QadA QadC Qtm QakR QakT QVH QnW.
Theorem Ydga {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdCe b Range)as L.
unfold QQV.routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCg(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCg;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yi guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCi b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCj b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdgT en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A(YjZ s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body G)as Lu.
apply(YdgH u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem Ydgb {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:YdDU b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold YdDU,YdCk in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A&B);apply N.leb_le in A,B.
apply(YdgY s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(Ydga b(YaZ s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first(conj A B)eq_refl M Fr(YjZ s(YaZ s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(YdgZ s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
apply(YdgY s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdgW b(YaZ s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first(conj A B)eq_refl M Fr(YjZ s(YaZ s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Run Good).
Qed.
End QakU.
Module Qqf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq QdV Q9c QadA QadC Qtm QRU QadK QakU QVH QnW.
Definition Ydgc {F}(s:state 64 F)(op:word 8):=YdDU(w2n op)=true \/(YdAe(w2w op)=true/\eval s(Ya9(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem Ydgd {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ydgc s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Static|(Pop&Empty)]Fetch M Fr Low Gap Live Call;[exact(Ydgb s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)|].
apply(YdgY s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaZ s(w2w op))in*.
pose proof(proj2(YdAf en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(YjZ s z ev rec bs pl rows n bo arr tx log builder msg fence first Eq Live).
Qed.
End Qqf.
Module QakV.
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
Import QdY Qwj Qaa Qw4 QSV QB1 QaA QdL QbN QA4 QaV Qgs Qai QfD Qha Qg3 QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qan Qc9 Qhj QfY Qhl Qg0 Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau QhM QbW QeC Qhp Qgz QbT QhY QhR Qd7 Qhh QhV Qhc QhX QhZ QhP Qfx QhL Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK QaF.
Import QmY QIq Qa0 QcW Qeh QY FrameIterationWork QbZ QhU QoR QL2 Qhr Qpq Qbo.
Import Qag Qah ProtectedGlobal QdE QdV QaI.
Import Qyh Qfq Qk9.
Lemma Ydge {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yo9,s)=(None,t) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Run;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Yo9=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yar k(fun _=>false)_(Yo9,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k[<-|[<-|[<-|[]]]];apply Keys;reflexivity.
- intros;now rewrite(YOc _ _ Run).
Qed.
Theorem Ydgf {F}(mid fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped mid ->Yet mid bs pl rows n bo arr tx log builder msg fence first ->Ya mid(strlit "done")(n2w 1) ->(forall ep,evaluate(QdY.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid) ->eval mid YkZ=Some(ValWord(n2w 1)) ->evaluate(Ybu,mid)=(None,fin) ->Yet fin bs pl rows n bo arr tx log builder msg fence first/\Ya fin(strlit "go")(n2w 0).
Proof.
intros M G Done Preserve Kind Finish.
change(evaluate(If Yzc YGY panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya3 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya3 _ _ _ _ Rest)as(ep&Epi&Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep YkZ=Some(ValWord(n2w 1)))by(change(eval(Yl ep)YkZ=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YUY in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
split;[|exact(YbMN ep fin Branch)].
apply(Ydge ep fin bs pl rows n bo arr tx log builder msg fence first);[change(mapped(Yl ep));rewrite Same;exact M| |exact Branch].
apply(lookup_handles_data mid ep bs pl rows n bo arr tx log builder msg fence first G);[change(Yy(Yl ep)=Yy(Yl mid));now rewrite Same|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)].
Qed.
End QakV.
Module QO7.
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
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qqf QnW QakV Qyh Qfq Qk3.
Definition Ydgg {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yet s bs pl rows n bo arr tx log builder msg fence first/\exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya5 s ev rec.
Lemma YKV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yl t=Yl s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E I;exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first I(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Theorem Ydgh {F} root(s:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>Ydgg u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>Yet u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached root s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->~YdEJ a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached root s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
(~Ydgc a op) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->L b) ->forall x y j,reached root s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->L x ->G y/\(Yam Yap y=true ->L y).
Proof.
intros L G M Finish Other.
assert(Gf:forall x y:state 64 F,Yl y=Yl x ->G x ->G y)by(exact(fun x y=>YKV x y _ _ _ _ _ _ _ _ _ _ _ _)).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y)ev rec);now rewrite E]]]]. }
intros x y j At Iter Work Time Before.
destruct(YbMV root s x y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- pose proof(Lf _ _ Frame Before)as Lm.
assert(Branch:G fin/\(Ya fin(strlit "go")(n2w 0) \/L fin)).
{ destruct(classic(YdEJ mid))as[(Kind&Clean)|Rest];[|exact(Finish _ _ Site Done End Time Rest Lm)].
pose proof(path_mapped _ _ _ _ M Site)as Mm.
assert(Epi:forall ep,evaluate(QdY.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(w&Snap&Count)];intro ep;[exact(YdE2 mid ep(proj1 Mm)Ok)|exact(YdEH mid ep w(proj1 Mm)Snap Count)]. }
destruct(Ydgf mid fin bs pl rows n bo arr tx log builder msg fence first Mm(proj1 Lm)Done Epi Kind End)as(Gend&Stop);split;[exact Gend|now left]. }
destruct Branch as(R& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+intro On;destruct(YeL _ On)as(w&Guard&Pos&_).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybk(Ya0 x)pc)in*.
pose proof(Lf x a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(Ydgc a op))as[Test|Test];[|exact(Other a out op Site Fetch Test Body Time La)].
destruct La as(Ix&ev&rec&Fr&Low&Gap&Stack).
destruct(Ydgd a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap(conj Stack Ix)Body)as(S&Io).
split;[exact Io|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
Theorem Ydgi {F}(s:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>Ydgg u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>Yet u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->~YdEJ a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
(~Ydgc a op) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->L b) ->forall x y j,reached driver s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->L x ->G y/\(Yam Yap y=true ->L y).
Proof. exact(Ydgh driver s lower bs pl rows n bo arr tx log builder msg fence first). Qed.
End QO7.
Module QJE.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Definition YUw {F}(s:state 64 F)parent:=exists base sp cap,Yj s parent 8=Word base/\ Yj s parent 16=Word sp/\ Yj s parent 232=Word cap/\
w2n sp<=w2n cap/\ 0<w2n cap<=1024/\ scratchStart<=w2n base/\ w2n base+32*w2n cap<=w2n parent.
Lemma Ydgj {F}(s:state 64 F)parent:Ygu s parent ->YUw s parent.
Proof. intros(base&sp&cap&fp&top&A&B&C&D&E&H&J&_);exists base,sp,cap;tauto. Qed.
Lemma Ydgk {F}(s t:state 64 F)parent:
(forall i,List.In i[8;16;232] ->Yj t parent i=Yj s parent i) ->YUw s parent ->YUw t parent.
Proof.
intros Keep(base&sp&cap&A&B&C&Rest);exists base,sp,cap;rewrite !Keep by(cbn;auto);auto.
Qed.
Lemma YPZ {F}(s:state 64 F)child rec parent previous bs pl rows n bo arr tx log builder msg fence first:Ya5 s child rec ->w2n child<=w2n parent ->YUw s parent ->Yet s bs pl rows n bo arr tx log builder msg fence first ->let u:=Yfn s parent previous in
Ya5 u parent previous/\Yet u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(_&_&Empty&base0&sp0&cap0&fp&top&_&_&_&_&_&_&_&T&P&Low&Ord&High)Above(base&sp&cap&A&B&C&Bounds&Cap&Floor&Roof)Ix u.
assert(Keys:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros key Ev Cur;unfold u,Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- split;[unfold YF,u,Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold Ybh in*;rewrite Keys by discriminate;exact Empty|].
exists base,sp,cap,fp,top;rewrite !Keys by discriminate;repeat split;try assumption;try lia.
- apply(YSu s u _ _ _ _ _ _ _ _ _ _ _ _ Ix);try reflexivity.
intros key[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
Import QoR Qwj FrameIterationWork Qcg Qba QaK QdY QcW QiD Qaa.
End QJE.
Module QUJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD.
Import Qpz QcZ Qbt QbX Qrx QDm Qkf QSk Qjr QCO QadL QaU Qja QbG.
Import FrameIterationWork Qba Qay QY Qac Qak Qcv QaC QbJ QdY QN9 QIq QnJ Qje QmY QcW Qeh Qhr QJ QN QG Qpy Qy7 QbZ Qat QaE QT Qaf.
Import Qe5 QIN Qui Qbl QbV QiD Qa8 Qde.
Lemma Ydgl {F}(s t:state 64 F)exn:code s=Yh ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(YwS,s)=(None,t) ->exists err ls u rv,exn=ValWord err/\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(Yi guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\Yl t=Yl u.
Proof.
intros C Err Call;destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&b&ls&sh&rv&z&Args&L&Body&_& ->).
cbn[YwS extra.OPT_MMAP eval]in Args;rewrite Err in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(Yi guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:A;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YayN _ _ Shape)as[err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body||reflexivity.
Qed.
End QUJ.
Module QakW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import Qpm QeA Qbb QakI Q6l QcX QjU Qv3 QaZ QaC QQ3.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,Ya s(strlit "out_size")size/\ forall len,eval s(Yk4 128)=Some(ValWord len) ->let copied:=N.min(w2n size)(w2n len)in copied=0 \/exists base off,eval s(Ya9(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\
w2n(base+off)%w+copied<=w2n rec.
Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:code s=Yh ->Yjo ev rec tail ->output_window s rec ->evaluate(Yso,s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size&Size&Window)Run a High.
assert(Range:Yw0 s 0(w2n rec)).
{ exists size;split;[exact Size|intros len Read;destruct(Window len Read)as[Z|(base&off&Base&Off&W)]];
[now left|right;exists base,off;auto 7 using N.le_0_l]. }
pose proof(proj1(Yayc _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
exact(Ydfz s t 0(w2n rec)C ltac:(lia)Range Run a(or_intror High)).
Qed.
End QakW.
Module Q9W.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf Qab.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 Qag QZ.
Import QbK Qby QakW.
Lemma Ydgm {F}(s:state 64 F)size(ev:word 64):Ya s(strlit "out_size")size -> (size=n2w 0 \/eval s(Yk4 128)=Some(ValWord(n2w 0))) ->Yw0 s scratchStart(w2n ev).
Proof.
intros Size Empty;exists size;split;[exact Size|intros len Read;left].
destruct Empty as[->|E];[change(N.min 0(w2n len)=0);apply N.min_0_l|rewrite E in Read;injection Read as<-;apply N.min_0_r].
Qed.
Import QJv QaMe Qy7 Qrq QxF QmG QyS QqJ Qpj.
Import Qai.
End Q9W.
Module Q7a.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpw Qbt QbX Qrx QJ Qay Qcv QmG Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 Qag QZ QTn QyS QxF Qrq Qab Q9W Qpj.
Lemma Ydgn {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->eval s(Yk4 128)=Some(ValWord(n2w 0)) ->evaluate(YoJ,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Len Run.
destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(G&Keep).
destruct Fr as(FloorEv&Limit&_);change(w2n ev+280<=2965299200)in Limit.
assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;rewrite G;exact Ev|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite G;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;now rewrite G.
+intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Lo by lia;lia.
Qed.
Lemma Ydgo p:p=Yz4 \/p=Yue ->Yeh(effect_function YcH 1)(Yzh p)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Q7a.
Module QBr.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW Qaa Qaf.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a.
Definition YnM:prog 64:=Seq YUW YpL.
Definition Ydgp:=List.map strlit["incorporate_child_on_error";"credit_state_gas_refund";"min"].
Definition accounting_slots:list N:=[64;72;184;192].
Example accounting_footprint_check:forallb(YbNt(Ydx Ydgp)accounting_slots)Ydgp=true/\
forallb(preserves_key(strlit "ev")4)Ydgp=true/\
bound_frame_writes(Ydx Ydgp)accounting_slots YnM=true/\Ypt YnM=true.
Proof. vm_compute;auto. Qed.
Lemma Y7r {F}(s t:state 64 F)r key:code s=Yh ->evaluate(YnM,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run;refine(Yar key(Ydx Ydgp)_(YnM,s)C _ r t Run);vm_compute;reflexivity.
Qed.
Lemma YLS {F}(s t:state 64 F)ev r:code s=Yh ->YF s ev ->evaluate(YnM,s)=(r,t) ->forall a,(forall i,List.In i accounting_slots ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C E Run a Apart;destruct accounting_footprint_check as(Calls&Keys&Writes&Check).
assert(Sep:Ye0 YnM s a)by(exact(YbNs _ _ _ _ _ _ C E(Yy0 _ _ Keys)(YbNu _ _ Calls)Writes Apart)).
exact(Yg3 YnM s a C Sep(YnM,s)(reached_root _ _)Check r t Run).
Qed.
Theorem Ydgq {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YnM,s)=(r,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv&Limit&_) ((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YLS s t ev r(proj1 M)Ev Run)as Keep.
pose proof(Y7r s t r)as All;assert(Keys:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intro k;exact(All k(proj1 M)Run)).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YSu s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;apply Keys.
+intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
Qed.
Import Qy7 QqJ.
Lemma YpG {F} p q(s t:state 64 F)r:
@YDO F p ->code s=Yh ->evaluate(Seq p q,s)=(r,t) ->
(r=None \/exists x,r=Some(Exception(strlit "EvmErr")x)) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros Safe C Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[o|]u]eqn:P;[|eauto].
injection Run as<- <-;destruct Flow as[Bad|(exn& [= ->])];[discriminate|exfalso;exact(Safe s u exn C P)].
Qed.
Import Qai Q9W QQ3 QcW QiD Qab.
End QBr.
Module QakX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import Qpm QeA Qbb QakI Q6l QcX QjU Qv3 QaZ QaC Qat QaE QcS QCW QcT QgA QyL.
Lemma normal_bind_grades {F} name sh f es p(s t:state 64 F)k:evaluate(DecCall name sh f es p,s)=(None,t) ->source_work YI(DecCall name sh f es p)s=Some k ->exists vs b ls rt val z u i j,extra.OPT_MMAP(eval s)es=Some vs/\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
source_work YI b(set_locals ls(dec_clock s))=Some i/\
evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\
source_work YI p(set_var name val(set_locals(locals s)z))=Some j/\
k=YI(DecCall name sh f es p)+(i+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r as[| | | |val| |]|];try discriminate E.
destruct(_&&_)%bool;try discriminate E;destruct(evaluate(p,_))as[o u]eqn:P in E;injection E as ->End.
destruct(YaL YI b(set_locals ls(dec_clock s)))as(i&I).
destruct(YaL YI p(set_var name val(set_locals(locals s)z)))as(j&J).
rewrite I,J in W;injection W as<-;exists vs,b,ls,rt,val,z,u,i,j;repeat split;assumption.
Qed.
Import QmY.
Import QQ3.
Import QJv Qy7 QmG Qrq QxF QcW QeP QxO.
Lemma Ydgr {F} g p q(s:state 64 F)k m:eval s g=Some(ValWord(n2w 0)) ->source_work YI(If g p q)s=Some k ->source_work YI q s=Some m ->k=1+operand_steps g+m.
Proof.
intros G W M;rewrite Ya7 in W;cbn[work_layer]in W;rewrite G in W.
change(Yji(YI(If g p q))(work_layer YI(source_work YI)q s)=Some k)in W.
rewrite Ya7 in M;rewrite M in W;now injection W.
Qed.
End QakX.
Module QakY.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpw QbX Qrx QJ Qay Qcv Qac QNY QO7 Qce QdZ Qk9 Qfq QaF QbD Qdv QJE QVH QBF Q9t QUJ QoR Qhr QiD QcW Qaa Qaf Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QZ QTn QyS QxF Qrq Qab Q9W Qpj QbU QQo Qa2 Qbt Qag QmG QY Q7a.
Import QBr QCW Qat QaE QcS FrameIterationWork QakX Qmt Qom QmY Qmf.
Definition length_guard:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)):exp 64.
Lemma paid_early_exit {F} guard p no tail(s t:state 64 F)rv k:eval s guard=Some(ValWord(n2w 1)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->source_work YI(Seq(If guard p no)tail)s=Some k ->exists j,source_work YI p s=Some j/\k=1+(1+operand_steps guard+j).
Proof.
intros T Exit W.
assert(Pick:evaluate(If guard p no,s)=(Some(panSem.Return rv),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite T;exact Exit. }
rewrite Ya7 in W;cbn[work_layer]in W;rewrite Pick,T in W.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in W;cbn iota in W;rewrite<-Ya7 in W.
destruct(YaL YI p s)as(j&J);rewrite J in W;injection W as<-;exists j;auto.
Qed.
End QakY.
Module QTD.
Import alist.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW Q8b Qpj QeP QxO QakY Qy7 QyS Qmf QaDM QcJ QcX.
Lemma Ydgs {F}(s t:state 64 F)len:mapped s ->Ya s(strlit "n")len ->evaluate(Ydfr,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "n"))=Some(ValWord len))in N;rewrite N in Args.
destruct(eval s(Var Local(strlit "dst")))as[av|]in Args;try discriminate Args;destruct(eval s(Var Local(strlit "p")))as[src|]in Args;try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in*;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(YbhL en z dst len rv M);[| |exact Call]end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ydgt {F}(s t:state 64 F)len rv:mapped s ->Ya s(strlit "n")len ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(decide(len=n2w 0))as[->|NZ];[change(0<=heapEnd+31);lia|].
assert(Z:eval s Ydg0=Some(ValWord(n2w 0)))by(cbn[Ydg0 eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(evaluate(Seq(If Ydg0 YcMs panLang.Skip)Ydfv,s)=(Some(panSem.Return rv),t))in E.
apply(YaZ5 _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c&a&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(d&b&_&Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ydv Ydfw Ydfu entry b rv(fun a b v Run=>Yiq Ydfw eq_refl a b _ Run)Body)as(u&Grow&Tail).
destruct(Ydv Ydfr Ydft u b rv(Ymq Ydfr eq_refl)Tail)as(v&Copy&_).
apply(Ydgs u v len(YQ _ _ _ _ Grow M));[|exact Copy].
unfold Ya;rewrite(YlD(strlit "n")Ydfw eq_refl entry u None Grow Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Theorem Ydgu {F}(s t:state 64 F):mapped s ->evaluate(YoJ,s)=(None,t) ->exists len,eval s(Yk4 128)=Some(ValWord len) /\ w2n len<=heapEnd+31.
Proof.
intros M E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_&_).
change(extra.OPT_MMAP(eval s)[Yk4 120;Yk4 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Yk4 120))as[v|]in Args;try discriminate Args.
destruct(eval s(Yk4 128))as[x|]eqn:N;try discriminate Args.
destruct(Yg4 _ _ _ N)as(len& ->);injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exists len;split;[reflexivity|lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydgt en z len rv M eq_refl Run)end].
Qed.
End QTD.
Module QRG.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakK QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl QRV Qd6 QeA QaP Qas.
Definition Ydgv {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=exists hp old fresh warm dst cap,YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yj s ev 144=Word dst/\Yj s ev 216=Word cap/\ w2n dst+w2n cap<=w2n hp/\
Yin(Yh8 bs tx msg((old++fresh)++warm)) (YnF(w2n dst)(w2n cap)).
Theorem Ydgw {F}(s t:state 64 F)ev len cap bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Yet s bs pl rows n bo arr tx log builder msg fence first ->eval s(Yk4 128)=Some(ValWord len) ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(YoJ,s)=(None,t) ->Ydgv t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Floor&Roof&_)Ev Ix Len Cap Grow Fit Run.
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&Layout).
pose proof(proj1 Layout)as(H&Ah&Lim&_).
change(w2n Yz<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YdgB s t ev hp len cap(proj1 M)Ev H Lim Floor ltac:(lia)Len Cap Grow Fit Run)as(Keys&Bounds&Ptr&Count&Alloc&Words).
set(stop:=Y93 hp len)in*.
pose proof(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout))as Below.
exists stop,old,fresh,warm,hp,len;split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YdgO s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout);try assumption.
+unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+unfold stop,Y93,Yab;apply aligned_align.
+lia.
+now rewrite Keys,FLOOKUP_UPDATE.
+now rewrite Keys,FLOOKUP_UPDATE.
+intros a Live;specialize(Below a Live);apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by lia;lia].
- split;[exact Ptr|split;[exact Alloc|split;[lia|intros a Live[_ Hit];specialize(Below a Live);lia]]].
Qed.
Lemma YSQ {F}(s:state 64 F)ev i w:mapped s ->YH ev ->YF s ev ->List.In i[144;216] ->Yj s ev i=Word w ->eval s(Ya9(strlit "ev")i)=Some(ValWord w).
Proof. intros M Fr Ev I Mem;apply(YeI s ev i w Ev);[apply(Ycg s ev i M Fr);destruct I as[<-|[<-|[]]];reflexivity||lia|exact Mem]. Qed.
Theorem Ydgx {F}(s t:state 64 F)ev rec len cap bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya5 s ev rec ->Ydgv s ev bs pl rows n bo arr tx log builder msg fence first ->eval s(Yk4 128)=Some(ValWord len) ->Yj s ev 216=Word cap ->len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->evaluate(YoJ,s)=(None,t) ->Ya5 t ev rec/\ Ydgv t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev&Cur& (empty&Empty) &base&sp&capacity&fp&top&A&B&C&Height&Cap&BaseFloor&End&Top&Fp&Low&Ord&High)
(hp&old&fresh&warm&dst&saved&Layout&Dst&Size&Room&Disj)Len SC NZ Reuse Fit Run.
rewrite SC in Size;injection Size as<-.
pose proof(proj1 Layout)as(H&Al&Lim&_);pose proof Fr as(Floor&Roof&_).
change(w2n Yz<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaL YI YoJ s)as(k&W).
destruct(Ydg4 s t ev dst cap len k(proj1 M)Ev Len(YSQ s ev 216 cap M Fr Ev ltac:(cbn;auto)SC)
(YSQ s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Reuse Fit ltac:(lia)Run W)as(_&Keys&Count&Words).
assert(Cells:forall i,List.In i[8;16;232;144;216] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Words;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite ?Yq in*by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Cells 144 ltac:(cbn;tauto)),(Cells 216 ltac:(cbn;tauto));tauto].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YdgO s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption;try apply Keys.
+unfold Yo;rewrite Keys;exact H.
+lia.
+intros a Live;apply Words.
*specialize(Disj a Live);unfold YnF in Disj;lia.
*intro Eq;subst a;pose proof(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)_ Live)as Below.
rewrite Yq in Below by lia;lia.
Qed.
End QRG.
Module QakZ.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakK QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl.
Theorem Ydgy {F}(s t:state 64 F)ev rec len cap bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->eval s(Yk4 128)=Some(ValWord len) ->eval s(Ya9(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(YoJ,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Floor&Roof&Al) ((Ev&Cur& (empty&Empty) &base&sp&capacity&fp&top&A&B&C&Height&Cap&BaseFloor&End&Top&Fp&Low&Ord&High) &Ix)Len Size Grow Fit Run.
pose proof Ix as(((hp&old&fresh&warm&H&AH&Lim&_) &_) &_).
change(w2n Yz<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YdgB s t ev hp len cap(proj1 M)Ev H Lim Floor ltac:(lia)Len Size Grow Fit Run)as(Keys&Bounds&Ptr&Count&Alloc&Words).
set(stop:=Y93 hp len)in*.
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i In;apply Words;[right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys,FLOOKUP_UPDATE|split;[now rewrite Keys,FLOOKUP_UPDATE|split;[exists empty;now rewrite Keys,FLOOKUP_UPDATE|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys,!FLOOKUP_UPDATE;tauto.
- apply(YdgI s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop Ix).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
constructor;try assumption.
+unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+unfold stop,Y93,Yab;apply aligned_align.
+lia.
+now rewrite Keys,FLOOKUP_UPDATE.
+now rewrite Keys,FLOOKUP_UPDATE.
+intros a Below;apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by lia;lia].
Qed.
End QakZ.
Module Qaka.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakK QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl QRV Qd6 QeA QaP Qas QTD QRG QakZ Q7a QcX.
Definition Ydgz {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=forall len cap,eval s(Yk4 128)=Some(ValWord len) ->Yj s ev 216=Word cap ->len<>n2w 0 ->w2n len<=w2n cap ->Ydgv s ev bs pl rows n bo arr tx log builder msg fence first.
Theorem Ydh0 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Ydgz s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoJ,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first/\
(eval s(Yk4 128)<>Some(ValWord(n2w 0)) ->Ydgv t ev bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros M Fr I Ready Run;destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ];[split;[exact(Ydgn s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Run)|tauto]|].
destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YSQ s ev 216 cap M Fr(proj1(proj1 I))ltac:(cbn;auto)Capacity)as Cap.
pose proof(Ready _ _ Len Capacity NZ)as Reuse.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
- split;[exact(Ydgy s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Cap Grow Fit Run)|intro;exact(Ydgw s t ev len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1(proj1 I)) (proj2 I)Len Cap Grow Fit Run)].
- specialize(Reuse Within).
destruct(Ydgx s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1 I)Reuse Len Capacity NZ Within Fit Run)as(Stack&Own).
split;[split;[exact Stack|destruct Own as(hp&old&fresh&warm&dst&cap' &Layout&_);exact(proj2 Layout)]|auto].
Qed.
End Qaka.
Module Qakb.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QiY QaiM Qae6 QYT.
Fixpoint returning_suffix(p:prog 64):prog 64:=match p with|Seq a(panLang.Return _ as b)=>Seq a b|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_suffix q|_=>p end.
Fixpoint returning_prefix(p:prog 64):bool:=match p with|Seq _(panLang.Return _)=>true|Seq a q=>falls_through a&&returning_prefix q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_prefix q|_=>true end.
End Qakb.
Module Qakc.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa67 QbD QnO Qgp QYC Qa2 Qa68 QcZ.
Import Qae7 QbK QYT ProtectedGlobal Qby Qau.
Import Parameters.
Import Qakb Qaka.
Import QqU Qeg Qgx.
Lemma Ydh1 {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yj s ev 216=Word(n2w 0) ->Ydgz s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Zero len cap _ Cap NZ Le;rewrite Zero in Cap;injection Cap as<-;change(w2n len<=0)in Le;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia. Qed.
End Qakc.
Module QQ4.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakK QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl QRV Qd6 QeA QaP Qas QTD QRG QakZ Q7a QcX Qmt Qaka Qakb Qakc QJ QaC Qdr QTn.
Definition Yyj {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=Yj s ev 216=Word(n2w 0) \/Ydgv s ev bs pl rows n bo arr tx log builder msg fence first.
Lemma Ydh2 {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->Ydgz s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Z|O];[now apply Ydh1|intros len cap N C NZ Fit;exact O]. Qed.
Lemma Ydh3 {F}(s t:state 64 F)ev rv:YF s ev ->Ya s(strlit "n")(n2w 0) ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Yj t ev 216=Word(n2w 0).
Proof.
intros Ev N E.
lazymatch type of E with evaluate(?p,s)=_=>let code:=eval cbn[Yi guestFn_set_retdata body]in p in change(evaluate(code,s)=(Some(panSem.Return rv),t))in E end.
destruct(Y5B s t _ YcMs _ rv eq_refl E)as(w&Test&Path);rewrite(YbIQ _ _ _ _ N Test)in Path.
change(evaluate(YcMs,s)=(Some(panSem.Return rv),t))in Path;rewrite clear_return_shape in Path.
destruct(YcO _ _ _ _ _ _ Path)as(u&U&R);destruct(YcO _ _ _ _ _ _ R)as(v&V&Last).
destruct(YcO _ _ _ _ _ _ Last)as(z&Z&End);apply Ypj in End;subst t.
destruct(Ybl _ _ _ _ U)as(_&Gu);destruct(Ybl _ _ _ _ V)as(_&Gv).
assert(Ev':YF v ev)by(unfold YF;rewrite Gv,Gu;exact Ev).
destruct(YbK v z _(panLang.Const(n2w 0))_(n2w 0)(YdC _ _ ev 216 Ev')eq_refl Z)as(_&Cell&_);exact Cell.
Qed.
Lemma Ydh4 {F}(s t:state 64 F)ev:code s=Yh ->YF s ev ->eval s(Yk4 128)=Some(ValWord(n2w 0)) ->evaluate(YoJ,s)=(None,t) ->Yj t ev 216=Word(n2w 0).
Proof.
intros C Ev N E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Yk4 120;Yk4 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(Yk4 120))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydh3 en z ev rv Ev eq_refl Run)end.
Qed.
Theorem Ydh5 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoJ,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first/\Yyj t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ix V E;destruct(Ydh0 s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(Ydh2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)E)as(It&Own).
split;[exact It|destruct(classic(eval s(Yk4 128)=Some(ValWord(n2w 0))))as[Zero|NZ];[left;exact(Ydh4 _ _ ev(proj1 M)(proj1(proj1 Ix))Zero E)|right;exact(Own NZ)]].
Qed.
End QQ4.
Module QIe.
Import Base Classical.
Import words.
Import panSem.
Import QaP Qby.
Open Scope N_scope.
Definition suspended_output_cells(parent rec:word 64):footprint:=fun a=>
(exists i,List.In i[32;216] /\a=(parent+n2w i)%w) \/ (exists i,List.In i[48;72;80] /\a=(rec+n2w i)%w).
Definition suspended_output(parent rec:word 64):heap_assertion.
Proof.
refine {|cells:=suspended_output_cells parent rec;holds:=fun m=>m(parent+n2w 216)%w=Word(n2w 0) /\w2n(Yaa m rec 48)<=w2n parent/\
(Yaa m rec 80=n2w 0 \/w2n(Yaa m rec 72)+w2n(Yaa m rec 80)<=w2n(Yaa m parent 32))|}.
intros m n Same H.
assert(P:forall i,List.In i[32;216] ->n(parent+n2w i)%w=m(parent+n2w i)%w)by(intros i I;apply Same;left;exists i;auto).
assert(R:forall i,List.In i[48;72;80] ->n(rec+n2w i)%w=m(rec+n2w i)%w)by(intros i I;apply Same;right;exists i;auto).
unfold Yaa in*;rewrite !P,!R by(cbn;auto);exact H.
Defined.
End QIe.
Module Qxb.
Import Base Classical.
Import words.
Import panSem.
Import QaP QBs QmH Qd2 QZ Qap QQ4.
Open Scope N_scope.
Import QIe.
Definition suspended_output_cells:=QIe.suspended_output_cells.
Definition suspended_output:=QIe.suspended_output.
Lemma Ydh6 {F}(s:state 64 F)parent rec bs pl rows n bo arr tx log builder msg fence first:holds(suspended_output parent rec)(memory s) ->Yyj s parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Zero _];left;exact Zero. Qed.
Lemma Ydh7 child parent rec:YH parent ->YH child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->forall addr,cells(suspended_output parent rec)addr ->YeF child rec addr.
Proof.
intros(_&End&_) (_&Endc&_)Gap Above addr[(i&In& ->)|(i&In& ->)].
- change(w2n parent+280<=2965299200)in End;assert(Small:i<280)by(destruct In as[<-|[<-|[]]];lia).
assert(High:w2n child+280<=w2n(parent+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[intros j J;apply YdFG;[exact High|repeat destruct J as[<-|J];try contradiction;lia]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq rec 32)in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(YcMU child rec rec i Gap).
+change(w2n child+280<=2965299200)in Endc;change(dimword 64)with 18446744073709551616;lia.
+now left.
+destruct In as[<-|[<-|[<-|[]]]];lia.
+destruct In as[<-|[<-|[<-|[]]]];lia.
Qed.
Theorem Ydh8 {F}(s t:state 64 F)child parent rec:YH parent ->YH child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall addr,YeF child rec addr ->memory t addr=memory s addr) ->holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
intros P C Gap Above Keep;apply holds_local;intros a Own;apply Keep;exact(Ydh7 child parent rec P C Gap Above a Own).
Qed.
End Qxb.
Module Qqn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV Qkz QkM QY Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qx9 QW2 QcZ QdH Qau Qk5 QZ Qah Qgk QV5 QIT QGE QBq QpL QPz QJw QaG QaL Qbl QcY QdZ Qxb Qo1.
Definition Yuw {F}(s:state 64 F) (child rec:word 64):=exists base cap top,Yj s child 8=panSem.Word base/\Yj s child 232=panSem.Word cap/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\w2n top<=w2n rec/\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Lemma Ydh9 {F}(x y:state 64 F)child rec:Yy y=Yy x ->Yuw x child rec ->Yuw y child rec.
Proof. intros Eq(base&cap&top&B&C&T&G);exists base,cap,top;unfold Yj in*;rewrite(f_equal fst Eq:memory y=memory x),(f_equal snd Eq:globals y=globals x);auto. Qed.
Theorem YdhA {F}(s t:state 64 F)parent kind msg fp sp len ret:mapped s ->Ybh s ->YF s parent ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yuw t child rec.
Proof.
intros M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run.
destruct(YbV3 s t parent kind msg fp sp len ret M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run)as(child&rec&base& -> &Active&Rc& (f&top&Fptr&T&Order&Bound) &Below&Bank&End&Ptr&Height&Cap).
exists child,rec;split;[reflexivity|split;[exact Rc|exists base,(n2w 32),top;auto 7]].
Qed.
Lemma YdhB {F}(s t:state 64 F)ev base sp cap fp top rv:mapped s ->YH ev ->YF s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word cap.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUU YbUV,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(YbUf y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YbUT y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(YbUX y v sp _(proj1 K)ltac:(lia)Body))as(Gl&New&Capacity&Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in*;rewrite Mem,Globals,Gl;auto.
Qed.
End Qqn.
Module QMs.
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
Import QaEu.
Import Qjx Qi0 QaMv Qabw QUh QiV.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QgP QJm QcZ Qab QNd QhO QQB QaA8 QjO Qax Qbj QaO Qbw Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QSV QAl QPW QaYU QacL Qg2 Qcf Qaa Qae Qbf Qad QAI QaA Qbg Qw3 QbC QaF Qe9 QaL QVF Qap QCb Qe2 QZ Qgp QgE Qo1 Qce Qcx QiW Qkl Qqn.
Theorem YdhC input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ya5 s child rec/\Yuw s child rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9G start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwt start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQI op)by(exists fp,sp;auto 7).
destruct(YbQJ op z ret(YP _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(Yez input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YGE op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybp op msg 120)Run)as Len.
pose proof(YG7 op z _ Mo Arena Run Logic.I)as Az.
destruct(YT0 op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybp op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&_);rewrite Ret in Ret';injection Ret' as<-.
destruct(YdhA op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybp op msg 120)Len Run)as(c' &r' &Ret2&Cur2&Bank);rewrite Ret in Ret2;injection Ret2 as<-;rewrite C in Cur2;injection Cur2 as<-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|apply(Ydh9 z s c rec);[exact(f_equal(@Yy _)End)|exact Bank]].
change(Ya5(Yl s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(Ybh z);unfold Ybh in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es.
Qed.
Theorem YdhD input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ya5 s child rec.
Proof.
intros D start U P At Time;destruct(YdhC input ctxt s0 k lower s D U P At Time)as(ev&rec&Fr&Lo&Gap&Stack&Bank);exists ev,rec;auto.
Qed.
End QMs.
Module Qakd.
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
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF QKN Qjz QhF Qb5 QFY Quw Qby QBc Qcc QacB QWJ Qc9 QacI Qcx.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qjz Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF Qace QaiU.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Import QaiV Qak5 Qak6 Qyh Qfq Qak7 QakA QakC QakH Qa8 QjM QMs.
Theorem YdhE input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->YfZ s msg bs ->YcW s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Ydf s child msg ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->exists raised finish,YBS raised s finish t(ValWord child) /\(if raised then Ybj s child 64<3000 else(forall operand,Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->Yj finish child 112=Word msg/\Yj finish msg 136=Word(n2w 0) /\(Yj finish msg 168=Word(n2w 1) \/(Yj finish msg 104=Word operand/\memory finish operand=memory s operand))) /\(forall rec,YpN s child rec ->YpN finish child rec) /\exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybj finish child 64+fee=Ybj s child 64/\Yj finish child 192=Yj s child 192).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yd9Z s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit)].
{ exists false,s;split;[exact Skip|split].
{ intros operand _ Code;destruct Inputs as(ptr&_&_&_&_&_&Flag&_);exact(conj Link(conj Flag(or_intror(conj Code eq_refl)))). }
split;[auto|];exists 0;split;[now left|split;[lia|reflexivity]]. }
exists raised,finish;split;[exact Exit|].
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg1 depth msg te)by(unfold Yg1,Yj in*;now rewrite Mem).
assert(Args:YfZ depth msg bs)by(unfold YfZ,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YCg s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPE raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfZ dispatch msg bs)by(change(YfZ(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcW dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydf dispatch child msg).
{ change(Ydf(Yl dispatch)child msg);rewrite Frame;change(Ydf depth child msg);unfold Ydf,Yj in*;now rewrite Mem,Gl. }
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Me);apply(Ycg dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaO _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->Yge dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At))as From.
assert(Orders:forall j,List.In j[64;192] ->Yge dispatch(child+n2w j)%w).
{ intros j J;apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
destruct J as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ydfq input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord 168(or_introl eq_refl))Orders Eval)as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(Out:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
destruct raised.
{ change(Ybj dispatch child 64<3000)in Result;unfold Ybj,Yj in*;now rewrite<-In. }
destruct Result as(fee&C&Paid&Spill).
split.
{ intros operand Target Code.
assert(O:Yge dispatch(child+n2w 112)%w).
{ apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Gas:Yj dispatch msg 104=Word operand)by(unfold Yj;rewrite In;exact Code).
destruct(Yd9t input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Fg&Addr).
pose proof(Ydbe input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval Target Gas)as Val.
destruct InputsE as(ptr&_&_&_&_&_&Fl&_).
unfold Yj in*;rewrite Out;split;[exact Lk|split;[now rewrite Fg|]].
destruct Addr as[Dis|A];[now left|];destruct Val as[Dis|V];[now left|right;rewrite A,Gas,V,In;auto]. }
split.
{ intros rec(Es&Cr&Tag).
assert(Pr:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root Prep).
destruct(YdhD input ctxt s0 k lower s D U' P' Pr ltac:(lia))as(ch&rc&_&Low&Gap&Stack).
destruct Stack as(Ec&Cc&_);unfold YF in*;rewrite Es in Ec;injection Ec as<-;rewrite Cr in Cc;injection Cc as<-.
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;rewrite Yq by(pose proof(w2n_lt child);lia);reflexivity).
assert(O:Yge dispatch y)by(exact(Ydfc start s depth dispatch lower child rec y M0(Yae _ _ _ D)U' P' Pr ltac:(lia)Layout Visit Eq At Cr ltac:(lia))).
pose proof(Ydfh input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))ltac:(lia)O Eval)as Held.
split;[rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun),Gl;exact Es|split].
- rewrite(YbI _ _(@YmU _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)PrepRun),Gl;exact Cr.
- unfold Yj;change(memory finish y=Word(n2w 0));rewrite Out,Held,In;exact Tag. }
exists fee;split;[exact C|split];unfold Ybj,Yj in*;now rewrite Out,<-In.
Qed.
End Qakd.
Module Qake.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qak QY Qa8 QjM Qjc.
Open Scope N_scope.
Lemma YdhF {F}(s:state 64 F)child rec:YpN s child rec ->Yzn 1 s=Some(Ybj s child 64+Ybj s child 192+1+Ygh s child rec).
Proof.
intros(E&C&K);assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
unfold Yzn,YcBX;rewrite E,C;cbn[ValWord];rewrite(YcBZ _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];rewrite YcBd;cbn[Ygt List.fold_right];unfold YG0;cbn;now rewrite N.add_0_r.
Qed.
Lemma YdhG {F}(s t:state 64 F)child rec initial fee:YpN t child rec ->Yj s child 64=panSem.Word(n2w initial) ->initial<dimword 64 ->Yj s child 192=panSem.Word(n2w 0) ->Ybj t child 64+fee=Ybj s child 64 ->Yj t child 192=Yj s child 192 ->exists value,Yzn 1 t=Some value/\initial+1<=value+fee<=initial+2.
Proof.
intros Root R Fit S Paid Spill;pose proof(YdhF t child rec Root)as Pot;rewrite Pot;eexists;split;[reflexivity|].
unfold Ybj in*;rewrite R,w2n_n2w,N.mod_small in Paid by exact Fit;rewrite Spill,S;change(w2n(n2w 0:word 64))with 0.
unfold Ygh;destruct(_&&_)%bool;lia.
Qed.
End Qake.
Module Qakf.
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
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Qa6 Qky QaiK QaiO QaiN QjM Qjc QNd QVO Qakd Qf9 Qa8 Qake QD9.
Definition YdhH {F}(sys last:state 64 F)frame msg:=exists post target,reached(Yi guestFn_process_unchecked_system_transaction)sys prepared post/\evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) /\
Ya sys(strlit "target")target/\w2n target<scratchStart/\w2n msg+176<=scratchStart/\Yj post frame 112=Word msg/\Yj post msg 136=Word(n2w 0) /\
(Yj post msg 168=Word(n2w 1) \/(Yj post msg 104=Word target/\memory post target=memory sys target)).
Theorem YdhI input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists after last frame msg rec gas,reached(Yi guestFn_process_unchecked_system_transaction)sys preparation after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yj after frame 112=Word msg/\YpN after frame rec/\YdbQ after frame/\Yj after frame 64=Word(n2w 30000000) /\
Yj after frame 192=Word(n2w 0) /\Yzn 1 after=Some gas/\30000001<=gas<=30000002/\
exists finish fee value,YBS false after finish last(ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\YpN finish frame rec/\Yzn 1 finish=Some value/\30000001<=value+fee<=30000002/\spendable finish frame+fee=30000000/\(forall post,reached(Yi guestFn_process_unchecked_system_transaction)sys prepared post ->YpN post frame rec/\spendable post frame+fee=30000000) /\YdhH sys last frame msg.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdbM input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&target&Paid&Target&Operand&Code&Low&High&Site&Body&Name&Empty&Order&G& (fence&first&Warm) &Inputs&I&Out&Frame&_).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(YaO _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd8Y input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn(Yn _ _ _ _ _ _ At Site)Name Empty G Body ltac:(lia))as(after&last&Tail&Exec&Ch&Layout&Packet&Link&Env&Active&h&Prefix&Handle).
assert(Room:w2n msg+176<=w2n h)by(exact(YOU en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
pose proof(YCg en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as Wa.
pose proof(Y0H en after msg bs h h Inputs Prefix Room)as ArgsA.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
assert(PaidA:Yj after msg 40=Word(n2w 30000000)).
{ unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
pose proof(Yn _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(Yi guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YaO _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(YdbR input ctxt s0 k after frame lower D Un Pn(Yn _ _ _ _ _ _ At Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))as(m&rec&g&Fund&Msg&Root&Zero&Left&Spill&Iff&value&Pot&Rate).
rewrite Link in Msg;injection Msg as<-;change(Yj after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as<-.
exists after,last,frame,msg,rec,value;split;[exact Prep|split;[exact Exec|split;[exact Link|split;[exact Root|split;[apply(proj1 Iff);vm_compute;discriminate|]]]]].
split;[exact Left|split;[exact Spill|split;[exact Pot|split;[exact Rate|]]]].
destruct(YdhE input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut)Layout Link Env ArgsA Wa(proj1 Order)(proj2 Order)(Handle fence first Warm)Exec)as(raised&finish&Exit&Normal).
destruct raised.
{ change(Ybj after frame 64<3000)in Normal;unfold Ybj in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup&Preserved&fee&F&Pay&S).
pose proof(Preserved rec Root)as Rt.
destruct(YdhG after finish frame rec 30000000 fee Rt Left ltac:(change(30000000<18446744073709551616);lia)Spill Pay S)as(v&Pval&Total).
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold Ybj in*;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
exists finish,fee,v;split;[exact Exit|split;[exact F|split;[exact Rt|split;[exact Pval|split;[exact Total|split;[exact Balance|]]]]]].
destruct Exit as(u&Path&Same&Up).
split.
{ intros post Visit;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(u=post)by(exact(YdbV sys u post(YP _ _(proj1 M)_ _ At) (Yn _ _ _ _ _ _ Child Path)Visit));subst u.
split;[exact(YbPi finish post frame rec Same Rt)|].
unfold spendable,Ybj,Yj;rewrite(f_equal fst Same:memory post=memory finish);exact Balance. }
destruct(Startup target Target ltac:(unfold Yj;rewrite Keep;[exact Code|rewrite Yq;pose proof(w2n_lt h);lia]))as(Lm&Flg&Miss).
assert(Heap:w2n bs<=w2n h). { pose proof G as(h0&old&fresh&Ptr&_&_&Fit&FitTx&_);unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;lia. }
exists u,target;split;[exact(Yn _ _ _ _ _ _ Child Path)|split;[exact Up|split;[exact Target|split;[pose proof Warm as(hh&_o&_f&_w&Hw&_&Bound&_);unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;change(w2n h<=scratchStart)in Bound;lia|split;[exact(proj1 Empty)|]]]]].
assert(Mu:memory u=memory finish)by exact(f_equal fst Same).
unfold Yj in*;rewrite Mu;split;[exact Lm|split;[exact Flg|]].
destruct Miss as[Dis|(Addr&Word)];[now left|right;split;[exact Addr|rewrite Word,Keep;[exact Operand|lia]]].
Qed.
End Qakf.
Module Qakg.
Import QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi Qa6 Qky Q4v Q8u Qakf QaiO QaiN QjM Qjc QD9 Qf9.
Theorem YdhJ input ctxt s0 k sys end_ rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->lower<=clock end_ ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first after last frame msg rec gas,reached QG.entry_call start YaV b/\reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\
(first=sys \/Y2L YkW b YoZ first sys) /\Yl first=Yl b/\(exists fin ret,evaluate(Yi guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin) /\
reached(Yi guestFn_process_unchecked_system_transaction)first preparation after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yj after frame 112=Word msg/\YpN after frame rec/\YdbQ after frame/\Yj after frame 64=Word(n2w 30000000) /\
Yj after frame 192=Word(n2w 0) /\Yzn 1 after=Some gas/\30000001<=gas<=30000002/\
exists finish fee value,YBS false after finish last(ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\YpN finish frame rec/\Yzn 1 finish=Some value/\30000001<=value+fee<=30000002/\spendable finish frame+fee=30000000/\(forall post,reached(Yi guestFn_process_unchecked_system_transaction)first prepared post ->YpN post frame rec/\spendable post frame+fee=30000000) /\YdhH first last frame msg.
Proof.
intros D start Root R Cut U P.
pose proof(evaluate_clock _ _ _ _ R)as Time.
destruct(Yd80 input ctxt s0 k sys lower D Root ltac:(lia)U P)as(b&first&bo&arr&pl&rows&n&bs&At&First&Frame&Phase&Journal&Input&KeyLo&Group).
assert(Returned:exists fin ret,evaluate(Yi guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin).
{ destruct Phase as[->|(ret&fin&tail&Run&_&Eq&_&Site)];[exists end_,rv;auto|].
exists fin,ret;split;[exact Run|pose proof(YaE _ _ _ _ Site);lia]. }
destruct Returned as(fin&ret&Run&Past).
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
destruct(YdhI input ctxt s0 k first fin lower bs pl rows n bo arr ret D(Yn _ _ _ _ _ _ At First)U P Past Run ltac:(lia)B Group Floor KeyLo)as(after&last&frame&msg&rec&gas&Fields).
exists b,first,after,last,frame,msg,rec,gas;split;[exact At|split;[exact First|split;[exact Phase|split;[exact Frame|split;[exists fin,ret;auto|exact Fields]]]]].
Qed.
End Qakg.
Module Qakh.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM Q0w QNd QbY Qw3 Qai Qc8 Qgx Qeg Qake QgE Qcf Qb4 QaN QaB Qap QZ Qbl Qa8 Qf9 Qjc.
Theorem YdhK {F}(post launch en mid head:state 64 F)ev rec ret fee budget:mapped post ->Ybh launch ->mapped launch ->YH ev ->w2n rec+104<=w2n ev ->YpN post ev rec ->spendable post ev+fee=budget ->caller_path(YkG "frame_start")Yce launch prepared post ->YjR launch ev ->Yl en=Yl launch ->evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->Yl head=Yl mid ->YpN head ev rec/\spendable head ev+fee<=budget/\
exists n,Yzn 1 head=Some n/\n+fee<=budget+2.
Proof.
intros M Empty Ml Fr Gap Root Balance Path Q Entry Run Finish.
destruct Root as(Ev&Cur&Tag);destruct(YfJ _ _ _ _ _ Path)as(z&Prefix&Data).
destruct(YUq _ _ _(proj1 M)Cur Prefix)as(Gl&Keep).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Le:Yy launch=Yy z)by exact(eq_sym Data).
assert(G:globals launch=globals post)by(exact(eq_trans(f_equal snd Le)Gl)).
assert(Mem:forall a,a<>(rec+n2w 24)%w ->memory launch a=memory post a)by(intros a H;rewrite(f_equal fst Le:memory launch=memory z);exact(Keep a H)).
assert(RootL:YpN launch ev rec).
{ unfold YpN;rewrite G;split;[exact Ev|split;[exact Cur|unfold Yj;rewrite Mem;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]]]. }
assert(Cap:spendable launch ev=spendable post ev).
{ unfold spendable,Ybj,Yj;rewrite !Mem;try reflexivity;intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Initial:Qq5.root_credit launch ev rec(budget-fee)).
{ destruct RootL as(E&C&T);split;[exact(conj E(conj C(spill_root launch ev rec T)))|lia]. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ml).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Entry;exact Empty).
assert(Geo:Yjo ev rec[])by(split;[exact Fr|split;[exact Gap|intros f H;inversion H]]).
assert(Credit:Qq5.root_credit mid ev rec(budget-fee)).
{ refine(Yb69 en mid ev rec ret _ Me Em Geo _ Run).
intros x z0 r Frame Done Body.
apply(YyX launch z0 ev rec _);[|exact Initial].
apply(YdAF launch x z0 ev r Ml(proj1 RootL)Q(eq_trans Frame Entry));[intros ->;exact Done|exact Body]. }
destruct(YyX mid head ev rec _(f_equal(@Yy F)Finish)Credit)as((Eh&Ch&Chain) &Bound).
inversion Chain;subst;try match goal with H:spill_chain _ _ _[] |- _=>inversion H end.
assert(Single:YpN head ev rec)by(repeat split;assumption).
split;[exact Single|split;[lia|]].
rewrite(YdhF head ev rec Single);eexists;split;[reflexivity|].
unfold spendable in*;unfold Ygh;destruct(_&&_)%bool;lia.
Qed.
Theorem YdhL {F}(post launch en mid head:state 64 F)ev rec ret fee:mapped post ->Ybh launch ->mapped launch ->YH ev ->w2n rec+104<=w2n ev ->YpN post ev rec ->spendable post ev+fee=30000000 ->caller_path(YkG "frame_start")Yce launch prepared post ->YjR launch ev ->Yl en=Yl launch ->evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->Yl head=Yl mid ->YpN head ev rec/\spendable head ev+fee<=30000000/\
exists n,Yzn 1 head=Some n/\n+fee<=30000002.
Proof. exact(YdhK post launch en mid head ev rec ret fee 30000000). Qed.
End Qakh.
Module Qaki.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM Q0w QNd QbY Qw3 Qai Qc8 Qgx Qeg Qake QgE Qcf Qb4 QaN QaB Qap QZ Qbl Qa8 Qf9 Qjc Q8u.
Import Parameters.
Lemma YdhM {F}(post launch:state 64 F)child rec msg target:code post=Yh ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->caller_path(YkG "frame_start")Yce launch prepared post ->Yj post child 112=panSem.Word msg ->Yj post msg 136=panSem.Word(n2w 0) ->
(Yj post msg 168=panSem.Word(n2w 1) \/Yj post msg 104=panSem.Word target) ->
(memory launch target=memory post target ->YQ0 launch target) ->YjR launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices Test.
destruct(YfJ _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YUq _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yj launch msg i=Yj post msg i).
{ intros i I;unfold Yj;apply Heap;rewrite Yq by lia;lia. }
assert(L:Yj launch child 112=panSem.Word msg).
{ unfold Yj;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia]. }
destruct Choices as[Dis|Code].
- destruct(Yj launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qaki.
Module QZ1.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP.
Lemma YdhN {F} outside mark p(sys s t:state 64 F):forallb(YaG mark outside)(functions guestAst)=true ->forallb(YaG(fun q=>negb(separated mark outside q))(outside_names YCB))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside q))(outside_names YCB)(Yi guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yh ->reached(Yi guestFn_process_unchecked_system_transaction)sys p s ->reached(Yi guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yi guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside q)) (outside_names YCB)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdbA mark outside Closed root sys p s(YTU mark outside Closed root sys p s C Safe A Live)Hit C p t(YTU mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Definition driver_mark(p:prog 64):=match p with Dec k One(panLang.Const _) (Seq(While _(Dec d One _(Seq(If _ _ _)_)))_) =>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")|_=>false end.
Definition outside_driver:=outside_names(map strlit["run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YCB).
Example driver_unique_tables:forallb(YaG driver_mark outside_driver)(functions guestAst)=true/\
forallb(YaG(fun q=>negb(separated driver_mark outside_driver q))(outside_names YCB))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YCB)(Yi guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YXh {F}(sys s t:state 64 F):code sys=Yh ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_run_frames)s ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_run_frames)t ->s=t.
Proof. destruct driver_unique_tables as(A&B&C);exact(YdhN outside_driver driver_mark(Yi guestFn_run_frames)sys s t A B C eq_refl). Qed.
End QZ1.
Module Qakj.
Import QB1 QaF QbD Qeg QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi Qa6 Qky Q8u Qakf QaiO QaiN QD9 Qakg Qakh Qaki Qiz Qb4 Qcf QgE Qbm QbG QYU Q4v Qf9 Qjc QqB QjM Qap Qbp.
Theorem YdhO input ctxt s0 k sys end_ rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->lower<=clock end_ ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first head done_ ret frame rec fee n,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\(first=sys \/clock sys<clock first) /\reached(Yi guestFn_process_unchecked_system_transaction)first driver head/\
evaluate(driver,head)=(Some(panSem.Return ret),done_) /\YpN head frame rec/\(fee=0 \/fee=100 \/fee=3000) /\
spendable head frame+fee<=30000000/\Yzn 1 head=Some n/\n+fee<=30000002/\Yayv head.
Proof.
intros D start Sys Run Cut U P.
destruct(YdhJ input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)as(b&first&after&last&frame&msg&rec&gas&At&First&Phase&Frame& (fin&rv0&Exec&Time) &Prep&Child&_&_&_&_&_&_&_&finish&fee&value&_&Fee&_&_&_&_&Paid&post&target&Post&Up&Target&Ptr&MsgFit&Link&Flag&Choice).
pose proof(Yn _ _ _ _ _ _ At First)as System;pose proof(Yn _ _ _ _ _ _ System Post)as Rp.
destruct(Paid post Post)as(Root&Balance).
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Up)as(launch&launch_exit&Path&Go&_&End).
pose proof(Yn _ _ _ _ _ _ Rp Go)as Ru.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Ru)as Ms.
destruct(YfJ _ _ _ _ _ Path)as(z&Prefix&Data).
destruct(YUq _ _ _(proj1 Mp)(proj1(proj2 Root))Prefix)as(G&_).
assert(Gl:globals launch=globals post)by(exact(eq_trans(eq_sym(f_equal snd Data))G)).
assert(Ev:YF launch frame)by(unfold YF;rewrite Gl;exact(proj1 Root)).
assert(Cur:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gl;exact(proj1(proj2 Root))).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args q ls sh Pair R Here Enter T Aren;exact(U p a f args q ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R T;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Post Go))as Tu;rewrite Exec,End in Tu;cbn[snd]in Tu.
destruct(YWD input ctxt s0 k lower launch frame D U' P' Ru ltac:(pose proof(evaluate_clock _ _ _ _ End);lia)Ev)as(rc&Fr&Cr&Low&Gap).
rewrite Cur in Cr;injection Cr as<-.
assert(Room:w2n frame+280<=dimword 64)by(pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Q:YjR launch frame).
{ destruct Choice as[Disabled|(Address&Kept)].
- destruct(YfJ _ _ _ _ _ Path)as(u&Step&EndU);destruct(YUq _ _ _(proj1 Mp)(proj1(proj2 Root))Step)as(_&Keep).
assert(L:forall i,i<=168 ->Yj launch msg i=Yj post msg i).
{ intros i I;unfold Yj;rewrite<- (f_equal fst EndU:memory u=memory launch);apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
assert(Cell:Yj launch frame 112=Word msg).
{ unfold Yj;rewrite<- (f_equal fst EndU:memory u=memory launch),Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia]. }
destruct(Yj launch msg 104)as[w]eqn:A;exists msg,w;split;[exact Cell|split;[rewrite L by lia;exact Flag|split;[exact A|right;right;rewrite L by lia;exact Disabled]]].
- apply(YdhM post launch frame rec msg target(proj1 Mp)(proj1(proj2 Root))Low Gap Room MsgFit Ptr Path Link Flag(or_intror Address)).
intros Same;apply(YdbD input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia)U P Yce launch Ru);now rewrite Same,Kept. }
destruct(YaD start_call YuM launch launch_exit _ eq_refl End)as(next&Call&Tail).
destruct(Yc5 launch next None _ _ Call)as(p&ls&sh&startup_ret&mid&Ent&Body&FrameEnd&_).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock launch))in*.
assert(Ren:reached Yce launch(Yi guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Yce launch YuM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next launch_exit _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc5 next back None _ _ Drive)as(q&ds&rt&out&driver_end&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yh(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce launch driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(Yez input ctxt s0 k _ _ launch(strlit "evm_empty")D Ru ltac:(cbn;auto))as Empty.
destruct(YdhL post launch en mid head frame rec _ fee Mp Empty Ms Fr Gap Root Balance Path Q eq_refl Body FrameEnd)as(Rh&Budget&n&Pot&Max).
assert(Order:first=sys \/clock sys<clock first).
{ destruct Phase as[Eq|(r0&f0&t0&Run0&_&T0&_&Later)];[now left|right].
pose proof(YaE _ _ _ _ Later)as C0.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Post Go)Rhead))as C1.
change(evaluate(Yi guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return r0),f0))in Run0;rewrite Run0,Dr in C1;cbn[snd]in C1.
pose proof(evaluate_clock _ _ _ _ Dr)as C2.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Post Go)Step))as C3.
destruct Enter as(_&_&_&Nz);assert(Ch:clock head=clock next-1)by reflexivity;lia. }
exists b,first,head,driver_end,out,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Post Go)Rhead)|split;[exact Dr|split;[exact Rh|split;[exact Fee|split;[exact Budget|split;[exact Pot|split;[exact Max|]]]]]]]]]].
destruct Rh as(Eh&Ch&Kind);exists frame,rec;split;[exact Eh|split;[exact Ch|split;[exact Kind|unfold spendable in Budget;lia]]].
Qed.
Import QZ1.
Theorem YdhP input ctxt s0 k sys end_ rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->lower<=clock end_ ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first frame rec fee n,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\ (first=sys \/clock sys<clock first) /\ (fee=0 \/fee=100 \/fee=3000) /\
(exists head,reached(Yi guestFn_process_unchecked_system_transaction)first driver head) /\
forall h,reached(Yi guestFn_process_unchecked_system_transaction)first driver h ->YpN h frame rec/\ spendable h frame+fee<=30000000/\Yzn 1 h=Some n/\n+fee<=30000002/\Yayv h.
Proof.
intros D start Sys Run Cut U P.
destruct(YdhO input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)as(b&first&head&done_&ret&frame&rec&fee&n&At&First&Order&Head&Dr&Root&Fee&Paid&Pot&Max&Fund).
exists b,first,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact Fee|split;[now exists head|]]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At First))as Mf.
intros h H;rewrite(YXh first h head(proj1 Mf)H Head);exact(conj Root(conj Paid(conj Pot(conj Max Fund)))).
Qed.
End Qakj.
Module QVP.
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
Import QbG QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import Qh4 Qakj QJ Qai QbE Qjc Qct Qaa QaK.
Definition YdhQ {F}(start:state 64 F)lower(h:state 64 F):=exists sys last ret,reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys/\
(forall other,reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)other ->clock other<=clock sys) /\
evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),last) /\lower<=clock last/\
reached(Yi guestFn_process_unchecked_system_transaction)sys driver h.
End QVP.
Module QgS.
Import Base.
Import string.
Import mlstring.
Import QcB Qtu QuD Qpu QFb QvD Qo4 QlE Qm6 QmW Qna QFT Q0v.
Open Scope N_scope.
Definition YdhR credit:=9+(4+Ybqq)*credit.
Definition YdhS message transaction:=YanO(YcAV YcCc Y81 transaction(Yarv message YbqU Ybse YcCf)).
Definition YdhT credit:=match YaW(Ybqc(YdhR credit))(strlit "process_message_call")with|None=>None|Some message=>match Y6J message YbqU with|None=>None|Some transaction=>Some(YdhS message transaction)end
end.
Definition YdhU credit:=option_map(Yc9j YcCc Y81) (YdhT credit).
 
Definition YC4:N:=N.max 16777216 30000000+2.
End QgS.
Module Qakk.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import QqX QbX Qi6 QdI QG Qaf QJ QN QT QQ QaZ Qay Qam Qad Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YdhV {F}(s t:state 64 F)de se ne dst n:mapped s ->eval s de=Some(ValWord dst) ->eval s ne=Some(ValWord n) ->w2n dst+w2n n<=w2n Yz ->evaluate(discard "memcpy"[de;se;ne],s)=(None,t) ->globals t=globals s/\
forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros Map Destination Length Room Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&last&Args&Lookup&Copy&_& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Enter:entry_call s(strlit "memcpy")[de;se;ne]body ls sh).
{ exists args;split;[exact Args|split;[exact Lookup|]].
exact(YkH _ _ _ _ Run). }
pose proof Lookup as CodeLookup;rewrite(proj1 Map)in CodeLookup.
assert(Frame:globals last=globals s).
{ exact(YAP(strlit "memcpy")eq_refl args body ls sh CodeLookup en last _(proj1 Map)Copy). }
split;[exact Frame|].
intros a Older.
assert(Avoid:YdOL s[de;se;ne]a).
{ intros d source len A;cbn[OPT_MMAP]in A;rewrite Destination,Length in A.
destruct(eval s se)as[v|]in A;[injection A as<- _<-|discriminate A].
assert(w2n Yz+32<dimword 64)by(vm_compute;reflexivity).
split;[lia|split;[lia|now left]]. }
pose proof(YdOM s _ body ls sh a(proj1 Map)Enter Avoid)as SeparatedRanges.
assert(Check:table_routine 1(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(Yawq body en a 1(proj1 Map)SeparatedRanges _ _ _ _ _ Check CodeLookup
en last _(reached_root _ _)Copy).
Qed.
End Qakk.
Module Qakl.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qakk QbI QaB Qac QaN QJ Qaf QN QT QU QQ QaZ Qae Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import Ast.
Import QaBh Qef QgA QZ Qao.
Definition copied_words {F}(s t:state 64 F)(src dst:word 64)count:Prop:=forall i,i<count ->memory t(dst+n2w(8*i))%w=memory s(src+n2w(8*i))%w.
Theorem YdhW {F}(s t:state 64 F)key de se tail hp src count ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->aligned 3 hp ->aligned 3 src ->w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->eval s de=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
(forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->eval(set_var key(ValWord hp)(set_locals(locals s)z))se=Some(ValWord src)) ->evaluate(DecCall key One(strlit "alloc")[de](Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->let next:=Yab hp(n2w(8*count))in
exists u last,mapped u/\Yo u next/\w2n hp+8*count<=w2n next<=w2n Yz/\
globals u=(globals s|+ (strlit "heap_ptr",ValWord next)) /\locals u=(locals s|+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u src hp count/\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Map Heap Limit Al As Before Cap Len Size Source Run next.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&body&ls&sh&value&allocated&done_&Args&Lookup&Alloc&After& ->).
rewrite(proj1 Map)in Lookup.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew Lookup)as(n& -> &Nloc& ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as<-;exact E. }
destruct(YdU(set_locals ls(dec_clock s))allocated n value(proj1 Map)Nloc Alloc)as(p&Old&Space&Top& -> &Memory&Globals).
change(Yo s p)in Old;unfold Yo in Old,Heap;rewrite Heap in Old;injection Old as<-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in*.
destruct(YaD(discard "memcpy"[Var Local key;se;de])tail before done_ ret
eq_refl After)as(u&Copy&TailRun).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(YdhV before u _ _ _ hp n Mb Destination Length ltac:(lia)Copy)as(Frame&Writes).
assert(Gu:globals u=(globals s|+ (strlit "heap_ptr",ValWord(Yab hp n))))by exact(eq_trans Frame Globals).
rewrite Len in Nval;injection Nval as<-.
assert(Sz:w2n(@n2w 64(8*count))=8*count)by(rewrite w2n_n2w;apply N.mod_small;lia). change(w2n hp+w2n(@n2w 64(8*count))<=w2n next)in Space;rewrite Sz in Space.
change(w2n next<=w2n Yz)in Top.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Domain&_&Endian&_).
assert(Src:eval before se=Some(ValWord src))by(exact(Source allocated Memory Domain Endian)).
pose proof(Yba5 before u(Var Local key)se de src hp count(proj1 Mb)Destination Src Length Cap As Al Before
ltac:(pose proof(w2n_lt next);lia)Copy)as Image.
exists u,done_;split;[exact(YQ _ _ _ _ Copy Mb)|split].
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[exact Gu|split;[rewrite(YhL _ _ _ _ Copy);reflexivity|split]]].
+intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
+split;[|exact(conj TailRun eq_refl)].
intros i I;specialize(Image(n2w i));rewrite w2n_n2w,N.mod_small in Image by lia;specialize(Image I).
rewrite !Yba3,!w2n_n2w,!N.mod_small in Image by lia.
rewrite Image;exact(f_equal(fun m=>m(src+n2w(8*i))%w)Memory).
Qed.
End Qakl.
Module QyJ.
Import Base.
Import words.
Import panSem.
Import Qas QY Qae Qoy Qaq Qa3 QaP QaI QZ Qad.
Import Ast.
Import mlstring.
Import string.
Import QN QT Qbd Qae QaI QU QQ QG.
Open Scope N_scope.
Definition YdhX(hp:word 64)r(word_address:word 64):=let a:=table_arrays_at r in
exists base bytes,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp/\
YnJ base bytes(Yx r)(array_keys a)(array_nodes a)(array_order a)
(YcX a)(Qas.table_stride r) /\YB base bytes word_address.
Lemma YHg {F}(en z:state 64 F)hp r key value ret w:Ybd en hp r ->Yo en hp ->w2n hp<=w2n Yz ->mapped en ->Ya en(strlit "t")(Yx r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->YdhX hp r w ->memory z w=memory en w.
Proof.
intros Ready H Limit E T K V Run(base&bytes&Low&Size&Top&Apart&Own).
exact(Ykr en z hp r key value ret Ready H Limit E T K V Run base bytes w Low Size Top Apart Own).
Qed.
Lemma YdhY hp r owns base bytes off:Yaw owns r ->owns base bytes ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(hp:word 64) ->off+8<=bytes ->YdhX hp r(base+n2w off)%w.
Proof.
intros Apart O Low Size Top Slot;exists base,bytes;split;[exact Low|split;[exact Size|split;[exact Top|split]]].
- exact(proj1(Yfk owns r)Apart _ _ O).
- pose proof(w2n_lt hp);unfold YB;rewrite Yq by lia;lia.
Qed.
End QyJ.
Module Qakm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qabh Qp2 Qcp Ql7 QyJ Qaq Qa3 QaI Qas QaS Qip.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YdhZ {F}(s:state 64 F)hp next row:YaP s hp row ->w2n hp<=w2n next ->YaP s next row.
Proof.
intros((B&Width&Wide&Contents) &Links)Grow;split;[split;[exact B|split;[exact Width|split;[exact Wide|]]]|exact Links].
exact(YlA s s hp next _ _ _(table_lanes row)_ Contents Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Ydha {F}(t:state 64 F)hp stop row nodes ord w:Ybd t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->YdhX hp row w ->YdhX stop(relocated_row row hp nodes ord)w.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((_&NR&_) &_&KN&_) &_)Grow(base&bytes&Low&Sz&Top& (Header&_) &Own).
exists base,bytes;split;[exact Low|split;[exact Sz|split;[lia|split;[|exact Own]]]].
unfold YnJ;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YV;repeat split;left;lia.
Qed.
End Qakm.
Module Qakn.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ydhb:=match Yi guestFn_htab_copy with|Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ q)))=>q|_=>Skip end.
Theorem Ydhc {F}(s t:state 64 F)tab hp cap stride ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->aligned 3 hp ->aligned 3 tab ->w2n tab+88<=w2n hp ->Ya s(strlit "t")tab ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->evaluate(Yi guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->let next:=Yab hp(n2w 88)in
exists u last,mapped u/\Yo u next/\w2n hp+88<=w2n next<=w2n Yz/\
Ya u(strlit "t")tab/\Ya u(strlit "n")hp/\
Ya u(strlit "nodecap")(n2w cap) /\Ya u(strlit "stride")(n2w stride) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u tab hp 11/\
evaluate(Ydhb,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M H Lim Al At Older T[Dc C] [Ds S]Run next.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&Rest& ->).
change(eval s(QgQ.YeB 80)=Some v)in Read.
rewrite(Ydj s tab 80 _ T Dc C)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&prior&Read&Body& ->).
set(pre:=set_var(strlit "nodecap")(ValWord(n2w cap))s)in*.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
change(eval pre(QgQ.YeB 8)=Some v)in Read.
rewrite(Ydj pre tab 8 _ Tp Ds S)in Read;injection Read as<-.
set(en:=set_var(strlit "stride")(ValWord(n2w stride))pre)in*.
assert(Te:Ya en(strlit "t")tab)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tp).
destruct(YdhW en prior(strlit "n")(Const(n2w 88))(Var Local(strlit "t"))Ydhb hp tab 11 ret M H Lim Al At Older ltac:(vm_compute;reflexivity)eq_refl
ltac:(intros;reflexivity)ltac:(intros;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te)Body)as(u&last&Mu&Hu&Fit&Gu&Lu&Old&Image&Tail&End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[exact Fit|]]].
assert(Local:Ya u(strlit "t")tab/\Ya u(strlit "n")hp/\
Ya u(strlit "nodecap")(n2w cap) /\Ya u(strlit "stride")(n2w stride)).
{ unfold Ya;rewrite Lu;unfold en,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Tu&Nu&Cu&Su);exact(conj Tu(conj Nu(conj Cu(conj Su(conj Old(conj Image(conj Tail End))))))).
Qed.
End Qakn.
Module Qako.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw QaZ QgQ Qak QaG QaL QZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ydhd key off size tail:prog 64:=DecCall key One(strlit "alloc")[size]
(Seq(discard "memcpy"[Var Local key;YeB off;size])
(Seq(Store(increment(strlit "n")(n2w off))(Var Local key))tail)).
Theorem Ydhe {F}(s t:state 64 F)key off size tail hp tab hdr src count ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->aligned 3 hp ->aligned 3 src ->w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->w2n hdr+off+8<=w2n hp ->key<>strlit "t" ->key<>strlit "n" ->Ya s(strlit "t")tab ->Ya s(strlit "n")hdr ->Yan s tab off src ->eval s size=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))size=eval s size) ->evaluate(Ydhd key off size tail,s)=(Some(panSem.Return ret),t) ->let next:=Yab hp(n2w(8*count))in
exists u last,mapped u/\Yo u next/\w2n hp+8*count<=w2n next<=w2n Yz/\
locals u=(locals s|+ (key,ValWord hp)) /\memaddrs u=memaddrs s/\
Yan u hdr off hp/\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a) /\
copied_words s u src hp count/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M H L Al As Older Size Fit K J T N[Dom Cell]Len Same Run next.
assert(Read:forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->eval(set_var key(ValWord hp)(set_locals(locals s)z))(YeB off)=Some(ValWord src)).
{ intros z Mem D B;apply(Ydj _ tab).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption.
- change(memaddrs z(tab+n2w off)%w);rewrite D;exact Dom.
- change(memory z(tab+n2w off)%w=Word src);rewrite Mem;exact Cell. }
destruct(YdhW s t key size(YeB off)_ hp src count ret M H L Al As Older Size Len Same Read Run)as(x&last&Mx&Hx&Ext&Gx&Lx&Old&Image&Body&End).
destruct(YaD(Store(increment(strlit "n")(n2w off))(Var Local key))tail x last ret eq_refl Body)as(u&StoreRun&Rest).
assert(Nx:Ya x(strlit "n")hdr).
{ unfold Ya;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
assert(Kx:Ya x key hp).
{ unfold Ya;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
destruct(YbK x u _(Var Local key)_ hp(Ybe _ _ _ _ Nx)Kx StoreRun)as(D&W&Frame).
destruct(Ybl _ _ _ _ StoreRun)as(Lu&Gu).
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
pose proof(proj1(evaluate_invariants _ _ _ _ Rest))as De.
change(memaddrs(Yl t)=memaddrs s)in Dt;rewrite End in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
exists u,last;split;[exact(YQ _ _ _ _ StoreRun Mx)|split;[unfold Yo;rewrite Gu;exact Hx|]].
split;[exact Ext|split;[congruence|split;[exact Du|split]]].
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ StoreRun));exact D|exact W].
- split;[intros;rewrite Frame by assumption;auto|split;[|exact(conj Rest End)]].
intros i I;rewrite Frame;[apply Image;exact I|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt next);fold next in Ext;lia);lia].
Qed.
End Qako.
Module Qakp.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import extra.
Import Qakn Qako QlC QeP QaL QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Inductive component:=key_array|node_array|order_array.
Definition Ydhf c:=strlit(match c with key_array=>"keys"|node_array=>"nodes"|order_array=>"order" end).
Definition Ydhg c:N:=match c with key_array=>32|node_array=>40|order_array=>48 end.
Definition Ydhh lanes c:N:=match c with key_array=>lanes|node_array=>4|order_array=>1 end.
Definition Ydhi c:exp 64:=match c with key_array=>Var Local(strlit "stride")|node_array=>Const(n2w 32)|order_array=>Const(n2w 8)end.
Definition Ydhj cap lanes c:=(cap+1)*Ydhh lanes c.
Fixpoint copy_schedule cs:prog 64:=match cs with[]=>panLang.Return(Var Local(strlit "n"))
|c::rest=>Ydhd(Ydhf c)(Ydhg c)(YaaM(strlit "nodecap")(Ydhi c))(copy_schedule rest)end.
Lemma Ydhk:Ydhb=copy_schedule[key_array;node_array;order_array].
Proof. reflexivity. Qed.
Definition copy_bindings {F}(s:state 64 F)tab hdr cap lanes:=Ya s(strlit "t")tab/\Ya s(strlit "n")hdr/\Ya s(strlit "nodecap")(n2w cap) /\Ya s(strlit "stride")(n2w(8*lanes)).
Definition Ydhl {F}(s:state 64 F)(tab hp:word 64)cap lanes c src:=Yan s tab(Ydhg c)src/\aligned 3 src/\w2n src+8*Ydhj cap lanes c<=w2n hp.
Definition Ydhm {F}(s u:state 64 F)hdr hp cap lanes c src:=let off:=Ydhg c in let count:=Ydhj cap lanes c in
Yan u hdr off hp/\copied_words s u src hp count/\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a).
Theorem Ydhn {F}(s t:state 64 F)tab hdr hp cap lanes c cs src ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n hdr+88<=w2n hp ->copy_bindings s tab hdr cap lanes ->Ydhl s tab hp cap lanes c src ->evaluate(copy_schedule(c::cs),s)=(Some(panSem.Return ret),t) ->let count:=Ydhj cap lanes c in let next:=Yab hp(n2w(8*count))in
exists u last,mapped u/\Yo u next/\aligned 3 next/\w2n hp+8*count<=w2n next<=w2n Yz/\
copy_bindings u tab hdr cap lanes/\memaddrs u=memaddrs s/\Ydhm s u hdr hp cap lanes c src/\
evaluate(copy_schedule cs,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M H Al L Floor(T&Nn&C&S) (Slot&Asrc&Ext)Run count next.
assert(W:eval s(Ydhi c)=Some(ValWord(n2w(8*Ydhh lanes c))))by(destruct c;[exact S|reflexivity|reflexivity]).
pose proof(Yabn s _ _ _ _ C W)as Length.
replace((cap+1)*(8*Ydhh lanes c))with(8*count)in Length by(unfold count,Ydhj;nia).
assert(Max:8*count+32<dimword 64).
{ change(w2n Yz)with 2952790016 in L;change(dimword 64)with 18446744073709551616;fold count in Ext;lia. }
destruct(Ydhe s t(Ydhf c)(Ydhg c)_(copy_schedule cs)hp tab hdr src count ret
M H L Al Asrc Ext Max ltac:(destruct c;cbn[Ydhg];lia)ltac:(destruct c;discriminate)ltac:(destruct c;discriminate)T Nn Slot Length
ltac:(intros;destruct c;cbn[YaaM Ydhf Ydhi eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity)Run)as(u&last&Mu&Hu&Fit&Lu&D&Slot' &Keep&Image&Tail&End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[apply aligned_align|split;[exact Fit|]]]].
assert(B:copy_bindings u tab hdr cap lanes).
{ unfold copy_bindings,Ya;rewrite Lu;destruct c;cbn[Ydhf];rewrite !FLOOKUP_UPDATE;auto. }
exact(conj B(conj D(conj(conj Slot'(conj Image Keep))(conj Tail End)))).
Qed.
End Qakp.
Module Qakq.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qakp QaL QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Fixpoint array_images {F}(s t:state 64 F)hdr hp cap lanes src cs:Prop:=match cs with[]=>Yo t hp|c::rest=>let count:=Ydhj cap lanes c in let next:=Yab hp(n2w(8*count))in
w2n hp+8*count<=w2n next<=w2n Yz/\Yan t hdr(Ydhg c)hp/\
copied_words s t(src c)hp count/\array_images s t hdr next cap lanes src rest end.
Definition Ydho hdr cs a:=forall c,List.In c cs ->a<>(hdr+n2w(Ydhg c):word 64)%w.
Lemma Ydhp c:Ydhg c+8<=88.
Proof. destruct c;vm_compute;discriminate||reflexivity. Qed.
Lemma Ydhq c d:Ydhg c=Ydhg d ->c=d.
Proof. destruct c,d;congruence||discriminate. Qed.
Lemma Ydhr {F}(s u last t:state 64 F)hdr hp cap lanes src cs:Yl t=Yl last ->
(forall c,List.In c cs ->copied_words s u(src c)(src c)(Ydhj cap lanes c)) ->array_images u last hdr hp cap lanes src cs ->array_images s t hdr hp cap lanes src cs.
Proof.
intros Frame;revert hp;induction cs as[|c cs IH];intros hp Src Images;cbn in Images|-*.
- unfold Yo;change(FLOOKUP(globals(Yl t))(strlit "heap_ptr")=Some(ValWord hp));rewrite Frame;exact Images.
- destruct Images as(Fit&Slot&Image&Tail);split;[exact Fit|split].
+change(Yan(Yl t)hdr(Ydhg c)hp);rewrite Frame;exact Slot.
+split;[intros i I;rewrite(f_equal(fun z=>memory z(hp+n2w(8*i))%w)Frame:memory t(hp+n2w(8*i))%w=memory last(hp+n2w(8*i))%w),Image by exact I;apply(Src c(or_introl eq_refl));exact I|].
apply IH;[intros d D;apply Src;right;exact D|exact Tail].
Qed.
Theorem Ydhs {F}(s t:state 64 F)tab hdr hp cap lanes src cs ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n hdr+88<=w2n hp ->w2n tab+88<=w2n hdr ->copy_bindings s tab hdr cap lanes ->List.NoDup cs ->
(forall c,List.In c cs ->Ydhl s tab hdr cap lanes c(src c)) ->evaluate(copy_schedule cs,s)=(Some(panSem.Return ret),t) ->ret=ValWord hdr/\array_images s t hdr hp cap lanes src cs/\
forall a,w2n a+8<=w2n hp ->Ydho hdr cs a ->memory t a=memory s a.
Proof.
revert s t hp;induction cs as[|c cs IH];intros s t hp M H Al L Floor Tab B Dist Sources Run.
- destruct B as(_&Nn&_);cbn[copy_schedule]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Nn in Run.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as<- <-;split;[reflexivity|split;[exact H|reflexivity]].
- inversion Dist as[|? ? Fresh NoDup];subst.
pose proof(Sources c(or_introl eq_refl))as(Slot&Asrc&Ext).
destruct(Ydhn s t tab hdr hp cap lanes c cs(src c)ret M H Al L Floor B(conj Slot(conj Asrc(N.le_trans _(w2n hdr) (w2n hp)Ext ltac:(lia))))Run)as(u&last&Mu&Hu&Au&Fit&Bu&Du& (New&Image&Keep) &Tail&Frame).
set(count:=Ydhj cap lanes c)in*;set(next:=Yab hp(n2w(8*count)))in*.
assert(Small:=Ydhp c).
assert(Below:forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
{ intros a A;apply Keep;[lia|intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt hp);lia);lia]. }
assert(Src:forall d,List.In d cs ->Ydhl u tab hdr cap lanes d(src d)).
{ intros d D;destruct(Sources d(or_intror D))as([Dom Cell] &Align&Bound).
split;[split;[rewrite Du;exact Dom|unfold Yj;rewrite Below;[exact Cell|pose proof(Ydhp d);rewrite Yq by(pose proof(w2n_lt hdr);lia);lia]]|auto]. }
destruct(IH u last next Mu Hu Au(proj2 Fit)ltac:(lia)Tab Bu NoDup Src Tail)as(R&Images&Old).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(Yl t)a=memory(Yl last)a);now rewrite Frame. }
split;[exact R|split].
+cbn[array_images];fold count next;split;[exact Fit|split].
*destruct New as(D&Written);split.
-- rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-Du;exact D.
-- unfold Yj;rewrite Final,Old;[exact Written|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(Ydhp d).
rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia).
apply Fresh;replace c with d by(apply Ydhq;lia);exact In.
*split.
-- intros i I;rewrite Final,Old;[apply Image;exact I|rewrite Yq by(pose proof(w2n_lt next);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(Ydhp d).
rewrite !Yq in Eq by(pose proof(w2n_lt next);lia);lia.
-- eapply Ydhr;[exact Frame| |exact Images].
intros d In i I;apply Below;destruct(Sources d(or_intror In))as(_&_&Bound).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
+intros a A Apart;rewrite Final,Old;[apply Keep;[exact A|apply Apart;left;reflexivity]|lia|].
intros d In;apply Apart;right;exact In.
Qed.
End Qakq.
Module Qakr.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qakn Qakp Qakq QaL QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ydht:=[key_array;node_array;order_array].
Theorem Ydhu {F}(s t:state 64 F)tab hp cap lanes src ret:mapped s ->Yo s hp ->aligned 3 hp ->aligned 3 tab ->w2n hp<=w2n Yz ->w2n tab+88<=w2n hp ->Ya s(strlit "t")tab ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w(8*lanes)) ->
(forall c,Ydhl s tab hp cap lanes c(src c)) ->evaluate(Yi guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\array_images s t hp(Yab hp(n2w 88))cap lanes src Ydht/\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(tab+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Al At L Tab T Cap Str Src Run.
destruct(Ydhc s t tab hp cap(8*lanes)ret M H L Al At Tab T Cap Str Run)as(u&last&Mu&Hu&Fit&Tu&Nu&Cu&Su&Old&Image&Tail&Frame).
set(next:=Yab hp(n2w 88))in*.
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dl.
change(memaddrs(Yl t)=memaddrs s)in Dt;rewrite Frame in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
assert(Sources:forall c,List.In c Ydht ->Ydhl u tab hp cap lanes c(src c)).
{ intros c _;destruct(Src c)as([D Cell] &Align&Ext);split;[split;[rewrite Du;exact D|unfold Yj;rewrite Old;[exact Cell|pose proof(Ydhp c);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|auto]. }
rewrite Ydhk in Tail.
assert(Dist:List.NoDup Ydht)by(repeat constructor;cbn;intuition discriminate).
destruct(Ydhs u last tab hp next cap lanes src Ydht ret Mu Hu ltac:(apply aligned_align)
(proj2 Fit)(proj1 Fit)Tab(conj Tu(conj Nu(conj Cu Su)))Dist Sources Tail)as(R&Arrays&Same).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(Yl t)a=memory(Yl last)a);now rewrite Frame. }
split;[exact R|split].
- eapply Ydhr;[exact Frame| |exact Arrays].
intros c In i I;apply Old;destruct(Src c)as(_&_&Ext);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+intros i I I4 I5 I6;rewrite Final,Same;[apply Image;exact I|rewrite Yq by(pose proof(w2n_lt next);lia);lia|].
intros c In Eq;apply(f_equal w2n)in Eq;pose proof(Ydhp c);rewrite !Yq in Eq by(pose proof(w2n_lt next);lia).
destruct c;cbn[Ydhg]in Eq;lia.
+intros a A;rewrite Final,Same;[apply Old;exact A|lia|];intros c In Eq;subst a;pose proof(Ydhp c);rewrite Yq in A by(pose proof(w2n_lt next);lia);lia.
Qed.
End Qakr.
Module Qaks.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qakr Qakq Qakp Qfh Qa3 QaI Qas QdO Qdi QaBL.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ydhv row c:=let a:=table_arrays_at row in match c with|key_array=>array_keys a|node_array=>array_nodes a|order_array=>array_order a end.
Theorem Ydhw {F}(s:state 64 F)hp row:mapped s ->Ybd s hp row ->let tab:=Yx row in let lanes:=table_lanes row in let cap:=YcX(table_arrays_at row)in
aligned 3 tab/\w2n tab+88<=w2n hp/\Yan s tab 80(n2w cap) /\Yan s tab 8(n2w(8*lanes)) /\
forall c,Ydhl s tab hp cap lanes c(Ydhv row c).
Proof.
intros M(_&Width&Wide&Half&Ak&An&Ao&End&pos&next&live&slots&Layout&Header&_)tab lanes cap.
fold cap in End,Layout,Header;unfold YdI in Layout.
destruct Layout as((Tn&No&Eo) &Tk&Kn&Pos&Sz& [D _] &S&K&Nn&P&O).
assert(At:aligned 3 tab).
{ apply YbYY;rewrite<-(proj2 M);change(memaddrs s(tab+n2w 0)%w)in D;rewrite(proj1 WORD_ADD_0)in D;exact D. }
split;[exact At|split;[unfold tab;lia|split;[apply Header;right;right;left;reflexivity|split;[exact S|]]]].
intros c;destruct c;unfold Ydhl;cbn[Ydhv Ydhg Ydhj Ydhh];split;[exact K|split;[exact Ak|]|exact Nn|split;[exact An|]|exact O|split;[exact Ao|]];unfold table_stride in Kn;unfold lanes,Ydhj;cbn[Ydhh];nia.
Qed.
Theorem Ydhx {F}(s t:state 64 F)hp row ret:mapped s ->Ybd s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "t")(Yx row) ->evaluate(Yi guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->let cap:=YcX(table_arrays_at row)in let lanes:=table_lanes row in
ret=ValWord hp/\array_images s t hp(Yab hp(n2w 88))cap lanes(Ydhv row)Ydht/\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(Yx row+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ready H Al L T Run cap lanes.
destruct(Ydhw s hp row M Ready)as(At&Low&Cap&Str&Src).
exact(Ydhu s t(Yx row)hp cap lanes(Ydhv row)ret M H Al At L Low T Cap Str Src Run).
Qed.
End Qaks.
Module Qakt.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import SourceSemantics Parameters.
Import Qlm Q5s QaBh QaDp QjY Q4Y QaBz QCG QZ QaL Qef Qbc Qeo Qlu QaBy.
Open Scope N_scope.
Lemma Ydhy {F}(s t:state 64 F)old new cap:copied_words s t old new(cap+1) ->forall i,w2n i<=cap ->memory t(Yfq new i)=memory s(Yfq old i).
Proof. intros Copy i Ix;rewrite !Yba3;apply Copy;lia. Qed.
Lemma Ydhz {F}(s t:state 64 F)old new cap:mapped t ->sourceBase<=w2n new ->w2n new+(cap+1)*32<=scratchStart ->aligned 3 new ->copied_words s t old new((cap+1)*4) ->forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->memory t(YbQ new i(n2w off))=memory s(YbQ old i(n2w off)) /\memaddrs t(YbQ new i(n2w off)).
Proof.
intros M B E Al Copy i off Ix In;assert(Lane:exists j,off=8*j/\j<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(j& -> &J);rewrite !YbZi;split;[apply Copy;lia|].
rewrite(proj2 M);apply Y7A;assert(Small:scratchStart<dimword 64)by reflexivity;try(rewrite Yq by lia;lia);apply Ybaj;[exact Al|lia|lia].
Qed.
Theorem Ydi0 {F}(s t:state 64 F)old new cap lanes size:mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 new ->sourceBase<=w2n old ->w2n old+(cap+1)*(8*lanes)<=scratchStart ->sourceBase<=w2n new ->w2n new+(cap+1)*(8*lanes)<=scratchStart ->size<=8*lanes ->copied_words s t old new((cap+1)*lanes) ->forall i q,w2n i<=cap ->w2n q<size*8 ->YcU t(slot_address new i(8*lanes))q=YcU s(slot_address old i(8*lanes))q.
Proof.
intros M Mt End Ao An Bo Eo Bn En Width Copy i q Ix Cut.
assert(Cells:forall idx,w2n idx<(cap+1)*lanes ->memory t(Yfq new idx)=memory s(Yfq old idx)).
{ intros;rewrite !Yba3;apply Copy;assumption. }
pose proof(YbjS s t old new((cap+1)*lanes)M Mt End Ao An Bo ltac:(nia)Bn ltac:(nia)Cells)as Bytes.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
pose proof(N.mul_le_mono_r _ _(8*lanes)Ix)as Off.
unfold YcU;fold j;unfold slot_address.
change(byte_offset new(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset new(w2n i*(8*lanes)))j).
change(byte_offset old(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset old(w2n i*(8*lanes)))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End Qakt.
Module Qaku.
Import Base Classical.
Import words.
Import panSem.
Import QaZk QgZ QaZV QaJq QMZ Qeo QaZd.
Open Scope N_scope.
Theorem copied_journal_parents {F} (s:state 64 F) (m:YDB)nodes moved root bits live tag:journal_parent_links(memory s)nodes root bits live tag ->Yq8 s nodes bits live tag ->live root ->
(forall i off,live i ->List.In off[0;8;16;24] ->m(YbQ moved i(n2w off))=memory s(YbQ nodes i(n2w off))) ->journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->List.In off[0;8;16;24] ->YfW m moved i off=YfW(memory s)nodes i off).
{ intros i off L Fit;unfold YfW;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(cbn;auto));exact Top.
- intros i off L Int Lane;assert(Fit:List.In off[0;8;16;24])by(destruct Lane;subst;cbn;auto).
rewrite(Field i off L Fit).
destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(YfW(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y2a _ _ _ _ _ A);exact LL|rewrite(Y2a _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(cbn;auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(cbn;auto)),(Field i 16 L ltac:(cbn;auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(cbn;auto)).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P ltac:(cbn;auto)),(Field _ 16 P ltac:(cbn;auto));auto.
Qed.
Import Qef QaZg.
Lemma Ydi1 {F}(s t:state 64 F)nodes moved order fresh pos bits live tag:Yd1e(memory s)nodes order pos live tag bits ->
(forall j,w2n j<w2n pos ->memory t(Yfq fresh j)=memory s(Yfq order j)) ->
(forall i,live i ->memory t(YbQ moved i(n2w 16))=memory s(YbQ nodes i(n2w 16))) ->Yd1e(memory t)moved fresh pos live tag bits.
Proof.
intros Rows Order Node j J;destruct(Rows j J)as(i&Addr&Live&Tag&Idx).
exists i;split;[rewrite Order by exact J;exact Addr|split;[exact Live|split;[exact Tag|]]].
unfold YfW;rewrite Node by exact Live;exact Idx.
Qed.
End Qaku.
Module Qakv.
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
Import SourceSemantics Parameters.
Import Qaks Qakt Qakn Qakp Qakq Qakr Qfh Qa3 QaI Qas QdO Qdi QaBL QcQ QY QaL QZ QaBz QCG Qs1 QjQ QKb Qnb Qlm Qef QaBf Qeo Qbc Qjl QgZ Qlu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Ydi2 {F}(s t:state 64 F)old new slots:pool_links s old slots ->(forall i,List.In i slots ->memory t(YbQ new i(n2w 0))=memory s(YbQ old i(n2w 0))) ->pool_links t new slots.
Proof.
induction slots as[|i rest IH];intros Links Same;[exact I|].
destruct Links as(Head&Tail);split;[unfold Yft;rewrite Same by(now left);exact Head|].
apply IH;[exact Tail|intros;apply Same;now right].
Qed.
Definition Ydi3 row hp keys nodes order:table_instance:=
{|Yx:=hp;Yau:=Yau row;table_lanes:=table_lanes row;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=array_half(table_arrays_at row)|}|}.
Import QIE QXt Qo0 Qaku QaZg QaZk.
Definition Ydi4 {F}(strong:bool)(s:state 64 F)row pos next live slots:=let tab:=Yx row in let a:=table_arrays_at row in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yau row in let stride:=table_stride row in let cap:=YcX a in
YdI s tab(array_keys a)ns ord pos size stride cap/\ Ydh s tab(YrQ slots)next cap stride/\
Yvf s tab ns next live slots/\YtN pos next slots/\0<w2n next<=cap/\(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0/\Yd7 s tab/\forall i,~live i) \/(0<w2n pos/\exists root tag,YuT s tab ns ord root size pos cap live tag(fun i=>slot_address(array_keys a)i stride) /\
(if strong then journal_parent_links(memory s)ns root(n2w size*n2w 8)%w live tag/\
Yd1e(memory s)ns ord pos live tag(n2w size*n2w 8)%w else True))).
Theorem Ydi5(strong:bool) {F}(s t:state 64 F)hp row ret pos next live slots:mapped s ->Ybd s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "t")(Yx row) ->evaluate(Yi guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->Ydi4 strong s row pos next live slots ->exists keys nodes ord stop,ret=ValWord hp/\Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz/\
(sourceBase<=w2n hp/\aligned 3 keys/\aligned 3 nodes/\aligned 3 ord/\w2n ord+(YcX(table_arrays_at row)+1)*8<=w2n stop) /\
Ydi4 strong t(Ydi3 row hp keys nodes ord)pos next live slots/\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run(Layout&Head&Pool&Balance&Nx&Bound&Shape).
destruct(Ydhx s t hp row ret M Ready H Al L T Run)as(R&Images&Header&Older).
pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Endian.
pose proof(Ydhw s hp row M Ready)as(At0&Low0&Cap0&St0&_).
destruct Ready as(Base&Width&Wide&Min&Akeys&Anodes&Aorder&End&_).
set(tab:=Yx row)in*;set(a:=table_arrays_at row)in*;set(cap:=YcX a)in*;set(lanes:=table_lanes row)in*;set(size:=Yau row)in*.
change(table_stride row)with(8*lanes)in*.
destruct Layout as((Tn&No&Eo) &Tk&Kn&Pc&Sz&Len&Str&K&Nn&Count&O).
set(keys:=Yab hp(n2w 88)).
set(nodes:=Yab keys(n2w(8*((cap+1)*lanes)))).
set(ord:=Yab nodes(n2w(8*((cap+1)*4)))).
set(stop:=Yab ord(n2w(8*((cap+1)*1)))).
change(w2n keys+8*((cap+1)*lanes)<=w2n nodes<=w2n Yz/\Yan t hp 32 keys/\copied_words s t(array_keys a)keys((cap+1)*lanes) /\
w2n nodes+8*((cap+1)*4)<=w2n ord<=w2n Yz/\Yan t hp 40 nodes/\copied_words s t(array_nodes a)nodes((cap+1)*4) /\
w2n ord+8*((cap+1)*1)<=w2n stop<=w2n Yz/\Yan t hp 48 ord/\copied_words s t(array_order a)ord((cap+1)*1) /\Yo t stop)in Images.
destruct Images as(Kfit&KP&KC&Nfit&NP&NC&Ofit&OP&OC&Stop).
rewrite N.mul_1_r in OC.
assert(Kstart:w2n hp+88<=w2n keys).
{ destruct(Ydhc s t tab hp cap(8*lanes)ret M H L Al At0 Low0 T Cap0 St0 Run)as(_&_&_&_&Fit&_);exact(proj1 Fit). }
assert(Ak:aligned 3 keys)by apply aligned_align;assert(An:aligned 3 nodes)by apply aligned_align;assert(Ao:aligned 3 ord)by apply aligned_align.
assert(B:sourceBase<=w2n hp)by lia.
assert(Ranges:Yl5 hp nodes ord cap)by(unfold Yl5;lia).
assert(HeaderCell:forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->forall w,Yj s tab(8*i)=Word w ->Yan t hp(8*i)w).
{ intros i I I4 I5 I6 w V;split;[rewrite(proj2 Mt);apply Y7A;change scratchStart with(w2n Yz);try(rewrite Yq by(pose proof(w2n_lt keys);lia);lia);apply Ybaj;[exact Al|lia|pose proof(w2n_lt keys);lia]|].
unfold Yj;rewrite Header by assumption;exact V. }
assert(Node:=Ydhz s t(array_nodes a)nodes cap Mt ltac:(lia)ltac:(change scratchStart with(w2n Yz);lia)An NC).
assert(Order:=Ydhy s t(array_order a)ord cap OC).
assert(Bits:=Ydi0 s t(array_keys a)keys cap lanes size M Mt Endian Akeys Ak ltac:(lia)ltac:(change scratchStart with(w2n Yz);nia)ltac:(lia)ltac:(change scratchStart with(w2n Yz);nia)Sz KC).
assert(Span:w2n ord+(cap+1)*8<=w2n stop)by lia.
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[apply aligned_align|split;[exact(proj2 Ofit)|split;[exact(conj B(conj Ak(conj An(conj Ao Span))))|split;[|exact Older]]]]]].
assert(Slot:forall i v,i<11 ->i<>4 ->i<>5 ->i<>6 ->Yan s tab(8*i)v ->Yan t hp(8*i)v).
{ intros i v A D E G[_ V];exact(HeaderCell i A D E G v V). }
assert(Len':Yan t hp 0(n2w size))by exact(Slot 0 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len).
assert(S':Yan t hp 8(n2w(8*lanes)))by exact(Slot 1 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Str).
assert(C':Yan t hp 24 pos)by exact(Slot 3 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Count).
assert(KeySpace:w2n keys+(cap+1)*(8*lanes)<=w2n nodes)by nia.
split;[exact(conj Ranges(conj Kstart(conj KeySpace(conj Pc(conj Sz(conj Len'(conj S'(conj KP(conj NP(conj C' OP))))))))))|].
assert(Head':Ydh t hp(YrQ slots)next cap(8*lanes)).
{ intros off v Case;pose proof(Head off v Case)as P;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact(Slot 9 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact(Slot 8 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact(Slot 10 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact S']. }
split;[exact Head'|split].
- destruct Pool as(Free&ND&All&Links);split;[apply Head';left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(Ydi2 s t(array_nodes a)nodes slots Links);intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In)).
exact(proj1(Node i 0 ltac:(lia)(or_introl eq_refl))).
- split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Z&Empty&None)|(Pos&root&tag& (Idx&Part&Prefix) &Journal)].
+left;split;[exact Z|split;[|exact None]];exact(proj2(HeaderCell 7 eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_ Empty)).
+right;split;[exact Pos|exists root,tag];destruct Idx as(_&_&_&_&_&_&Root&Tree&Rows).
assert(Root':Yan t hp 56 root)by exact(Slot 7 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Root).
split.
2:{ destruct strong;[|exact Logic.I];destruct Journal as(Parents&OrderIx);split.
- apply(copied_journal_parents s(memory t)(array_nodes a)nodes root _ live tag Parents(proj1 Tree)(proj1(proj2 Tree))).
intros i off Alive In;pose proof(Bound i Alive);exact(proj1(Node i off ltac:(lia)In)).
- apply(Ydi1 s t(array_nodes a)nodes(array_order a)ord pos _ live tag OrderIx);
[intros;apply Order;lia|intros i Alive;pose proof(Bound i Alive);exact(proj1(Node i 16 ltac:(lia)ltac:(cbn;auto)))]. }
split.
*split;[exact Ranges|split;[exact Pc|split;[exact Len'|split;[exact C'|split;[exact NP|split;[exact OP|split;[exact Root'|split]]]]]]].
-- apply(YbZt s t(array_nodes a)nodes _ _ _ _ _ Tree);intros i off Alive In;pose proof(Bound i Alive).
destruct(Node i off ltac:(lia)In);auto.
-- intros j J;destruct(Rows j J)as(i&Mem&Alive);exists i;split;[rewrite Order by lia;exact Mem|exact Alive].
*pose proof(proj1 Tree)as Tree0;rewrite word_mul_n2w in Tree0.
apply(Ybaw s t(array_nodes a)nodes(n2w(size*8))live tag Tree0(fun i=>slot_address(array_keys a)i(8*lanes))(fun i=>slot_address keys i(8*lanes)));
[| |exact Part|exact Prefix].
-- intros i side Alive _;pose proof(Bound i Alive);unfold Ykl;destruct side;
[rewrite(proj1(Node i 16 ltac:(lia)ltac:(cbn;auto)))|rewrite(proj1(Node i 8 ltac:(lia)ltac:(cbn;auto)))];reflexivity.
-- intros i q Alive _ Cut;pose proof(Bound i Alive);apply Bits;[lia|rewrite w2n_n2w in Cut;pose proof(N.Div0.mod_le(size*8)(dimword 64));lia].
Qed.
Lemma Ydi6 {F}(strong:bool)(s:state 64 F)hp row:Ybd s hp row ->(if strong then YCU s row else True) ->exists pos next live slots,Ydi4 strong s row pos next live slots.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct strong.
- intros[Empty|(p&n&ls&tag&free&root&Pos&L&H&P&B&N&V& (Idx&Parents&Rows) &Part&Prefix)].
+exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(_&root&tag&Idx&_)];[left;exact E|exfalso].
destruct Idx as(_&_&_&_&_&_& [_ Cell] & (_&Root&_) &_).
unfold Yd7 in Empty;rewrite Empty in Cell;injection Cell as<-;specialize(Bound _ Root);change(w2n(n2w 0:word 64))with 0 in Bound;lia.
+exists p,n,ls,free;split;[exact L|split;[exact H|split;[exact P|split;[exact B|split;[exact N|split;[exact V|]]]]]].
right;split;[exact Pos|exists root,tag;exact(conj(conj Idx(conj Part Prefix))(conj Parents Rows))].
- intros _;exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(P&root&tag&Ix)];[left;exact E|right;split;[exact P|exists root,tag;exact(conj Ix Logic.I)]].
Qed.
Theorem Ydi7 {F}(strong:bool)(s t:state 64 F)hp row ret:mapped s ->Ybd s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "t")(Yx row) ->evaluate(Yi guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
(if strong then YCU s row else True) ->exists keys nodes ord stop,ret=ValWord hp/\Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz/\
let copied:=Ydi3 row hp keys nodes ord in
Ybd t stop copied/\(if strong then YCU t copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run Mode.
destruct(Ydi6 strong s hp row Ready Mode)as(pos&next&live&slots&Input).
destruct(Ydi5 strong s t hp row ret pos next live slots M Ready H Al L T Run Input)as(keys&nodes&ord&stop&R&Stop&Az&E& (B&Ak&An&Ao&End) & (Lay&Head&Pool&Bal&Nx&Bound&Shape) &Old).
destruct Ready as(_&Width&Wide&Min&_).
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[exact Az|split;[exact E|split]]]].
- split;[exact B|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[Empty|(Pos&root&tag&Ix&J)];[left;exact Empty|right;split;[exact Pos|exists root,tag;exact Ix]].
- split;[|exact Old];destruct strong;[|exact Logic.I].
destruct Shape as[(_&Empty&_)|(Pos&root&tag& (Idx&Part&Prefix) &Parents&Rows)];[left;exact Empty|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound(conj(conj Idx(conj Parents Rows))(conj Part Prefix))))))))].
Qed.
End Qakv.
Module Qakw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import extra.
Import Qakv Ql7 QaI Qas Qfh Qa3 Qcp Qo0 QbI Qak SiteTracker QJ Qeq QY Qaq QyJ Qiv.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YDN:prog 64:=match Yi guestFn_compute_state_root with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example copy_decl:FLOOKUP Yh(strlit "htab_copy")=Some([(strlit "t",One)],(Yi guestFn_htab_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ydi8 {F}(s t:state 64 F)hp row:Ybd s hp row ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Ybd t hp row.
Proof.
intros(Base&Width&Wide&Content)D End Mem;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA s t hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl D End).
intros;now rewrite Mem.
Qed.
Local Lemma Ydi9 {F} k sh f args tail(s caller:state 64 F)target:target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)s target caller ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let u:=set_var k val(set_locals(locals s)z)in
lreach(DecCall k sh f args tail)s tail u/\lreach tail u target caller.
Proof.
intros Diff Visit;destruct(lreach_first _ _ _ _ Visit)as[(Eq&_)|(q&u&Edge&Tail)];[contradiction|].
inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[exact(lrs _ _ _ _ _ _(lr0 _ _)Edge)|eassumption]]].
Qed.
Theorem YdiA(strong:bool) {F}(s caller:state 64 F)hp row bs target:
(if strong then YCU s row else True) ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ybd s hp row ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72(Yx row) ->target<>Yi guestFn_compute_state_root ->lreach(Yi guestFn_compute_state_root)s target caller ->exists u copied stop,Yx copied=hp/\Yau copied=Yau row/\Ya u(strlit "cache")hp/\
mapped u/\Yo u stop/\aligned 3 stop/\w2n stop<=w2n Yz/\Ybd u stop copied/\(if strong then YCU u copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\lreach(Yi guestFn_compute_state_root)s YDN u/\lreach YDN u target caller.
Proof.
intros Link M H Al L Ready Bs[Dom Slot]Inside Visit.
assert(Arg:eval s(Ya9(strlit "bs")72)=Some(ValWord(Yx row))).
{ unfold Ya9;cbn[eval];rewrite(YdC _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yj in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(Ydi9 _ _ _ _ _ s caller target Inside Visit)as(body&ls&rt&val&z& (vs&Args&Lookup&_) &Body&Step&Tail).
change(OPT_MMAP(eval s)[Ya9(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ copy_decl Lookup)as(q& [= <-] &T& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:Ybd en hp row)by exact(Ydi8 s en hp row Ready eq_refl eq_refl eq_refl).
assert(Len:if strong then YCU en row else True).
{ destruct strong;[exact(proj2(YhF s en hp row eq_refl eq_refl eq_refl(conj Ready Link)))|exact Logic.I]. }
destruct(Ydi7 strong en z hp row val M Ren H Al L T Body Len)as(keys&nodes&ord&stop& -> &Hz&Az&Limit&Rc&Journal&Old).
set(u:=set_var(strlit "cache")(ValWord hp)(set_locals(locals s)z))in*.
exists u,(Ydi3 row hp keys nodes ord),stop;split;[reflexivity|split;[reflexivity|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(J:if strong then YCU u(Ydi3 row hp keys nodes ord)else True).
{ destruct strong;[exact(proj2(YhF z u stop _ eq_refl eq_refl eq_refl(conj Rc Journal)))|exact Logic.I]. }
exact(conj(YQ _ _ _ _ Body M)(conj Hz(conj Az(conj Limit(conj(Ydi8 z u stop _ Rc eq_refl eq_refl eq_refl)(conj J(conj Old(conj Step Tail)))))))).
Qed.
Import Qd0.
Lemma YdiB {F}(u s:state 64 F)hp q:Ya u(strlit "cache")hp ->lreach YDN u q s ->Ya s(strlit "cache")hp.
Proof.
intros Addr Site;unfold Ya;rewrite(YiR(strlit "cache")YDN u q s ltac:(vm_compute;reflexivity)Site);exact Addr.
Qed.
Lemma YdiC {F}(s:state 64 F)hp row base bytes word:Ybd s hp row ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yx row) ->YB base bytes word ->YdhX hp row word.
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Low Size Early Word.
exists base,bytes;split;[exact Low|split;[exact Size|split;[lia|split;[|exact Word]]]].
unfold YnJ,YV;repeat split;left;lia.
Qed.
End Qakw.
Module QhC.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdN Qbu Qds Qir QJ Qaf Qao Qbn Qah QN SiteTracker QfN QaU QDU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yqe(p:prog 64):bool:=match p with|Skip|Assign Local _ _|panLang.Return _|Raise _ _=>true|_=>false
end.
Definition Yhn {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop)site f args:=forall s body ls rt r t,lreach root start site s ->P s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->P t.
Lemma Ytu {F} root(start:state 64 F)P site f args:YcF root start P site f args ->Yhn root start P site f args.
Proof.
intros Frame s body ls rt r t At.
exact(Frame s body ls rt r t(Yac _ _ _ _ At)).
Qed.
Section LexicalInvariant.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis code_start:code start=Yh.
Variable callee:funname->bool.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->Yhn root start P p f args.
Local Definition YwE p:=forall s r t,lreach root start p s ->P s ->evaluate(p,s)=(r,t) ->YaX r ->P t.
Local Lemma YdiD p:Yqe p=true ->YwE p.
Proof.
intros Check s r t At Own Run _.
assert(Read:YlJ(fun _=>false)p=true).
{ destruct p;cbn[Yqe]in Check;try discriminate Check;cbn[Qah.YlJ Qac.YlJ];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false)).
{ unfold read_env;intros f Impossible;discriminate Impossible. }
exact(same s t(Yf7 _ NoCalls p Read s t r(Yc2 _ _ _ _ code_start At)Run)Own).
Qed.
Local Lemma YdiE g p:ordinary_with_bytes p=true ->YwE p ->YwE(While g p).
Proof.
intros Safe Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection Run as<- <-;contradiction].
destruct(negb _)eqn:On;[|injection Run as<- <-;exact Own].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(lrs _ _ _ _ _ _ At(l_wbody g p s w G Nz Tick))as Inside.
pose proof(same s(dec_clock s)eq_refl Own)as Entry.
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(YfT p Safe _ _ _ B)as Ord;destruct v;try contradiction;injection Run as<- <-;exact(Body _ _ _ Inside Entry B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in*;lia).
exact(IH(clock u)L u eq_refl r t(lrs _ _ _ _ _ _ At(l_wnext g p s w None u G Nz Tick B(or_introl eq_refl)))
(Body _ _ _ Inside Entry B Logic.I)Run Flow).
Qed.
Local Lemma YdiF key sh f args p:Yhn root start P(DecCall key sh f args p)f args ->YwE p ->YwE(DecCall key sh f args p).
Proof.
intros Call Tail s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[o v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont key sh f args p s body ls rt value u Enter B A C))as AtNext.
apply(same v);[reflexivity|].
exact(Tail next o v AtNext(same u next eq_refl(Call _ _ _ _ _ _ At Own Enter B Logic.I))Post Flow).
- injection Run as<- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.
Local Lemma YdiG dst f args:local_destination dst=true ->Yhn root start P(panLang.Call(Some(dst,None))f args)f args ->YwE(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Call s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
pose proof(Call _ _ _ _ _ _ At Own Enter B Logic.I)as Frame.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in Run;injection Run as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Frame)end.
- injection Run as<- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.
Local Lemma YdiH p:YeN Yqe callee p=true ->YwE p.
Proof.
induction p.
all:cbn[YeN Yqe].
all:try lazymatch goal with|- false=true ->_=>intro Check;discriminate Check end.
all:try lazymatch goal with|- true=true ->YwE ?leaf=>intro Check;exact(YdiD leaf Check)end.
all:try lazymatch goal with|- context[match ?place with Local=>_|Global=>_ end] =>destruct place;intro Check;[apply YdiD;reflexivity|discriminate Check]end.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as<- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+injection Run as<- <-;exact(IHp1 A s _ u Left Own L Flow).
+exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K&B);apply YdiE;[exact K|auto].
- lazymatch goal with|- (match ?kind with _=>_ end)=true ->_=>destruct kind as[[dst[handler|]]|]end.
+intro Check;discriminate Check.
+rewrite andb_true_iff;intros(L&K).
apply YdiG;[exact L|apply calls;[exact K|split;reflexivity]].
+intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K&Q);apply YdiF;[apply calls;[exact K|split;reflexivity]|auto].
Qed.
Theorem YdiI q t:YeN Yqe callee root=true ->P start ->lreach root start q t ->P t.
Proof.
intros Check Init At.
assert(Both:YeN Yqe callee q=true/\P t).
{ induction At as[|p s q t At(Q&Own)Edge];[auto|].
destruct Edge;cbn[YeN Yqe]in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(YdiH p A s None u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[YeN Yqe];now rewrite Ord,B|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+exact(YdiH p B(dec_clock s)None u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl Own)H2 Logic.I).
+pose proof(YfT p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args q)f args Ready(conj eq_refl eq_refl)s body ls rt(Some(panSem.Return val))u At Own H H0 Logic.I). }
exact(proj2 Both).
Qed.
End LexicalInvariant.
End QhC.
Module Qakx.
Import Base Classical.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax SiteTracker Qd0 QJ Qaf Qao QN QT.
Local Definition YdiJ:=Yi guestFn_compute_state_root.
Local Definition no_mark(_:prog 64):=false.
Local Definition YdiK:=fun f=>negb(existsb(fun g=>bool_decide(f=g))(map strlit["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).
Local Definition YdiL(p:prog 64):bool:=match allcalls(strlit "mpt_from_witness")p with[]=>true|_=>false end.
Local Definition YdiM(d:funname*(list(varname*shape)*(prog 64*shape))) :=negb(YdiK(fst d)) ||YdiL(fst(snd(snd d))).
Local Example replay_call_closure:forallb(YaG no_mark YdiK)(functions guestAst)=true/\
excludes_site no_mark YdiK YdiJ=true/\
forallb YdiM(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst.
Local Lemma YdiN f ps p sh:FLOOKUP Yh f=Some(ps,(p,sh)) ->YdiK f=true ->allcalls(strlit "mpt_from_witness")p=[].
Proof.
intros Lookup Allowed.
unfold Yh in Lookup;rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)(proj2(proj2 replay_call_closure))_ Find)as Pass.
unfold YdiM in Pass;cbn[fst snd]in Pass;rewrite Allowed in Pass.
unfold YdiL in Pass.
destruct(allcalls(strlit "mpt_from_witness")p)eqn:Calls;[reflexivity|discriminate Pass].
Qed.
Local Opaque evaluate Yh.
Theorem YdiO {F}(en site:state 64 F)q args:code en=Yh ->reached YdiJ en q site ->YN q(strlit "mpt_from_witness")args ->lreach YdiJ en q site.
Proof.
intros Code Visit Here.
destruct(YNo _ _ _ _ Visit)as[Local|(p&s&f&actual&b&ls&sh&Route&Call&Enter&Path)];[exact Local|].
destruct replay_call_closure as(Closed&Base&_).
assert(Safe:forall p u,reached YdiJ en p u ->excludes_site no_mark YdiK p=true).
{ intros cmd u Trace;induction Trace;[exact Base|].
exact(YDu _ _ Closed _ _ _ _(YP _ _ Code _ _ Trace)H IHTrace). }
pose proof(Safe _ _ Route)as Pass.
assert(Allowed:YdiK f=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[<- _];try destruct o as[[dst[[tag[key handler]]|]]|];cbn[excludes_site no_mark negb]in Pass;repeat rewrite andb_true_iff in Pass;tauto. }
destruct Enter as(vs&_&Lookup&_).
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ Route)in Lookup.
destruct(FLOOKUP Yh f)as[[ps[body ret]]|]eqn:Found;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(YfF _ _ _ _ _ _ Path Here)as Mentioned.
rewrite(YdiN f ps body ret Found Allowed)in Mentioned.
contradiction.
Qed.
End Qakx.
Module Qaky.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhC QdN Qbu Qakx SiteTracker Qao QJ Qaf Qah QN QU QT QaS.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition YdiP(f:funname):bool:=List.existsb(fun name=>bool_decide(f=name))(List.map strlit["htab_copy";"htab_new";"htab_item";"htab_has";"htab_set";"ws_storage_root_of";
"mpt_from_witness";"alloc";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";
"memcpy";"mpt_set";"mpt_root";"ws_get_account_optional";"htab_get";
"encode_account";"cache_get_root"]).
Example replay_invariant_checked:YeN Yqe YdiP replay_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yp4 {F}(en:state 64 F)(ws:word 64)(hi:N)(s:state 64 F):Prop:=YaJ(w2n ws)(globals s) /\
forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory en a.
Lemma YdiQ {F}(en s t:state 64 F)ws hi:Yy t=Yy s ->Yp4 en ws hi s ->Yp4 en ws hi t.
Proof.
intros Frame Own;unfold Yp4.
rewrite(f_equal fst Frame:memory t=memory s),(f_equal snd Frame:globals t=globals s).
exact Own.
Qed.
Definition YdiR {F}(en:state 64 F)ws hi:Prop:=forall p f args,YdiP f=true ->YN p f args ->Yhn replay_body en(Yp4 en ws hi)p f args.
Theorem YdiS {F}(en site:state 64 F)ws hi q args:code en=Yh ->YaJ(w2n ws)(globals en) ->YdiR en ws hi ->reached replay_body en q site ->YN q(strlit "mpt_from_witness")args ->Yp4 en ws hi site.
Proof.
intros Code Alloc Calls At Here.
pose proof(YdiO en site q args Code At Here)as Local.
refine(YdiI replay_body en(Yp4 en ws hi)
(fun s t Frame Own=>YdiQ en s t ws hi Frame Own)Code YdiP Calls q site _ _ Local).
- exact replay_invariant_checked.
- exact(conj Alloc(fun _ _ _=>eq_refl)).
Qed.
End Qaky.
Module Qakz.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qakk QbI QaB Qac QaN QJ Qaf QN QT QU QQ QaZ Qae Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YdiT {F}(s t:state 64 F)key de se tail hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->evaluate(DecCall key One(strlit "alloc")[de]
(Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->exists n u last,eval s de=Some(ValWord n) /\
mapped u/\Yo u(Yab hp n) /\w2n hp+w2n n<=w2n(Yab hp n) /\
w2n(Yab hp n)<=w2n Yz/\
globals u=(globals s|+ (strlit "heap_ptr",ValWord(Yab hp n))) /\
locals u=(locals s|+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Map Heap Limit Size Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(args&body&ls&sh&value&allocated&done_&Args&Lookup&Alloc&After& ->).
rewrite(proj1 Map)in Lookup.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew Lookup)as(n& -> &Nloc& ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as<-;exact E. }
destruct(YdU(set_locals ls(dec_clock s))allocated n value(proj1 Map)Nloc Alloc)as(p&Old&Space&Top& -> &Memory&Globals).
change(Yo s p)in Old;unfold Yo in Old,Heap;rewrite Heap in Old;injection Old as<-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in*.
destruct(YaD(discard "memcpy"[Var Local key;se;de])tail before done_ ret
eq_refl After)as(u&Copy&TailRun).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(YdhV before u _ _ _ hp n Mb Destination Length ltac:(lia)Copy)as(Frame&Writes).
assert(Gu:globals u=(globals s|+ (strlit "heap_ptr",ValWord(Yab hp n))))by exact(eq_trans Frame Globals).
exists n,u,done_;split;[exact Nval|split;[exact(YQ _ _ _ _ Copy Mb)|split]].
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[exact Space|split;[exact Top|split;[exact Gu|]]].
split.
+rewrite(YhL _ _ _ _ Copy);reflexivity.
+split;[|exact(conj TailRun eq_refl)].
intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
Qed.
End Qakz.
Module Qal0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakz QU QT QN Qaf QJ Qac QQ QaB QaY Qdd QZ QaL Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition YdiU off key:prog 64:=Store(Op asm.Add[Var Local(strlit "n");Const(n2w off)])(Var Local(strlit key)).
Local Lemma YdiV {F}(s t:state 64 F)base off key:mapped s ->Ya s(strlit "n")base ->w2n base+off<dimword 64 ->evaluate(YdiU off key,s)=(None,t) ->mapped t/\globals t=globals s/\locals t=locals s/\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Map N Fit Run.
split;[exact(YQ _ _ _ _ Run Map)|].
destruct(Ybl _ _ _ _ Run)as(Local&Global).
split;[exact Global|split;[exact Local|]].
intros a Older.
eapply(Yr6 s t _ _(base+n2w off)%w(w2n base)Map);[| |exact Run|lia].
- cbn[eval OPT_MMAP];rewrite N.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite Yq by exact Fit;lia.
Qed.
Local Definition YdiW stride:exp 64:=Panop Mul[Op asm.Add[Var Local(strlit "nodecap");Const(n2w 1)];stride].
Local Ltac copy_length_same:=intros z value;cbn[YdiW eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Theorem YdiX {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->exists next,ret=ValWord hp/\Yo t next/\w2n hp+88<=w2n next<=w2n Yz/\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Heap Limit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cap&finished1&_&Body1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body1)as(stride&finished2&_&Body2& ->).
set(en:=set_var(strlit "stride")stride(set_var(strlit "nodecap")cap s))in*.
destruct(YdiT en finished2(strlit "n")(Const(n2w 88))_ _ hp ret Map Heap Limit
ltac:(copy_length_same)Body2)as(n0&header&last0&N0&Mh&Hh&G0&C0&Gh&Lh&Wh&Rest0&Exit0).
change(Some(ValWord(n2w 88:word 64))=Some(ValWord n0))in N0;injection N0 as<-.
set(hp1:=Yab hp(n2w 88))in*.
change(w2n(n2w 88:word 64))with 88 in G0.
assert(Header:Ya header(strlit "n")hp)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct(YdiT header last0(strlit "keys")(YdiW(Var Local(strlit "stride")))_ _ hp1 ret Mh Hh C0
ltac:(copy_length_same)Rest0)as(n1&keys&last1&_&Mk&Hk&G1&C1&Gk&Lk&Wk&Rest1&Exit1).
set(hp2:=Yab hp1 n1)in*.
assert(HkN:Ya keys(strlit "n")hp)by(unfold Ya;rewrite Lk,FLOOKUP_UPDATE;exact Header).
destruct(YaD(YdiU 32 "keys")_ keys last1 ret eq_refl Rest1)as(keys_written&PutK&Follow1).
destruct(YdiV keys keys_written hp 32 "keys" Mk HkN ltac:(pose proof(w2n_lt hp1);lia)PutK)as(Mk' &Gk' &Lk' &Wk').
assert(Hk':Yo keys_written hp2)by(unfold Yo;now rewrite Gk').
destruct(YdiT keys_written last1(strlit "nodes")(YdiW(Const(n2w 32)))_ _ hp2 ret Mk' Hk' C1
ltac:(copy_length_same)Follow1)as(n2&nodes&last2&_&Mn&Hn&G2&C2&Gn&Ln&Wn&Rest2&Exit2).
set(hp3:=Yab hp2 n2)in*.
assert(HnN:Ya nodes(strlit "n")hp)by(unfold Ya;rewrite Ln,FLOOKUP_UPDATE,Lk';exact HkN).
destruct(YaD(YdiU 40 "nodes")_ nodes last2 ret eq_refl Rest2)as(nodes_written&PutN&Follow2).
destruct(YdiV nodes nodes_written hp 40 "nodes" Mn HnN ltac:(pose proof(w2n_lt hp1);lia)PutN)as(Mn' &Gn' &Ln' &Wn').
assert(Hn':Yo nodes_written hp3)by(unfold Yo;now rewrite Gn').
destruct(YdiT nodes_written last2(strlit "order")(YdiW(Const(n2w 8)))_ _ hp3 ret Mn' Hn' C2
ltac:(copy_length_same)Follow2)as(n3&order&last3&_&Mo&Ho&G3&C3&Go&Lo&Wo&Rest3&Exit3).
set(hp4:=Yab hp3 n3)in*.
assert(HoN:Ya order(strlit "n")hp)by(unfold Ya;rewrite Lo,FLOOKUP_UPDATE,Ln';exact HnN).
destruct(YaD(YdiU 48 "order")_ order last3 ret eq_refl Rest3)as(order_written&PutO&Finish).
destruct(YdiV order order_written hp 48 "order" Mo HoN ltac:(pose proof(w2n_lt hp1);lia)PutO)as(Mo' &Go' &Lo' &Wo').
assert(LastN:Ya order_written(strlit "n")hp)by(unfold Ya;rewrite Lo';exact HoN).
change(evaluate(panLang.Return(Var Local(strlit "n")),order_written)=(Some(panSem.Return ret),last3))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body eval]in Finish;rewrite LastN in Finish.
assert(Last:ret=ValWord hp/\Yl last3=Yl order_written).
{ destruct(_<=?_)in Finish;[|discriminate Finish].
injection Finish as<- <-;split;reflexivity. }
destruct Last as(Returned&Exit4).
assert(Frame:Yl last0=Yl last3).
{ rewrite Exit1,Exit2,Exit3;reflexivity. }
exists hp4;split;[exact Returned|split].
- unfold Yo;change(FLOOKUP(globals(Yl finished2))(strlit "heap_ptr")=Some(ValWord hp4)).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)(strlit "heap_ptr")=Some(ValWord hp4)).
now rewrite Go'.
- split;[lia|split].
+intros key Other.
change(FLOOKUP(globals(Yl finished2))key=FLOOKUP(globals s)key).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)key=FLOOKUP(globals s)key).
rewrite Go',Go,FLOOKUP_UPDATE,Gn',Gn,FLOOKUP_UPDATE,Gk',Gk,FLOOKUP_UPDATE,Gh,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[Same|Apart];[congruence|reflexivity].
+intros a Older.
change(memory(Yl finished2)a=memory s a);rewrite Exit0,Frame,Exit4.
change(memory order_written a=memory s a).
rewrite Wo',Wo,Wn',Wn,Wk',Wk,Wh by lia;reflexivity.
Qed.
End Qal0.
Module Qal1.
Import Base.
Import Ast.
Import QT.
Definition YdiY(local:bool):=if local then Yi guestFn_ws_get_account_optional else Yi guestFn_compute_state_root.
End Qal1.
Module Qal2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaky Qbu QaEo Qal0 QaS QlD QbH QbI Qfb QaU QQ QT QN QJ Qaf Qab Qad Qaw Qae QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition YdiZ(f:funname):bool:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "htab_new") ||bool_decide(f=strlit "htab_copy").
Lemma Ydia f:YdiZ f=true ->f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "htab_copy".
Proof.
unfold YdiZ;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec;tauto.
Qed.
Lemma Ydib f:YdiZ f=true ->YeH f=true.
Proof.
intros IsAllocator;destruct(Ydia f IsAllocator)as[H|[H|H]];subst f;vm_compute;reflexivity.
Qed.
Lemma Ydic {F}(s t:state 64 F)f vs pc ls sh hp ret:YdiZ f=true ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->lookup_code Yh f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Name M Heap Limit Lookup Run.
destruct(Ydia f Name)as[Alloc|[New|Copy]];subst f.
- destruct(Yd2 _ _ _ _ _ _ _ _ Yew Lookup)as(bytes&_&Input& ->).
destruct(YdU(set_locals ls(dec_clock s))t bytes ret(proj1 M)Input Run)as(old&Old&Grow&Max&_&Mem&G).
change(Yo s old)in Old;unfold Yo in Old,Heap;rewrite Heap in Old;injection Old as<-.
split.
+exists(Yab hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Grow Limit);lia].
+intros a _;exact(f_equal(fun m=>m a)Mem).
- assert(Decl:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
split.
+eapply(Y2v(set_locals ls(dec_clock s))t(Yi guestFn_htab_new)_(w2n hp)).
*vm_compute;reflexivity.
*exact M.
*exists hp;exact(conj Heap(conj(N.le_refl _)Limit)).
*exact Run.
*right;exists ret;reflexivity.
+exact(YbnA(set_locals ls(dec_clock s))t hp ret M Heap Limit Run).
- assert(Decl:FLOOKUP Yh(strlit "htab_copy")=Some([(strlit "t",One)],(Yi guestFn_htab_copy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YdiX(set_locals ls(dec_clock s))t hp ret M Heap Limit Run)as(next&_&Next&(Room&Max) &_&Words).
split;[exists next;split;[exact Next|lia]|exact Words].
Qed.
Import Qal1.
Theorem Ydid {F}(local:bool)(en:state 64 F)ws hi q f args:mapped en ->YdiZ f=true ->YcF(YdiY local)en(Yp4 en ws hi)q f args.
Proof.
intros Map Name s pc ls sh r t At((hp&Heap&Fit&Limit) &Words)Entry Run Flow.
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct r as[[| | | |ret|tag value|evt]|];cbn[Yaf]in Flow;try contradiction.
- destruct Entry as(vs&_&Lookup&_);rewrite(proj1 M)in Lookup.
destruct(Ydic s t f vs pc ls sh hp ret Name M Heap Limit Lookup Run)as((next&Next&Grow&Max) &Keep).
split;[exists next;split;[exact Next|lia]|].
intros a Low High;rewrite Keep by lia;exact(Words a Low High).
- subst tag.
pose proof(Yr4 s f args pc ls sh(proj1 M)Entry(Ydib f Name))as Quiet.
exact(False_rect _(YjE(pc,set_locals ls(dec_clock s)) (proj1 M)Quiet _ _ Run value eq_refl)).
Qed.
Theorem Ydie {F}(en:state 64 F)ws hi q f args:mapped en ->YdiZ f=true ->YcF replay_body en(Yp4 en ws hi)q f args.
Proof. exact(Ydid false en ws hi q f args). Qed.
End Qal2.
Module Qal3.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaky Qbu Qou Qih Qac Qah QT QN QJ Qaf.
Local Opaque evaluate Yh.
Local Abbreviation replay_body:=(Yi guestFn_compute_state_root).
Definition Ydif(f:funname):bool:=List.existsb(fun name=>bool_decide(f=name))(List.map strlit["htab_item";"htab_has";"htab_get";"u256_is_zero"]).
Local Definition Ydig(f:funname):bool:=bool_decide(f=strlit "htab_find_leaf") ||bool_decide(f=strlit "memeq").
Local Lemma Ydih {F}:@Ya8f F _(fun s=>s)Ydig.
Proof.
intros f IsLookup;apply orb_true_iff in IsLookup as[Leaf|Equal];apply bool_decide_spec in Leaf||apply bool_decide_spec in Equal.
- subst f;eapply(Yaec _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);
[vm_compute;reflexivity|exact YyQ].
- subst f;eapply(Yaec _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);
[vm_compute;reflexivity|exact Y09].
Qed.
Local Lemma Ydii {F}:@Ya8f F _(fun s=>s)Ydif.
Proof.
intros f Check;unfold Ydif in Check;cbn[List.map List.existsb]in Check.
repeat rewrite orb_true_iff in Check.
destruct Check as[Item|[Has|[Get|[Zero|Impossible]]]];try discriminate Impossible.
all:match goal with H:bool_decide(?actual=_)=true|-_=>apply bool_decide_spec in H;subst actual end.
- eapply(Yaec _[(strlit "t",One);(strlit "ordinal",One)]guestFn_htab_item(Comb[One;One;One]));
[vm_compute;reflexivity|apply YHK;vm_compute;reflexivity].
- eapply(Yaec _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One);
[vm_compute;reflexivity|].
exact(@YCt F _(fun s=>s)Ydig Ydih(Yi guestFn_htab_has)ltac:(vm_compute;reflexivity)).
- eapply(Yaec _[(strlit "t",One);(strlit "key",One)]guestFn_htab_get(Comb[One;One]));
[vm_compute;reflexivity|].
exact(@YCt F _(fun s=>s)Ydig Ydih(Yi guestFn_htab_get)ltac:(vm_compute;reflexivity)).
- eapply(Yaec _[(strlit "a",Comb[One;One;One;One])]guestFn_u256_is_zero One);
[vm_compute;reflexivity|apply YHK;vm_compute;reflexivity].
Qed.
Theorem Ydij {F}(s t:state 64 F)f vs body ls rt r:code s=Yh ->Ydif f=true ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yy t=Yy s.
Proof.
intros Code Reader Lookup Run;rewrite Code in Lookup.
exact(f_equal(@Yy F)
(Ydii f Reader vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)).
Qed.
Theorem Ydik {F}(en:state 64 F)ws hi q f args:code en=Yh ->Ydif f=true ->YcF replay_body en(Yp4 en ws hi)q f args.
Proof.
intros Code Reader s pc ls sh r t At Own(vs&Args&Lookup&Time)Run _.
pose proof(YP _ _ Code _ _ At)as C;rewrite C in Lookup.
pose proof(Ydii f Reader vs pc ls sh Lookup(set_locals ls(dec_clock s))t r C Run)as Eq.
apply(YdiQ en s t ws hi);[exact(f_equal(@Yy F)Eq)|exact Own].
Qed.
End Qal3.
Module Qal4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qakm Qakw Qal2 Qal3 Qcp QeQ Qas QaI QaS Qbh QJ QyJ Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Ydil {F}(s t:state 64 F)hp row stop:YaP s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YZ row b n ->YB b n a ->memory t a=memory s a) ->YaP t stop row.
Proof. intros R H D B Fm;exact(YdhZ t hp stop row(Yeq s t hp row R D B Fm)H). Qed.
Lemma Ydim {F}(s t:state 64 F)hp row stop:YaP s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaP t stop row.
Proof.
intros R Grow D Byte Same;apply(Ydil s t hp row stop R Grow D Byte).
intros b n a Seg Cell;destruct(proj1 R)as(Base&Width&Wide&Content).
destruct(Ycw s hp _ _ _ _ Content Base Wide b n Seg)as(_&_&Top).
apply Same;unfold YB in Cell;lia.
Qed.
End Qal4.
Module Qal5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw Qef QaE4 Qdi QaI Qas Qa3 Qfh Qs1 QZ QaL QjQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem Ydin {F}(en t:state 64 F)fence row ordinal key value:Ybd en fence row ->Ya en(strlit "t")(Yx row) ->Ya en(strlit "ordinal")ordinal ->evaluate(Yi guestFn_htab_item,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;value])),t) ->w2n key+Yau row+7<=w2n fence.
Proof.
intros(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bounds&Shape)T O Run.
destruct Lay as((_&NR&_) &_&KN&Pc&Size&_&Str&K&_&Count&Ord).
destruct(Ybkj _ _ _ _ _ _ T O Count Run)as[Bad|(Ix&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(Pos&root&tag& (_&_&_&_&_&_&_&_&Rows) &_)];[change(w2n ordinal<0)in Ix;lia|].
destruct(Rows ordinal Ix)as(leaf&Read&Alive);pose proof(Bounds leaf Alive)as Bound.
destruct(Ybkg _ _ _ _ _ _ _ _ _ T O K Str Ord Read Tail)as(v&Eq);injection Eq as ->_.
rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq.
- pose proof(N.mul_le_mono_r _ _(table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _(proj2 Bound)(proj2 Nx))));nia.
- pose proof(w2n_lt fence);pose proof(N.mul_le_mono_r _ _(table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _(proj2 Bound)(proj2 Nx))));nia.
Qed.
End Qal5.
Module Ql3.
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
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma store_step {F} de ve(s t:state 64 F)r:evaluate(panLang.Store de ve,s)=(r,t) ->
(r=Some Error/\t=s) \/(r=None/\exists dst v m,eval s de=Some(ValWord dst) /\eval s ve=Some v/\
mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m/\t=set_memory m s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[[[dst]| |]|]eqn:D;try(left;injection E as<- <-;split;reflexivity).
destruct(eval s ve)as[v|]eqn:V;[|left;injection E as<- <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|left;injection E as<- <-;split;reflexivity].
right;injection E as<- <-;split;[reflexivity|exists dst,v,m;auto].
Qed.
 
Lemma ev_store {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(Yfs(strlit "ev")k)ve,s)=(r,t) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->48<=k ->k+8<=232 ->YH ev ->hcell ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YdC s _ ev k Ev)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
destruct(YdKB ev a Ha)as(j& -> &J).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
apply(YCn _ _ _ _ _ _(YdKC ev j k(flatten(ValWord w))Fr J ltac:(right;left;rewrite(eq_refl:flatten(ValWord w)=[panSem.Word w]);cbn[length];change(N.of_nat 1)with 1;lia))M).
Qed.
Lemma Ydio {F} x f args(s w:state 64 F):evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(None,w) ->exists b ls rt v z,entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
w=set_var x v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
exists b,ls,rt,v,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Lemma YLp {F} p q(s t:state 64 F)res:evaluate(Seq p q,s)=(Some res,t) ->evaluate(p,s)=(Some res,t) \/exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(Some res,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[left;injection E as -> ->;reflexivity|right;exists m;auto].
Qed.
Lemma Ydip {F} ex(s t:state 64 F)r:evaluate(panLang.Return ex,s)=(r,t) ->memory t=memory s/\r<>None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat(match type of E with context[match ?x with _=>_ end]=>destruct x end);injection E as<- <-;split;try reflexivity;discriminate.
Qed.
Lemma Ydiq {F}(x:state 64 F)k w:FLOOKUP(locals x)k=Some(ValWord w) ->forall v,eval x(Var Local k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as<-;eexists;reflexivity. Qed.
Lemma Ydir {F}(x:state 64 F)k w:FLOOKUP(globals x)k=Some(ValWord w) ->forall v,eval x(Var Global k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as<-;eexists;reflexivity. Qed.
Lemma YV0 {F}(x:state 64 F)c:forall v,eval x(Const c)=Some v ->exists w',v=ValWord w'.
Proof. intros v V;cbn[eval]in V;injection V as<-;eexists;reflexivity. Qed.
 
Theorem Ydis {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->Yj s ev 144=panSem.Word rd ->Yj s ev 216=panSem.Word cp ->w2n rd+w2n cp<=w2n rec ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Ha.
pose proof(YdON ev rec a Fr B Ha)as Up;pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yi in E;cbn[guestFn_set_retdata body]in E.
destruct(YLp _ _ _ _ _ E)as[E1|(m&E1&E2)].
-  
apply YcI8 in E1.
destruct(YLp _ _ _ _ _ E1)as[Es|(m1&Es&E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(Ydir _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(Ydir _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YLp _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YLp _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(Ydip _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(YdPW _ _ _ _ E1)as(g1&_& [(_&Ex)|(_& ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(Ydip _ _ _ _ Ex3)as(_&N);exact(N eq_refl). }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv&u1&Ecv&E3& ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv&u2&Edv&E4& ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !Yti by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite Yti by discriminate;exact(YnN _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(YnN _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yh)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaD in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yh/\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(YdPW _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1&Eac&Est).
destruct(Ydio _ _ _ _ _ Eac)as(ba&lsa&rta&va&za&Ena&Eba& ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(YdOO x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp& -> &Bd).
assert(Dal:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yo3 x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(YdU en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yh)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite Yti by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(YnN _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yh)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2&Es1&Es2).
destruct(ev_store 144 _ _ _ _ _ a Es1 Evm(Ydiq _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&L2&G2' &C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store 216 _ _ _ _ _ a Es2 Evm2(Ydiq _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&L3&G3&C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in*;lia].
- pose proof(YdPY asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw&Cw&Evw&Lnw&d&Ldw&Bdw).
eapply YaD in E6;[|vm_compute;reflexivity];destruct E6 as(w2&Em&E7).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Av:YdOL w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as<-;injection A3 as<-.
rewrite Dw in*;split;[lia|split;[lia|right;lia]]. }
pose proof(YdPZ w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm&_&Lkm&_);rewrite Cw in Lkm.
rewrite(Ybx(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YLp _ _ _ _ _ E7)as[Es|(m4&Es&Er)];
[destruct(ev_store 152 _ _ _ _ _ a Es Evw2(Ydiq _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es Evw2(Ydiq _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_&M4&_).
destruct(Ydip _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
 
Theorem Ydit {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->evaluate(Yi guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yi in E;cbn[guestFn_set_retdata body]in E.
destruct(YLp _ _ _ _ _ E)as[E1|(m&E1&E2)].
- apply YcI8 in E1.
destruct(YLp _ _ _ _ _ E1)as[Es|(m1&Es&E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(Ydir _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(Ydir _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YLp _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YLp _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YV0 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(Ydip _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(YdPW _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z&_)]).
+destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(Ydip _ _ _ _ Ex3)as(_&N);exact(N eq_refl).
+cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as<-;vm_compute in Z;discriminate Z.
Qed.
End Ql3.
Module Qy1.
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
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
 
 
Lemma Ydiu {F} root(e u:state 64 F)q args c:map(fun a=>nth_error a 1)(allcalls(strlit "keccak256")root)=[Some(Const(n2w c))] ->c+136<dimword 64 ->lreach root e q u ->YN q(strlit "keccak256")args ->forall vs n,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 1=Some(ValWord n) ->w2n n+136<dimword 64.
Proof.
intros M Fit R Here vs n Av N1.
pose proof(YdPc _ _ e u q args 1 _ vs _ R Here M Av N1)as E1;cbn[eval]in E1;injection E1 as<-.
rewrite w2n_n2w,N.mod_small;lia.
Qed.
 
 
Section OTracker.
Variable tgt:funname.
Variable pos:nat.
Definition Ydiv(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=tgt)then match nth_error args pos with|Some(Var Local x)=>cmem x 32 env|Some(Op asm.Add[Var Local x;Const c])=>cmem x(w2n c+32)env|_=>false end else true.
Fixpoint ob(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>ob env a&&ob(ck(fun k=>keeps_local k a)env)b|If _ a b=>ob env a&&ob env b|While _ b=>ob(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>ob(ck(neqv y)env)b|DecCall y _ f args b=>Ydiv env f args&&ob(cbdc y f args env)b|panLang.Call o f args=>Ydiv env f args&&match o with Some(_,Some(_,(key,h)))=>ob(ck(neqv key)env)h|_=>true end|_=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
End OTracker.
 
End Qy1.
