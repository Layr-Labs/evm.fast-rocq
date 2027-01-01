From Candidate Require Import ProofBatch0064 ProofBatch0122 ProofBatch0090 ProofBatch0092 ProofBatch0091 ProofBatch0082 ProofBatch0053 ProofBatch0003 ProofBatch0120 ProofBatch0014 ProofBatch0018 ProofBatch0065 ProofBatch0058 ProofBatch0044 ProofBatch0000 ProofBatch0021 ProofBatch0035 ProofBatch0039 ProofBatch0004 ProofBatch0089 ProofBatch0007 ProofBatch0116 ProofBatch0119 ProofBatch0121 ProofBatch0024 ProofBatch0001 ProofBatch0002 ProofBatch0067 ProofBatch0081 ProofBatch0054 ProofBatch0117 ProofBatch0118 ProofBatch0023 ProofBatch0066 ProofBatch0034 ProofBatch0069 ProofBatch0013 ProofBatch0022 ProofBatch0025 ProofBatch0046 ProofBatch0083 ProofBatch0084 ProofBatch0063 ProofBatch0057 ProofBatch0045 ProofBatch0103 ProofBatch0108 ProofBatch0006 ProofBatch0059 ProofBatch0073 ProofBatch0043 ProofBatch0036 ProofBatch0009 ProofBatch0062 ProofBatch0070 ProofBatch0012 ProofBatch0085 ProofBatch0077 ProofBatch0056 ProofBatch0040 ProofBatch0047 ProofBatch0010 ProofBatch0011 ProofBatch0055 ProofBatch0086 ProofBatch0098 ProofBatch0096 ProofBatch0100 ProofBatch0095 ProofBatch0080 ProofBatch0028 ProofBatch0051 ProofBatch0078 ProofBatch0099 ProofBatch0088 ProofBatch0072 ProofBatch0032 ProofBatch0038 ProofBatch0075 ProofBatch0026 ProofBatch0097 ProofBatch0107 ProofBatch0110 ProofBatch0037 ProofBatch0076 ProofBatch0101 ProofBatch0087 ProofBatch0029 ProofBatch0008 ProofBatch0074 ProofBatch0019 ProofBatch0005 ProofBatch0041 ProofBatch0052 ProofBatch0060 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0049 ProofBatch0030 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0061 ProofBatch0071 ProofBatch0093 ProofBatch0102 ProofBatch0111 ProofBatch0114 ProofBatch0094.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Arith.Wf_nat.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QcO4.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qgr FrameIterationWork Qa3 Qbp QaP QaH QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO4.
Module Qga.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QdN BBCall QbSX BBCopy QpO QcE Qgr QbSR QaF Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP QaH QkJ Qay QDh QG Qao QmN Qar.
Import QN QJ QbOy Qab Qap.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiCK(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)(copy_bytes++Yoi) ->~YeD(dec_clock x) ->Yb4 start y.
Definition YiCL(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=YeD s ->exists l,YOq(Yj s)ev rec l.
End Qga.
Module QcO5.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qgr FrameIterationWork Qa3 Qbp QaP QaH QmN.
Import QN QJ Qab Qap.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO5.
Module QcO6.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qgr FrameIterationWork Qa3 Qbp QaP QaH QmN.
Import QN QJ Qab Qap.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO6.
Module QcO7.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO7.
Module Qp3.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QdN BBCall QbSX BBCopy QpO QcE Qgr QbSR QaF Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP QaH QkJ Qay QDh QG Qao QmN Qar.
Import QN QJ Qab Qb1 Qap QcNm.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbD Qpd QbJ Qbu Qj7.
Definition YiCM(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)Ypd ->forall ev rec tail root stack,YaC x ev rec tail ->YaE a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YYz start a a u ev rec tail lower/\YiBR a u(w2n op).
End Qp3.
Module QcO8.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QpO Qgr QJ QN QG QmN QcMR QT Qab QaF QbSR QcNm.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpf QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qb1 Qap.
Import ListNotations.
Import Q0n QIF.
Import QcMS.
Import BBCall QbSX BBCopy QpO QcE Qgr QbSR Qsm QaF Qcm FrameIterationWork Qa3 QbS Qam QcK7 Qbp QaP QaH QkJ Qay QDh QG Qao QmN Qar.
Import QN QJ Qab Qb1 Qap QcKS QbD Qpd QbJ Qbu Qj7 QcNg QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiCN(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->forall ev rec tail root stack,YaC x ev rec tail ->YaE a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YYz start a a u ev rec tail lower/\YiBR a u(w2n op).
End QcO8.
Module QcO9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qg0 QbmG Qbwt QO8 QBV QZ QT QrZ Qco Qaa Qap Qcf QtB Qql QAB QQ QjM Qf2 Qfx Qac QG0 Qaq QbK Qaj Qbv Qmx QlI QCG QN Qak Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yjb x ev).
Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.
Theorem YiCO(e:state 64 F)stmt bnd extra special suffix:Yjk special(effect_function bnd 5)suffix=true -> (forall f,bnd f=true ->YsO f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydz Yh4 f=true \/extra f=true) ->YJ site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yns q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yez stmt e Inv q) ->Yez stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(Y3h x z ev Fits);intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YCA _ e Inv T0 _(Yqm _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(conj Ix Fits)as Full.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(Y3h x z ev Fits);intros i I;unfold Yl.
apply(YeRK x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
subst f;split.
*exact(Yli _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(Ygv5 x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
*exact(Yli _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site _ args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(Y3h x z ev Fits);intros i I;unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Yns q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(Yfxg x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(YhFp ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj1 Ix))))Body Fl Fits).
Qed.
Theorem YiCP(e y:state 64 F)stmt bnd extra special: (exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\ Yjk special(effect_function bnd 5)suffix=true) -> (forall f,bnd f=true ->YsO f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydz Yh4 f=true \/extra f=true) ->YJ site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yns q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yez stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj1 Seed))as St.
refine(Ygv6 e y key sh es tail ev rec Entry M Fr St entry_transfer _(YiCO e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YJ stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(Yli _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YwD _ e ev rec M Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
Theorem YiCQ(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YcR(Ydu(Yh f0))e Inv site f args) ->Entry e ->evaluate(Ydu(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YiCP e y _ YsO(fun _=>false)Yns _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End QcO9.
Module QcOA.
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
Import QbmG Qbwu QbEI Qs6 QZ QT QU Qli QbSR QbSQ QmM Qb1 QaF Qap Qcf QbD QGj QbEJ Qj7 Qql QcO9 QaM QQ QjM Qbc Qac Qq8 QbFR Qaq QJ QbK Qab Qaj QlI QCG Qgz QY QN QG QdU Qar QcNi QcNd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiCR(start e t:S)f0 ev rec ret: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args) -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(fun x=>rjbL e ev rec x/\Yjb x ev)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymc en/\ rjbL e ev rec en/\Yjb en ev/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (flag<>ValWord(n2w 1) ->YdX e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfRT op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit:rjbL e ev rec pre/\Yjb pre ev).
{ refine(YiCQ e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YHO start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhFu start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
destruct Fit as(Ipre&Fpre).
assert(Fen:Yjb en ev).
{ apply(Y3h pre en ev Fpre);intros;unfold Yl;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdX e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdX e post ev rec).
{ apply(YsT e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(YOV post fin e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:YjK post ev rec).
{ apply(Yt5 mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(Ytd QGj.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)by(unfold Yx;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(YsT e fin t ev rec Et Ifin)|exact(proj2(Yt5 fin t ev rec Et Bfin))].
Qed.
Definition YiCS {F}(s z:state 64 F)ev rec:=exists en mid,reached Yz s(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Ymc en/\quiet_path s en/\YiB7 s en ev/\qbb s ev rec en/\Yjb en ev/\Yx z=Yx mid.
Theorem YiCT(start s t:S)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 s(n2w op)) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args) -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 s(n2w op)) -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(fun x=>rjbL e ev rec x/\Yjb x ev)site f args)) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YiCS s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(Yjn Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
apply(YgA7 s t ev rec(n2w op)(fun z=>YiCS s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(YgA8 op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w op)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yerp _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCR start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&Fits&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(YiB8 op _ s h t' en ev value Op Fb Mh Fe(proj1(proj1 Sx))MGh HRun Inner). }
split.
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXy _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxn start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcOA.
Module QcOB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QDc QoG QcLq QaF Qap Qbl Qah QZp QJg Qql Qsl QQ Qac Qai QcLr Qaq QJ QbK QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiCU input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi44(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At(Ix&Fits)Enter Body Fl.
split;[exact(Yi47 input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi51 en z ev Fe Fits(Yi50 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi53 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi41 en z ex C Body).
Qed.
End QcOB.
Module QcOC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QT Qqq Qli Q0n QIF Qb1 QaF Qap Qcf QzY Qpf QQ QbF QjM Qai QcLr Qaq QJ QbK Qab Qaj QcOB QlI QY QN QG QAu QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCV input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YcR(Ydu(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(YiCU input ctxt s0 k lower a u e e ev rec YgI _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi79 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcOC.
Module QcOD.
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
Import QOS QaB QZ QT QU QCk Qco Qap QaV Qj7 Qs4 Qsl QQ Qbc Qac Qbr QcLr Qaq QJ Qab Qbv QCG Qbj QN Qat Qc9 Qjf Qae Qak QcU Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem warm_address_above {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeXG en fin hp r addr(n2w 1)rv(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiCW {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma YiCX {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yjb x ev ->Yjb z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(Yi51 x z ev Fe Fits).
exact(YiCW root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
Qed.
End QcOD.
Module QcOE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QZ QT Qaa Qap QaV QJg Qql QcLr QJ QbK QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YiCY root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.
Lemma YiCZ root(e o:S)ev rec site f args:YH ev ->YiCY root e o ev rec site f args ->YcR root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
exact(conj Iz(Yi51 x z ev Fe Fits High)).
Qed.
Lemma YiCa root(e o:S)ev rec site f args:YH ev ->YiCY root e o ev rec site f args ->YcR root e(Yi45 o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Slot)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
split;[exact Iz|rewrite<-Slot;unfold Yl;apply High].
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcOE.
Module QcOF.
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
Import QcLj Qbf QT QU QoG QaF Qap QbFZ Qbl Qah QcLk Qj7 Qs4 Qsl QQ QbF Qbc Qac Qai Qaq QJ QY Q4V QaJ QN QbA9 Qkc QG Qak QcOE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiCb input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTt en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4a x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfYo input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
intros addr Bnd;apply High;lia.
Qed.
Lemma YiCc input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiCY(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi4g input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCb input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(YqP o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yip(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcOF.
Module QcOG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcOF QVs QuM QzG Qb2 QT Qqq Qli QIF Qb1 QaF Qaa Qap Qcf QzY Qbl Qft QrE Qpf QQ QbF QjM QYH QOk Qai QcLr Qaf Qaq QJ QbK Qab Qaj QcOB QY QN QG QIk Qg7 Qar Qad QJg Qql QZ QcOE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCd(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->YiCY(before_mark Yb8(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiCc input ctxt s0 k lower a u e o ev rec Yb8 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiCe input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->YcR(before_mark Yb8(Yh f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply YiCZ;[exact Fe|].
exact(YiCd e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.
Lemma YiCf input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YcR(before_mark Yb8(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(YiCU input ctxt s0 k lower a u e e ev rec Yb8 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi7I input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiCg(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YcR(before_mark Yb8(Yh f0))e(Yi45 o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yl z0 ev 112=Yl x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(Yi46 input ctxt s0 k lower a u e o ev rec Yb8 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi7I input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcOG.
Module QcOH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QoG QaF Qap Qbl Qah QQX Qsl QQ Qac QQH Qai QcLr Qaq QJ QbK QY QN Qkc QG Qak QcOD QcOE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiCh input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->YiCY(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YgAE input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(YiCW _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma YiCi input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiCZ;[exact Fe|].
exact(YiCh input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma YiCj input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yi4O(set_locals ls(dec_clock x))) ->YiCY(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi4Q input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YKL input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiCk input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yi4O(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiCZ;[exact Fe|].
exact(YiCj input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
End QcOH.
Module QcOI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbmG QbYy QzG QZ QT Qap Qcf Qbl QV1 QCM QtB QbOP Qql QcO9 QQ QjM Qac Q3r QcLr Qaq QbK QN Qak Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YiCl {F}(e y:state 64 F)ev rec f0 bnd: ((f0=guestFn_op_call/\bnd=YEm) \/ (f0=guestFn_op_callcode/\bnd=cc_bnd)) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,bnd f=true ->(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->YcR(before_mark Yb8(Yh f0))e(has_room e ev rec)site f args) ->rjbL e ev rec e ->evaluate(before_mark Yb8(Yh f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(YiCP e ev rec Fr Gap e y _ bnd funds_extra Yns _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:YEm f=true).
{ destruct Kind as[(_& ->)|(_& ->)];[exact B|unfold YEm;rewrite B;reflexivity]. }
clear B;rename C into B;unfold YEm,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B[Wr|Ext]Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&Fits)En Body Flow.
split;[exact(Yfxv _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHt(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
apply(Y3h x z ev Fits);intros i I;unfold Yl;apply Keep;intros j J Eq.
apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros;congruence.
Qed.
End QcOI.
Module QcOJ.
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
Import QaB QbmG Q3c QbgK QbgS Qbwu QcA QbEI Qs6 QzG Qji QZ QT QU Qli QmM Qb1 Qap Qcf Qbl QbD QGj QV1 QFJ QCM QRF QbOP Qj7 Qql QaM QQ QjM Qbc Qac QcOI QcLr Qaq QJ QbK Qab Qaj QN QG Qar QcNh.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition paid_ready(h:S)f0:=forall pre u tgt,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) ->caller_path Yb8 tgt u(Yh f0)h ->Yx pre=Yx u ->YgiG pre u.
Theorem YiCm(start e t:S)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_callcode ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) -> (YdX e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\ has_room e ev rec en/\YiB4 e en ev/\YBm en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiCl e pre ev rec guestFn_op_callcode cc_bnd(or_intror(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YHO start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhFu start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaG _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdX e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOV m last e ev rec QGj.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ytd QGj.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(YsT e last t ev rec Et Bl)(proj2(Yt5 last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfxq u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(paid_run cc_pay _ _ _ _(or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGj.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiB6 e u en ev 242 _(or_intror eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y3o _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(Y3h pre en ev Fpre);intros;unfold Yl;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
*apply(YsT e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Yt5 mid m ev rec Em Pm)).
Qed.
Theorem YiCn(start e t:S)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_call ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) -> (YdX e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\ has_room e ev rec en/\YiB4 e en ev/\YBm en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct Y41 as(Cut0&Sh&FT).
destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiCl e pre ev rec guestFn_op_call YEm(or_introl(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YHO start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhFu start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaG _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdX e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOV m last e ev rec QGj.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ytd QGj.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(YsT e last t ev rec Et Bl)(proj2(Yt5 last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfy1 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(paid_run Yvi _ _ _ _(or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGj.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiB6 e u en ev 241 _(or_introl eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y3o _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(Y3h pre en ev Fpre);intros;unfold Yl;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
*apply(YsT e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Yt5 mid m ev rec Em Pm)).
Qed.
End QcOJ.
Module QcOK.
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
Import QbgS Qs6 QzG QT QU QbSQ QmM Qb1 QaF Qap Qcf Qbl Qft QbD QbFU QbOP Qj7 Qql QQ QjM Qbc QcOJ QcLr Qaq QJ QbK Qab Qaj QCG Qgz QY QN QG QdU Qar QcNh.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiCo(s z:S)ev rec:=exists en mid,reached Yz s(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ YBm en/\YiB4 s en ev/\qbb s ev rec en/\Yjb en ev/\Yx z=Yx mid.
Theorem YiCp(start s t:S)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(Ya2 s(n2w 242)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(Ya2 s(n2w 242)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(Ya2 s(n2w 242)) ->paid_ready e guestFn_op_callcode) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YiCo s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(Yjn Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(YgA7 s t ev rec(n2w 242)(fun z=>YiCo s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYN _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCm start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiB5 s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYO _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxt start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YiCq(start s t:S)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(has_room e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(Ya2 s(n2w 241)) ->paid_ready e guestFn_op_call) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YiCo s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(Yjn Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(YgA7 s t ev rec(n2w 241)(fun z=>YiCo s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYN _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCn start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiB5 s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYO _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfy4 start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Yt5 t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcOK.
Module QcOL.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgd QpO Qgr QaI Qai QJ QN QG QmN QcMR QT Qab QQX QaF QbSR Qah QQ Qac QcO8 QcOA QcOC QcNm QcNl.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QTa QgA Qpf QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qb1 Qap.
Import ListNotations.
Import QkK Q0n QIF QbSb Qcj.
Import QcMS.
Import BBCall QbSX BBCopy QpO QcE Qgr QbSR Qsm QaF Qcm FrameIterationWork Qa3 QbS Qam QcK7 Qbp QaP QaH QkJ Qai Qay QDh QG Qao QmN QpS Qar.
Import Qac QQ Qah QN QJ Qab Qb1 Qap QcKS QbD Qpd QbJ Qbu Qj7 QcNg QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbSX BBCall QzG QUq QOk.
Import QcMU QcMW QKv QcMY QcMd QXF Qft QaG QQH QSU QbX9 Qdl QgY QYI QcMe.
Import QhV.
  Import QmM QpS QcOG QcOH QcOJ QcOK QbgS.
Definition YiCr(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaC x ev rec tail ->YaE a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YYz start a a u ev rec tail lower/\YiBP a u.
Definition YiCs(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[241;242] ->forall ev rec tail root stack,YaC x ev rec tail ->YaE a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(Ya2 a(n2w(w2n op))) ->QcOJ.paid_ready h(Yax(w2n op)).
Theorem YiCt input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi8g start lower ->Ynp start lower ->Yi8j start lower ->YiCs start lower ->YiCr start lower ->YiCN start lower.
Proof.
intros D start U P B AWH GS Ready Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(List.In(w2n op)[241;242]))as[Two|No].
2:{ assert(Cr:List.In(w2n op)[240;245])by(cbn[List.In]in I,No|-*;tauto).
destruct(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Cr ev rec tail root stack Chain Ex Nest Pb)as[Keep|Pub].
- left;exact Keep.
- right;split;[exact(proj1 Pub)|intros fresh Cur;split].
+intro Tag;split;[|exact(proj2 Pub)];destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq.
+split.
2:{ intro Other;exfalso;apply Other;destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq. }
intros _;destruct(proj2 Pub)as(ch&cr&cm&key&_&C&Tag&_).
rewrite Cur in C;injection C as<-;exact Tag. }
pose proof(Ready head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Two ev rec tail root stack Chain Ex Nest Pb)as Fund.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(YdX a u ev rec/\Yad u ev) \/(exists z,YiCo a z ev rec/\u=set_locals(locals a)z) ->qbb a ev rec u \/YYz start a a u ev rec tail lower/\YiBR a u(w2n op)).
{ intros[Ok|(z& (en&mid&Reach&ReturnG&Rows&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiBS(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_intror Rows)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(cbn[List.In]in Two;intuition congruence)Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiCq start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgAE input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi4Q input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YJ5 x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLy 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi7n input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi7J input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCi input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCk input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YJ5 x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLy 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YiCe input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiCf input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a Yar=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiCp start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgAE input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi4Q input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YJ5 x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLy 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi7J input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCi input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCk input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YJ5 x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLy 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiCf input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
Qed.
End QcOL.
Module QcOM.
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
Import QcLj Qbf QT QU QcLl QoG QaF Qap QFc Qbl Qah QbOQ Qs4 Qsl QQ QbF Qbc Qac QQH Qai Qaq QJ Qfz QY Q4V QaJ QN Qkc SiteTracker QG Qak.
Import QcLs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Theorem YiCu saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,YH4 true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->Yi54 saved o ev rec en ->Yi54 saved o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec((Bs&Ps) &Fits).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTt en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4a x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi4M input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yi4b en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(Yi55 saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(YqP o last _ ev rec eq_refl(YDV o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YiCv saved input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->YW1(before_mark mark body)h(strlit "is_account_alive")Yi4O ->Yhc(before_mark mark body)h(Yi54 saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:Yi54 saved o ev rec(set_locals ls(dec_clock x)))by exact(Yi56 saved o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1(proj1 Ien))))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCu saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcOM.
Module QcON.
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
Import Qbcw Qbd7 Qbd5 QbdB QbA1 QbA7 QT Qa4 QU QcLy Qap QFc Qah QbOQ QQ QbF Qac Qai Qij QJ QgY Qab Qaj QY QaJ QN Qkc QsA QG Qae Qad QcLs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCw saved(o x z:S)ev rec:Yj z=Yj x ->Yi54 saved o ev rec x ->Yi54 saved o ev rec z.
Proof. intros E;exact(Yi56 saved o x z ev rec(f_equal Yx E)). Qed.
Theorem YiCx saved input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yi54 saved o ev rec s ->Yi54 saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YiCw saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YiCw saved o s x ev rec Ex I)as Ix.
destruct(Yft x ev rec(proj1(proj1(proj1 Ix))))as(sp&Sp&Floor&Cap).
assert(Iy:Yi54 saved o ev rec y).
{ destruct Ix as(Ix&Fits).
split.
2:{ refine(Yi55 saved x y ev Fr Fits _);intros addr Hi.
apply(Yf4A x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
refine(YDV o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold Yx7,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf4A x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(YiCw saved o y a ev rec Ea Iy)as Ia.
apply(YiCw saved o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia&Fits).
split.
2:{ refine(Yi55 saved a b ev Fr Fits _);intros addr Hi.
refine(Yga7 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia. }
refine(YDV o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgaG \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgaG;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbU _ _(@Yoh _ name) (Yh guestFn_ws_storage_root_of) (All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgaF a b sp q Ma Spa Read).
- intros addr Hi;refine(Yga7 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
Qed.
End QcON.
Module QcOO.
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
Import Qbcw QT QU QcM1 QcLl QcM0 QcON QaF Qap Qbl Qs4 Qsl QQ QbF Qf2 Qac QQH Qai Qaf Qaq QJ QgY Qfz Qfv Qnu QY QN Qkc SiteTracker QG Qak.
Import QcLs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiCy saved input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->Yi54 saved o ev rec en ->Yi54 saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr) (I&Fits).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycu en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoZ en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi5N input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoZ en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yft en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi4N input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(Yho o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(Yi55 saved en mid ev Fr Fits _);intros addr H.
exact(YKL input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
apply(YiCw saved o last z ev rec Frame).
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YiCx saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycu mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YiCw saved o mid x ev rec eq_refl(conj Im Fit))).
Qed.
Lemma YiCz saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "account_deployable")args ->YW1(before_mark mark body)h(strlit "account_deployable")deploy_seed ->Yhc(before_mark mark body)h(Yi54 saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YiCy saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yi56 saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcOO.
Module QcOP.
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
Import Qbf QBV Qgu Qkq Q2L QcLp QwB Q8U Qap Qcf Qbl QCM Qbo QpI QAB QQ Qac Qaq Qaj Qfz QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiD0(writers:funname->bool)f:=bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition YiD1(p:prog 64):=YfY9 p||match p with panLang.Store a e=>YwN[64;72;184]a e|_=>false end.
Definition YiD2 writers:=Yjk YiD1(YiD0 writers).
Example room_segments:YiD2 YWW(before_mark gc_m1 Yby)=true/\ YiD2 YI7(before_mark gc_m2 Ygg)=true/\ YiD2 YPf(before_mark Yp8 YcK)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YiD3 {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YJ site f args ->Yhc q s(qroom o ev rec)site f args.
Lemma YiD4 {F}(s t o:state 64 F)ev rec stmt r writers:YiD2 writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiD3 o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Yi4t o x y ev rec E)).
assert(Calls:forall site f args,YFY(YiD0 writers)f=true ->YJ site f args ->Yhc stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytz;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YiD0 in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytz;exact(Yi4u stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(Yeu5 stmt s Q(fun x y=>Yi4t o x y ev rec) (fun p=>YiD1 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yi4t o x z ev rec(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YiD1 in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply YfYA in Rc;subst q.
exact(Yi4v x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(Yi4w x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End QcOP.
Module QcOQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcY QWa QbcX QbeX QcA Q6Z Qkq QcMs Qb3w Qbl QaM QQ Qbc QJ Qaj QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Lemma YiD5(s w:S)k sh f args b:caller_path Yi92 Ygg w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\shape_of v=rt/\ caller_path Yi92 Ygg w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.
Lemma YiD6(en w:S):mapped en ->reached Yby en Ygg w ->exists pre,evaluate(before_mark gc_m1 Yby,en)=(None,pre) /\Yx pre=Yx w.
Proof.
intros M At.
pose proof(sequence_spine_path Yi92 Yi94 warming_closed Yby warming_spine en w Ygg(proj1 M)At eq_refl)as Path.
rewrite YgYd in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfQb _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfQb _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3w.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfQb _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfQb _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
rewrite sender_binding in Last.
destruct(YiD5 _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Sh&Ty&Next).
rewrite YgYh in Next.
destruct(YiD5 _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Sh2&Ty2&Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3w.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3w.YUE _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgYl _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
refine(YfS gc_m1 gc_t1(set_var(strlit "insufficient")val(set_locals(locals post)t))_ _ _).
rewrite YgYd;unfold post,x.
eapply Yxi;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply Yxi;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite YgYh.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
Qed.
End QcOQ.
Module QcOR.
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
Import HostMemory.
Import QcA Qkq Q2L QcMw QcLp QcOP QJj QwB Q8U QcOQ Qap Qbl QQ Qac QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiD7(en h w o:S)ev rec:mapped en ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->reached Yby en YcK h ->reached YcK h YhP w ->YiD3 o ev rec(before_mark gc_m1 Yby)en YWW -> (forall x,reached Yby en Ygg x ->YiD3 o ev rec(before_mark gc_m2 Ygg)x YI7) ->YiD3 o ev rec(before_mark Yp8 YcK)h YPf ->qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1&K2&K3).
destruct(Yi9M en h YcK(proj1 M)Reach(or_intror eq_refl))as(x&Enter&Path).
destruct(YiD6 en x M Enter)as(pre&Run&Data).
pose proof(Yi4t o pre x ev rec(eq_sym Data) (YiD4 en pre o ev rec _ None YWW K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(YfS _ _ _ _ _ Path)as(mid&Run2&Data2).
pose proof(Yi4t o mid h ev rec(eq_sym Data2) (YiD4 x mid o ev rec _ None YI7 K2(path_mapped _ _ _ _ M Enter)Fe Gap(Middle x Enter)Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(YfS _ _ _ _ _(Yi9v _ _ _ start_spine_checked(proj1 Mh)Site))as(stop&Run3&Data3).
exact(Yi4t o stop w ev rec(eq_sym Data3) (YiD4 h stop o ev rec _ None YPf K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End QcOR.
Module QcOS.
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
Import QT QcLl QoG QaF Qap Qbl Qj7 Qs4 Qsl QQ Qac QQH Qai Qaq QJ Qfz QY QN Qkc SiteTracker QG Qak.
Import QcLs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiD8 saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->YW1(before_mark mark body)h(strlit "get_account")Yi4O ->Yhc(before_mark mark body)h(Yi54 saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4h input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(Yi55 saved x z ev Fe Fits);intros addr A.
exact(YKL input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Re RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcOS.
Module QcOT.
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
Import QRV Qbt QaB QZ QT QU Qkq Q4t Qco Qap Qbl QbOQ Qj7 Qs4 Qsl QQ Qbr Qkm Qaq Qab Qbv Qfz Qbj QDU QjJ QaJ QN Qkc Qat SiteTracker Qc9 Qjf Qae Q3n Qad.
Import QcLs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Theorem YiD9 {F} saved(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YOh en fin hp r addr(n2w 1)rv(Yv5 s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YXd en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YDV o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
intros Fit;apply(Yi55 saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiDA saved(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi5Y s ev ->YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(Yi54 saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi5a s o ev rec site args M Fe Gap(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YSu)s site x)in Route.
assert(E:x=s).
{ destruct(YdW _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(Yft s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiD9 saved en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(Yv5 s en hp row eq_refl Ready)Hp Lim Addr(YqP o s en ev rec eq_refl Ix)Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F en z ex(proj1 M)Body).
Qed.
End QcOT.
Module QcOU.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qkq Q2L QcMx QcLp QwB Q8U QcOM QcOO QcLt QcOR QcOS QcOT QaF Qap Qah QQ Qac Qai QJ QY QN QG QpF QcNF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiDB input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz a(YfB d)e ->inputs92 d e ev rec -> (forall en,reached(YfB d)e Yby en ->qroom e ev rec en) ->forall h w,reached(YfB d)e YcK h ->reached YcK h YhP w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rd))as Map.
destruct(Yi9N d e h(proj1 Map)Rh)as(en&At&Path).
destruct(G en At)as(Get&Inc&Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
refine(YiD7 en h w e ev rec Me Fr Gap(Seed en At)Path Rw _ _ _).
- intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
exact(YiD8 None input ctxt s0 k lower a u en e ev rec gc_m1 Yby site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiDA None s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCv None input ctxt s0 k lower a u s e ev rec gc_m2 Ygg site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCz None input ctxt s0 k lower a u s e ev rec gc_m2 Ygg site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+exact(Yi58 None input ctxt s0 k lower a u h e ev rec site args D U P Site(reached_trans _ _ _ _ _ _ Rd Rh)Body Low(path_mapped _ _ _ _ Map Rh)Fr Gap Here(proj1(T h Rh))).
+exact(Yi59 None input ctxt s0 k lower a u h e ev rec Yp8 YcK site args D U P Site(reached_trans _ _ _ _ _ _ Rd Rh)Body Low Fr Gap Here).
Qed.
End QcOU.
Module QcOV.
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
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import Qbdc QBv QbmG QTg QbdJ QbdI QbdE QcMM Qan Qaa Qap QcB Qql QQ Qac QCG QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Lemma YiDC(x y o:S)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x/\Yjb x ev ->rjbL o ev rec y/\Yjb y ev.
Proof.
intros Fe Gap H(I&Fits).
split;[exact(Yi6t x y o ev rec hp stop Fe Gap H I)|].
refine(Y3h x y ev Fits _).
intros i[-> | ->];apply(fresh_high _ _ _ _ H);destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiDD(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_prefix second)h(fun x=>rjbL h ev rec x/\Yjb x ev).
Proof.
intros M Layout Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YiDC x z h ev rec hp(Yac hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW h en second _ M Layout Visit)as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygaj x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End QcOV.
Module QcOW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QbdD QbxG QbmG QbdE QO8 QBV QbFW Qap Qql QcO9 QAB QQ Qfx Qac Qaq QJ QbK QCG QY QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yjb x ev).
Lemma YiDE(h y:state 64 F)early second:mapped h -> (forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YJ site f args ->YcR(creation_cut early second)h Inv site f args) ->Y3T(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yjk(pair_store second n)(effect_function(YgaT second)5)q=true ->Yez(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YiCO o ev rec Fr Gap h(creation_cut early second) (YgaT second) (fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold YgaT in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]]; [left;apply andb_true_iff in Core;exact(proj1 Core) |right;left;unfold YfYX in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold YgaT in B;destruct W as[W|Extra]; [rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R]; [unfold YfYX in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]] |];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YgaV _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YgaV _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhGO early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhGN,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YdJ _(Yb3 8)YhGN ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(QcO9.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(Ygv6 e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:YJ stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(Yli _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YwD _ e ev rec Me Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
End Prefix.
End QcOW.
Module QcOX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbwu QT QcMG Qkq Q8V QcMP QcOV Qli Qan QaF Qap QcB Q6b QcOW Qql QQ Qba Qac QcOH Qai QJ Qab QCG QY QN QG QpF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiDF input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall en,reached(YfB d)e Yby en ->Yjb en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YVN d e en(proj1 M)At)as(pre&Run&Frame).
assert(Full:rjbL e ev rec pre/\Yjb pre ev).
{ refine(YiDE e ev rec Fr Gap e pre false d M _(YiDD e ev rec d M Scratch Fr Gap) (proj1 Seed)Run).
intros site f args[-> | (-> & ->)]Here.
- intros x p ls rt r z At0(Ix&Fits)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At0 Here)as(site' &Root' &Here').
split;[exact(YHO start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(YhFu start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits).
- refine(YiCk input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi6P start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target Hit Here Enter). }
change(Yjb(Yj en)ev);rewrite Frame;exact(proj2 Full).
Qed.
End QcOX.
Module QcOY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qg0 Qbwt QO8 QBV QZ QT QrZ Qco Qaa Qap Qcf QtB Qql QAB QQ QjM Qf2 Qfx Qac Qaq QbK Qaj Qbv Qmx QlI QN Qak Qa7 Qli QJg Qbo QAb Qhq Qi9 QrV QaK QJ Qkh QYn QG Qab QaV Qbl QP3 QdX Qb1 Qfp.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
  Definition launch_cell {F}(o:state 64 F)ev rec base off(x:state 64 F):=rjbL o ev rec x/\Yl x base off=Yl o base off.
Definition YS2(ev base:word 64)off:= (base=ev/\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.
Lemma YiDG {F}(x:state 64 F)ev rec base off:YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->YS2 ev base off ->let a:=(base+n2w off)%w in Yna ev rec a/\Yfq ev rec a/\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live[(-> & ->)|Low].
- exact(Yhyh x ev rec Fe Gap Live).
- exact(YYo x ev rec _ Fe Gap Live Low).
Qed.
Lemma YiDH {F} base off(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z base off=Yl x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiDI {F} base off(x z o:state 64 F)ev rec a e r:YwN[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->Yl z base off=Yl x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yl;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem YiDJ base off(start e o:state 64 HostMemory.HostMemory)f0 ev rec mark bound special q:Yjk special(effect_function bound 5)q=true ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall site f args,bound f=true ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall site f args,bound f=true ->YsO f=false ->YJ site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall p,special p=true ->Yns p=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->Yez(before_mark mark(Yh f0))e(launch_cell o ev rec base off)p) ->Yez(before_mark mark(Yh f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(YCA _ e Q T _(Yqm _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(YsO f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiDG x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YD9 _ e ev rec _ _ M Fe Gap Clear site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiDG x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YD9 _ e ev rec _ _ M Fe Gap Clear site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ rewrite<-Slot;unfold Yl;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite Yq by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(Yg4 mark _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
split.
2:{ exact(eq_trans(YiDH base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(Yns part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At(Ix&Slot)Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(YiDI base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Theorem YiDK base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r mark bound:Yjk Yns(effect_function bound 5)(before_mark mark(Yh f0))=true ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall site f args,bound f=true ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall site f args,bound f=true ->YsO f=false ->YJ site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(before_mark mark(Yh f0),e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(YiDJ base off start e o f0 ev rec mark bound Yns _ Check Cs Root M Fe Gap Loc Writers Other _ e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.
Theorem YiDL base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(Ydu(Yh f0),e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yjk Yns(effect_function YsO 5)(Ydu(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YiDK base off start e y o f0 ev rec r YgI YsO Check Cs Root M Fe Gap Loc(fun site f args _=>Writers site f args)_ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End QcOY.
Module QcOZ.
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
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qbdc QBv QTg QbdJ QbdE QT QcMM Qan Qaa Qap QcB QJg QQ QJ QN Qae Qad QP3 Qav Qdc QdD Qeq QdC Qfm.
Open Scope N_scope.
Definition YiDM(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address") |_=>false end.
Lemma YiDN:forallb(YaD YiDM Qdc.writer_family)(functions guestAst)=true/\ forall second,YFd(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros[];vm_compute;reflexivity]. Qed.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Lemma YiDO(h en:S)second msg f args size b(hp:word 64):mapped h ->YhzG h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yn en(Yac hp size) ->w2n hp<=w2n Yy ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YkB(YlB(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiDM(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yqf YiDM _ h en _ _(proj1 YiDN) (proj1 M)(proj2 YiDN second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yn in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yy)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yac in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End QcOZ.
Module QcOa.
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
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qbf Qbdc QbdD QBv QTg QbdJ QbdI QbdE QBV QZ QT QcMM QbFW Qan Qaa Qap QcB Q6b Qbo QJg Qql QAB QQ Qfx Qac Qaq QJ QbK QcOY QN QG Qae Qad QcOZ QP3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Definition YiDP(h:S)ev base off:= (base=ev/\off=112) \/ (YhzG h base/\off=32).
Lemma YiDQ(h:S)ev rec second base off:YiDP h ev base off ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW h en second _ M Layout Visit)as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yac hp size)).
{ refine(Ygaj x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6t x z h ev rec hp(Yac hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yl.
destruct Loc as[(-> & ->)|(Root& ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->.
destruct(YiDO h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.
Lemma YiDR(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_prefix second)h(Yi45 h ev rec).
Proof. exact(YiDQ h ev rec second ev 112(or_introl(conj eq_refl eq_refl))). Qed.
Lemma YiDS base off(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:YS2 ev base off ->panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,second=false/\f=strlit "get_account" ->YJ site f args ->YcR(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->Y3T(creation_prefix second)e(launch_cell o ev rec base off) ->launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,Yjk(pair_store second n)(effect_function(YgaT second)5)q=true ->Yez(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(YiDJ base off start e o _ ev rec YjM _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(YgaV _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia)tail Next)). }
all:intros site f args B;unfold YgaT in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+unfold YfYX in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YfYX in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e(launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _(Live&Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
}
exact(Scan 2%nat _(YgaU second)e r y(reached_root _ _)Ie Run Flow).
Qed.
Lemma YiDT(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,second=false/\f=strlit "get_account" ->YJ site f args ->YcR(creation_prefix second)e(Yi45 o ev rec)site f args) ->Y3T(creation_prefix second)e(Yi45 o ev rec) ->Yi45 o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->YaX r ->Yi45 o ev rec y.
Proof. exact(YiDS ev 112 start e y o second ev rec r(or_introl(conj eq_refl eq_refl))). Qed.
End QcOa.
Module QcOb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QT QcMG QcMP Qan QaF Qap QcB Q6b Qbo QJg QQ Qba QcOH Qai QJ QcOE QcOa QY QN QG QpF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiDU input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Yi45 e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
refine(YiDT start e pre e d ev rec r C Root M Fr Gap _(YiDR e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here.
refine(YiCa _ e e ev rec site _ args Fr _).
refine(YiCj input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi6P start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End QcOb.
Module QcOc.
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
Import asm.
Import QaB QJn QZ QT QsU QC7 QmM Qb1 Qco Qap QaO Qam QaG Q7k QbEF QaV Qql QQ QvD Qac Qbr QcOY Qaa Qa5z QbEC QN Qkh Qlk QbEK Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YiDV ev base off i:YH ev ->YS2 ev base off ->i<=232 ->i<>112 -> (base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(Floor&Roof&_) [(-> & ->)|Low]I Ne E.
- apply YdI in E;change(dimword 64)with 18446744073709551616 in*;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiDW {F} base off(s t:state 64 F)ev:mapped s ->YH ev ->YS2 ev base off ->YF s ev ->evaluate(YqQ,s)=(None,t) ->Yl t base off=Yl s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
unfold Yl;apply Other;apply(YiDV ev base off _ Fr Loc);lia.
Qed.
Lemma YiDX {F} base off(s t:state 64 F)ev rec r:mapped s ->YH ev ->YS2 ev base off ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YTn,s)=(r,t) ->Yah r ->Yl t base off=Yl s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:YdX s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(Ywf 64 "gas",s)=(None,u) /\ evaluate(Ywf 72 "reservoir",u)=(None,v) /\evaluate(YqQ,v)=(None,w) /\ evaluate(YLr,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u&v&w&A&B&Cond&Push).
pose proof(Yfxa s u s ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v s ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(YiDG w ev rec base off Fr Gap(proj1 Iw)Loc)as(Cls&_&Words&Apart&_).
assert(Ptr:Yl t base off=Yl w base off)by exact(Yf9U _ w t ev rec 2 _ _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow||contradiction)).
rewrite Ptr.
rewrite(YiDW base off v w ev Mv Fr Loc(proj1(proj1(proj1 Iv)))Cond).
destruct(Yap6 _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yap6 _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybr _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yl;rewrite Other,Keep by(apply(YiDV ev base off _ Fr Loc);lia);reflexivity.
Qed.
Theorem YiDY {F} base off(s t:state 64 F)ev rec flag:mapped s ->YH ev ->YS2 ev base off ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yl t base off=Yl s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
pose proof(YiDX base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold Yl in*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiDV ev base off _ Fr Loc);lia.
Qed.
End QcOc.
Module Q68.
Import QcOY QcOc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBV QZ QT QpT QU Qap QaK Qcf QV1 QFJ QCM Qbo QbOP Qj7 Qs4 QQ QvE Qac QJ Qaj Qmx QN Qkh Qak QaA Qaq.
Import QAB Qbf Qgu QpI Qfz SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YiDZ {F} base off(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->Yl z base off=Yl x base off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yl;apply Keep;intros i In.
apply(YiDV ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Definition YGL(p:prog 64):bool:=YfY9 p||match p with panLang.Store a e=>YwN[64;72;184]a e|_=>false end.
Definition Y3X {F} base off(s o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yl x base off=Yl s base off.
Lemma YiDa {F} base off(s t o:state 64 F)ev rec stmt r bound:Yjk YGL bound stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->qbb o ev rec s -> (forall site f args,bound f=true ->YfYR f=false ->YJ site f args ->Yhc stmt s(Y3X base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Y3X base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yl x base off=Yl s base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(YqP o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)by(intros x z E(H&Slot);split;[exact(YqP o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YFY bound f=true ->YJ site f args ->Yhc stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytz;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfYR f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
unfold YfYR in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YX5 _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(YiDG x ev rec base off Fe Gap(proj1(proj1 Ix))Loc)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(YD9 _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+apply bool_decide_spec in Credit;subst f.
split;[exact(Yfxw _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHt(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YiDV ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(Yeu5 stmt s Q Same(fun p=>YGL p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(YdJ _(Yb3 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YGL in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfYA in Rc;subst q.
exact(conj(YfyA x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YiDZ base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(YfyB x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yl.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body)));apply(YiDV ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Lemma YiDb {F} base off(s t o:state 64 F)ev rec stmt r: (stmt=YAh \/stmt=YCZ) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yl t base off=Yl s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yjk YGL YfYR stmt=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YiDa base off s t o ev rec stmt r YfYR Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
Definition YiDc {F}(s o:state 64 F)ev rec:=Y3X ev 112 s o ev rec.
End Q68.
Module QcOd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QBV QZ Qkq Qaa Qap Qbl QV1 QFJ Qbo Qj7 Qs4 QAB QQ Qac Q3r Qaq Q68 QN Qak.
Import Qfz Q2L SiteTracker QcOY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Y48:Yjk YGL(YC3 YWW)(before_mark gc_m1 Yby)=true/\ Yjk YGL(YC3(fun _=>false))YfYc=true/\ Yjk YGL(YC3 YI7)(before_mark gc_m2 Ygg)=true/\ Yjk YGL(YC3 YNK)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiDd {F} base off(s t o:state 64 F)ev rec stmt r writers:Yjk YGL(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->qbb o ev rec s -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s(Y3X base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Y3X base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(YiDa base off s t o ev rec stmt r(YC3 writers)Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold YfYR in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold YC3 in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;refine(reader_invocation stmt s(Y3X base off s o ev rec)_ Ar _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(YqP o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply Ytz;intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(Yfy9 _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHt(set_locals ls(dec_clock x))z ev _ YbOb r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End QcOd.
Module QcOe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcA Qji QBV QZ Qkq Qap Qbl QaV QCw Qbo Qj7 Qs4 QaM QQ Qac Qaq QJ Qab QcOd Q68 QN QSe Qfz Q2L QcOY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(Y3X base off en o ev rec).
Definition YiDe p(s:state 64 F) (writers:mlstring->bool):=forall site f args,writers f=true ->YJ site f args ->Yhc p s(Y3X base off s o ev rec)site f args.
Definition YiDf:=YiDe(before_mark gc_m1 Yby)en YWW/\ (forall s,reached Yby en gc_col s ->YiDe gc_col s YNK) /\ (forall s,reached Yby en Ygg s ->YiDe(before_mark gc_m2 Ygg)s YI7).
Hypotheses(M:mapped en)(Fe:YH ev)(Gap:w2n rec+104<=w2n ev)(Loc:YS2 ev base off).
Lemma YiDg s t p r writers:Yjk YGL(YC3 writers)p=true ->mapped s ->YiDe p s writers ->Inv s ->evaluate(p,s)=(r,t) ->YaX r ->Inv t.
Proof.
intros Check Ms Sites(Bank&Slot)Run Flow.
destruct(YiDd base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q&E).
exact(conj Q(eq_trans E Slot)).
Qed.
Lemma YiDh p mark c a b(s t:state 64 F)r first arm:prefix_target mark[]p=Some(Seq(If c a panLang.Skip)b) ->Yjk YGL(YC3 first)(before_mark mark p)=true ->Yjk YGL(YC3 arm)a=true ->YiDe(before_mark mark p)s first ->(forall u,reached Yby en a u ->YiDe a u arm) ->reached Yby en p s ->Inv s ->evaluate(p,s)=(r,t) ->Yah r ->Inv t \/exists m last,reached Yby en b m/\Inv m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s/\ reached Yby en(Seq(If c a panLang.Skip)b)u/\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDG _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Inv y).
{ intros y v E G;exact(YiDg s y _ v first K Ms Start Is E G). }
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
assert(Iu:Inv u).
{ split;[exact(YqP o pre u ev rec(eq_sym Data)Ipre)|].
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->YaX v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiDg u m _ v arm L(path_mapped _ _ _ _ M Site) (ArmSites u SiteB)Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank&E).
split;[exact(Yho o last t ev rec Exit Bank)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.
Theorem YiDi t r:YiDf ->qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yah r ->Inv t \/exists m last,reached Yby en YcK m/\Inv m/\ evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros(Get&Inc&Reads)Seed Run Flow.
destruct Y48 as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct(YiDh _ _ _ _ _ en t r _(fun _=>false)C1 K1 K2 Get(fun x _ site f args N=>False_rect _(Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct(YiDh _ _ _ _ _ m last r _ _ C2 K3 K4(Reads m Visit)Inc Visit Im Rest Flow)as[(B&Slot)|(u&z&Hit&Iu&Body&Final)].
- left;split;[exact(Yho o last t ev rec Exit B)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.
Definition YiDj {F}(en o:state 64 F)ev rec M Fe Gap:=YiDi ev 112 en o ev rec M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcOe.
Module QcOf.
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
Import QT Qkq Q2L QcLl QAn QcLm QcOM QcOO QcLt QcOS QcOT QaF Qap QaV Qj7 Qs4 Qsl QQ QbF Qf2 Qac Qai Qaq QJ Qab QcOe Q68 Qfz QY QN SiteTracker QG QcNF Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDk input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->YW1(body)h(strlit "increment_nonce")Yi4m ->Yhc(body)h(YiDc h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Slot)Enter Body Fl.
split;[exact(Yi4o input ctxt s0 k lower a u h o ev rec body site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd At)(YLW x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya7 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi57(Some h)input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(YqP o x _ ev rec eq_refl Ix)Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Theorem YiDl input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi9l ev en ->qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yah r ->YiDc en o ev rec t \/exists m last,reached Yby en YcK m/\YiDc en o ev rec m/\ evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R Body Low Me Fr Gap(Get&Inc&Others)Init Run Flow.
refine(YiDj en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
exact(YiD8(Some en)input ctxt s0 k lower a u en o ev rec gc_m1 Yby site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f.
exact(YiDk input ctxt s0 k lower a u s o ev rec gc_col site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiDA(Some s)s o ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCv(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Ygg site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCz(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Ygg site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcOf.
Module QcOg.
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
Import QcA Qji QkC QBV QZ Qkq Q2L QcLl QcLm QwB Q8U QcLt QaF Qap Qbl QaV QCw Qbo Qj7 Qs4 QaM QQ Qac Qai QJ Qab QcOd QcOf Q68 QY QN QG QSe QcNF QcOY QcOe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Lemma YiDm:Yjk YGL(YC3 YPf)prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiDn(w last:S)ret:evaluate(YhP,w)<>(Some(panSem.Return ret),last).
Proof.
unfold YhP;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.
Definition YiDo base off(en o t:S)ev rec r:=exists h z w last v,reached Yby en YcK h/\qbb o ev rec h/\Yj t=Yj z/\ evaluate(YcK,h)=(r,z) /\reached YcK h YhP w/\Y3X base off en o ev rec w/\ evaluate(YhP,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Definition YiDp(en o t:S)ev rec r:=YiDo ev 112 en o t ev rec r.
Theorem creation_launch_cell base off(en o t:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (Y3X base off en o ev rec t \/exists h z,reached Yby en YcK h/\Y3X base off en o ev rec h/\ evaluate(YcK,h)=(r,z) /\Yj t=Yj z) -> (forall h,reached Yby en YcK h ->YiDe base off o ev rec prefix h YPf) ->Yah r ->Y3X base off en o ev rec t \/YiDo base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h&z&At& (Bank&Slot) &Rest&Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->Y3X base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:Y3X base off h o ev rec pre).
{ refine(YiDd base off h pre o ev rec _ v YPf YiDm Mh Fr Gap Loc Bank(Sites h At)Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Yp8(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w YcK h/\ reached Yby en(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq YhP(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDG _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B&E);split;[exact(Yho o z t ev rec Exit B)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Check pre None Exec Logic.I)as(Ipre&Saved).
assert(Iw:Y3X base off en o ev rec w).
{ split;[exact(YqP o pre w ev rec(eq_sym Data)Ipre)|].
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold YiDo;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDn w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
Theorem YiDq input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi9l ev en -> (forall h,reached Yby en YcK h ->YW1 prefix h(strlit "increment_nonce")Yi4m) ->qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yah r ->YiDc en o ev rec t \/YiDp en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap(or_introl(conj eq_refl eq_refl)) (YiDl input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow)_ Flow).
intros h At.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi58(Some h)input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(Yi59(Some h)input ctxt s0 k lower a u h o ev rec Yp8 YcK site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End QcOg.
Module Qru.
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
Import QBv QZ Qkq Q8V QcLv QwB Q8U QaF Qap QaV Qbo Qs4 QJg QQ Qac Qai QJ Qab QcOg Q68 QY QN QG QpF QcNF Qj7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YKs(d:bool)(e:S)ev rec:=inputs92 d e ev rec/\ (forall h,reached(YfB d)e YcK h ->forall w last ex,tail_active h ->reached YcK h YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi5D w) /\ (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Yi45 e ev rec pre).
Definition YiDr d(e t:S)ev rec r:=r=Some(panSem.Return(ValWord(n2w 1))) /\ exists h z w last,reached(YfB d)e YcK h/\qbb e ev rec h/\Yj t=Yj z/\ evaluate(YcK,h)=(r,z) /\reached YcK h YhP w/\YiDc e e ev rec w/\ evaluate(YhP,w)=(None,last) /\Yj t=Yj last.
Theorem YiDs input ctxt s0 k lower(a u e en t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->reached(YfB d)e Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YKs d e ev rec ->evaluate(Yby,en)=(r,t) ->Yah r ->YiDc e e ev rec t \/YiDr d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap((G&Tail) &Seeds&Setup)Run Flow.
destruct(YVN d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
pose proof(Yho e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:Yl en ev 112=Yl e ev 112).
{ unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(reached_trans _ _ _ _ _ _ Handler At)as R.
destruct(YiDq input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low(path_mapped _ _ _ _ Me At)Fr Gap(G en At) (fun h V=>proj1(Tail h(reached_trans _ _ _ _ _ _ At V)))Init Run Flow)as[(Bt&End)|(h&z&w&last&v&V&Hbank&Zframe&Rest&Call& (Bw&Ptr) &Test&Exit&Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(reached_trans _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> &Ret)|(-> &ex& ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(Yi5H input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ Rh Call))Body Low Fr Gap(Seeds h Rh w last ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank))))Call Test)Bw Test)as(B&Keep).
left;split;[exact(Yho e last t ev rec Exit B)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End Qru.
Module QcOh.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv Q8U.
Import QgA QbSb Qgd BBCall BBCopy Qdl QcE QZ Qkq QcMD QcMv QcMH QcMx QcN5 QcN2 QcN6 QcN8 QcMu Q75 Q7K Q4t Qgr Qaw Qb1 Qan QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qah QaI Qcj Qzs QbFL QbFM QcB QrE Qql Qbp QaP QQ QaH QkJ Qac Qai Qay QJ Qaj QY QN QDh QG Qao QmN QpF QcNF QcNH QcNI.
Import QT Qbl Qft QcNJ QcLl QcLm QwB Qab Qj7 Qar QbSR QbSX QpO Qrc Qhx QcNb Qpd QbJ Qbu QcOL QbD QcNL QyV QcOU QcOX Q8V QCG Qs4 QcNl.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import Qzi Q8j QcOb Qru QZ.
Definition YiDt(watch:option(word 64))(a w:RunState):=forall anchor,watch=Some anchor ->Yu0 w anchor/\Yl w anchor 32=Yl a anchor 32.
Definition YiDu(track:bool) (watch:option(word 64)) (a u:RunState)ev rec:=exists w mid,YiDt watch a w/\(track=true ->Yl w ev 112=Yl a ev 112) /\reached Yz a YhP w/\qbb a ev rec w/\Yjb w ev/\ YiA5 w/\(forall anchor,YiBN a u anchor ->Yu0 w anchor) /\ (exists b,reached Yz a(nonce_tail false)b/\ FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\ evaluate(YhP,w)=(None,mid) /\Yj u=Yj mid.
Definition YiDv:=YiDu false None.
Definition YiDw(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaC x ev rec tail ->YaE a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall z,YiAt a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiDv a u ev rec ->YYz start a a u ev rec tail lower/\YiBP a u.
Theorem YiDx input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->YZ a ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->reached QG.entry_call start(YfB d)e ->Yj e=Yj a ->(pair_ready d e ev rec/\ forall h,reached(YfB d)e YcK h ->YW1(before_mark Yp8 YcK)h(strlit "increment_nonce")Yi4m/\ (forall w,reached YcK h YhP w ->Yjb w ev)) /\ YKs d e ev rec/\ (forall h,reached(YfB d)e YcK h ->tail_active h ->forall w last v,reached YcK h YhP w ->evaluate(YcK,h)=(Some(panSem.Return v),last) ->YiA6 h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(YiAr input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(YiAq start lower M H100)as H99.
pose proof(YiAo input ctxt s0 k lower D M U P H99)as H98.
pose proof(YiAm start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9n a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(b1&p1&rows1&n1&bo1&arr1&tx1&log1&builder1&msg1&fence1&first1&_&_&_&Both).
intros d e Op Handler Root Ea.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi9A input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(YfB d)e Yby en ->reached Yby en Ygg w ->Yi5Y w ev/\Yi5b w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi97 input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y9a a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfB d)e Yby en ->reached Yby en branch t -> (branch=gc_col \/branch=YcK) ->Yi9T t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi9b input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi9c w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit) (Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi5f w ev Mw Seed)|]].
exact(Yi6D input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi9N d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h YcK AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi5I input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(YiDU input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(Yi9m input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(YiDB input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(YVN d e en(proj1 Me)R)as(pre&RunP&Eq).
pose proof(Prefix e None pre(reached_root _ _)I RunP Logic.I)as Ip.
split.
+exact(Yho e pre en ev rec Eq(conj(proj1 Ip)(proj1(proj2 Ip)))).
+exact(YiDF input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))en R).
Qed.
Theorem YiDy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->YiDw start lower ->YiCr start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(YiDx input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->forall z,YiAt a z ev rec(if d then 245 else 240) ->u=set_locals(locals a)z ->YiDv a u ev rec).
{ intros d Op z(e&value&t&h&last&Handler&Ea&Hrun&Ez&AtH&Ih&Rlast&Et)Exit.
assert(Decl:Yh(Yax(if d then 245 else 240))=YfB d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea))h AtH)as(SeedN&Fits).
destruct(Yi9p input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w&mid&Sc&Iw&Call&Last).
pose proof(proj2(proj2(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiBN a u anchor ->Yu0 w anchor).
{ intros anchor Seed.
assert(Final:Yj u=Yj last)by(rewrite Exit;change(Yj z=Yj last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(YiBM anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj Iw(conj(Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(Yj z=Yj mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a Yar=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAu start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a Yar=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAv start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End QcOh.
Module QcOi.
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
Import QXZ Qs6 QZ QU QVx QaF Qap QGj QaV QRF Qbo Qs4 Qql QQ Qbc Qac Qai QJ Qab Qru Q68 QYn QN QG Qkh QpF.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiDz input ctxt s0 k lower(a u e t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YKs d e ev rec ->evaluate(YfB d,e)=(r,t) ->Yah r ->YiDc e e ev rec t \/ ((exists v,r=Some(panSem.Return v)) /\YiDr d e t ev rec(Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B&Pl&_) &Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(fun result=>YiDs input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(B&Ptr)|(Bad&_)];[|discriminate Bad].
left;split;[exact(Yho e mid t ev rec Back B)|].
unfold Yl;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVx.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(Eq&h&z&v&last&Visit&Hbank&Zframe&Rest&Reach&W&Test&Exit)].
+left;pose proof(Yho e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
split.
*apply(Yho e w t ev rec Back).
split;[exact(YOV post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(Ytd _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
*destruct(Yhyh post ev rec Fe Gap(proj1 Bp))as(Cls&_&Words&Apart&_).
unfold Yl;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yf9U _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x post w _ Hs Tail)as(ret& ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:Yj t=Yj mid).
{ rewrite Back,(QGj.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End QcOi.
Module QcOj.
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
Import QZ QT QU QbFX QgH Qb1 QaF Qap Qft Qah QQ Qbc Qac Qai Qay QJ Qab Qaj QcOi Qru QYn Qgz QN QG Qao QfP QpF.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiE0 input ctxt s0 k lower(a u:S)op ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec -> (forall(d:bool)h,op=(if d then 245 else 240) ->reached Yz a(YfB d)h ->Yj h=Yj a ->YKs d h ev rec/\ (YiDr d h u ev rec(Some(panSem.Return(ValWord(n2w 1)))) ->Yl u ev 112=Yl h ev 112)) ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfB d)by(rewrite Kind;destruct d;reflexivity).
pose proof(Yjn Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 a(n2w op))=Yi)by exact(proj1 M).
destruct(Yhyh a ev rec Fe Gap Sx)as(_&Hand&_).
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfYf _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx&Normal).
assert(Back:Yj(set_locals(locals a)z)=Yj t')by exact HEnd.
assert(Slot:Yl h ev 112=Yl a ev 112)by(unfold Yl;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
destruct(YiDz input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Ctx HRun Logic.I)as[(_&Eq)|(_&Live)].
+unfold Yl;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+apply Normal.
destruct Live as(Ret&b&y&w&last&At&Bh&Ez&Hit&Bw&Start&Test&End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfYg _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDz input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &Keep)|((v&Bad) &_)];[|discriminate Bad].
assert(Slot:Yl z ev 112=Yl a ev 112).
{ unfold Yl in Keep|-*;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal(@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
pose proof(YI _(Ya2 a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOj.
Module QcOk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbfa Qma QT QU Qam QB7 QzN QJ Qab QN Qa1 QE6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiE1(s t:S)ret parent prev msg:YX6 s parent prev msg(n2w 2) ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists en last z,reached(Yh guestFn_start_child)s YeQ en/\ YX6 en parent prev msg(n2w 2) /\evaluate(YeQ,en)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ reached(Yh guestFn_start_child)s Yf5(YhZ s) /\ evaluate(Yf5,YhZ s)=(None,z) /\en=z/\Y7k s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in Body end.
assert(B:YX6 u parent prev msg(n2w 2)).
{ destruct Bind as(C&Ev&Rec&Msg&Kind);unfold YX6,u,Ya;cbn[set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A&N).
destruct(YdAU _ _ _ _ _ _ _ _ _ A B Body)as(u1&Step1&B1&T1).
destruct(YPm _ _ _ _ _ _ _ T1)as(Guard&T2).
destruct(YdAU _ _ _ _ _ _ _ _ _ N B1 T2)as(en&Step3&B3&T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as<-.
split;[reflexivity|].
change(evaluate(Yf5,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply Yggl;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind))))in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End QcOk.
Module QcOl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbfn Qma Qhw QT QU QC1 QcLv QwB Qb1 QcOk QB7 QxP QzN QJ Qab Qbj QY QN QE6 QcNL Qdl QfZ QbZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiE2(s t:S)ev rec:code s=Yi ->YiA5 s ->YaE s ev rec ->evaluate(YhP,s)=(None,t) ->exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\ YiA5 en/\Ya en(strlit "kind")(n2w 2) /\ (forall key,key=strlit "cm" \/List.In key YfL ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\ reached YhP s Yf5 en/\Yj en=Yj s/\ evaluate(Yf5,en)=(None,z) /\caller=z/\ reached YhP s YeQ caller/\YX6 caller ev rec msg(n2w 2) /\ evaluate(YeQ,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\Yiz caller(strlit "csnap"::YfL).
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp) ((Ev&Rec&_) &_)Run.
destruct(Ydh s t None _ _ Run)as(p&ls&rt&rv&fin&Entry&Body&Exit&_).
assert(At:reached YhP s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs&A&L&_).
pose proof(Yb6m s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)Qbfn.create_args=Some vs)in A.
cbn[Qbfn.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Bind:YX6 entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YiE1 entry fin rv ev rec m Bind Body)as(caller&last&z&Hit&B&RunO&End&Pre&RunP&Data&Snap&Names).
assert(Keys:Yiz caller(strlit "csnap"::YfL)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(YhZ entry),z,caller,last,rv.
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(Ym7 s(YhZ entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yca s(YhZ entry)_ _ _ _ _ _(Ya0 s(YhZ entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(reached_trans _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data(conj(reached_trans _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End QcOl.
Module QcOm.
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
Import QfZ QbZ QZ QC1 QcNL Qab QcNk Qzi QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiE3(s en:S)anchor:Yj en=Yj s ->YiA5 en ->Yu0 s anchor ->Yu0 en anchor.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&sp&fp&_&_&_&Cm&_&_&_&_&Ms&Fs&Room&Sp&Fp) (bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&_&_&T&J&Floor&_&Addr&New&Sent&Read&_&_&_&Ptr&_).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite<-G,Sp in Ptr;injection Ptr as<-.
destruct(Ym7 s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te&Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold Yl;rewrite W;exact Addr.
- unfold Yl;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(Yca s en _ _ _ _ _ _(Ya0 s en bs tx anchor fence first Frame)R).
Qed.
End QcOm.
Module QcOn.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg3 Qbg0 Qhw QT QU QC1 QcOh QaF Qap Qah Qj7 Qs4 QQ QcOl Qac Qai QzN QJ Qab QY QN QG QE6 Qar QyV QwB QcNL QCG Qzi Q8j QcOm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiE4(a caller:S) :=exists b w,reached Yz a(nonce_tail false)b/\reached Yz a YhP w/\ FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\ FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\ (forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).
Import QZ.
Definition YiE5(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiDt watch a caller/\(track=true ->Yl caller ev 112=Yl a ev 112) /\ reached Yz a YeQ caller/\YX6 caller ev rec msg(n2w 2) /\ YiE4 a caller/\(forall anchor,YiBN a u anchor ->Yu0 caller anchor) /\ YiA5 caller/\YZ caller/\qbb a ev rec caller/\Yjb caller ev/\ evaluate(YeQ,caller)=(Some(panSem.Return rv),last) /\Yj u=Yj last/\ exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry/\ Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yj entry=Yj caller/\ evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\ reached Yz a YnP ready/\Yj ready=Yj opened/\ Yiz ready(strlit "csnap"::YfL) /\locals ready=locals caller/\ evaluate(YnP,ready)=(Some(panSem.Return rv),last).
Definition YiE6:=YiE5 false None.
Theorem YiE7 track watch input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YiDu track watch a u ev rec ->YiE5 track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap(w&mid&Tracked&Slot&Rd&Iw&Fits&Index&Tagged& (b&Rb&Fb) &Call&End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiE2 w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)as(msg&en&z&caller&last&rv&Same&Seed&Kind0&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:Yjb en ev)by(change(Yjb(Yj en)ev);rewrite Frame;exact Fits).
destruct(proj1(YiBG en)Seed)as(orig&Initial).
pose proof(YiBI orig input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit Initial Kind0 Names(Yho a w en ev rec Frame Iw)Pre Fit)as(ForOrig&Room&_).
pose proof(proj2(YiBG caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:Yi5A en).
{ destruct Seed as(bs&pl&rows&n&bo&arr&tx&log&builder&m&fence&first&cm&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(Yi5B input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Base(Yho a w en ev rec Frame Iw)Pre)as(Iz&Keep).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite DRun).
assert(Origin:YiE4 a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&fp&_&_&_&_&_&_&_&_&_&Fp&_&_&FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,YiBN a u anchor ->Yu0 caller anchor).
{ intros anchor H.
pose proof(YiE3 w en anchor Frame Seed(Tagged anchor H))as StartRows.
exact(proj1(YiBI anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(Yho a w en ev rec Frame Iw)Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row&Saved).
pose proof(YiE3 w en anchor Frame Seed Row)as StartRows.
destruct(YiBI anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(Yho a w en ev rec Frame Iw)Pre Fit)as(Final&_&WordKeep).
split;[exact Final|rewrite WordKeep;unfold Yl;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(Yl(Yj en)ev 112=Yl a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(YWY input ctxt s0 k lower _ a caller D U P Root Visit Time) (conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C&_&_&Cm&Kind).
destruct(Yghd _ _ _ _ _ _ C Cm Kind Visit RunO)as(entry&opened&frame&ready&Ro&Msg&K&F&E&Rr&Fr&L&Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold Yiz,Ya;rewrite L;exact Keys.
Qed.
Definition YiE8:=YiE7 false None.
End QcOn.
Module QcOo.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbtx QZ Qhw QT Qa4 QU Qc8 QaF Qap Qj7 QQ Qac QzN QJ Qab Qaj Qnk QcOn QN Qkc QE6 Qar QcNL QCG Qzi Q8j.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ QcOh.
Definition YiE9(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiDt watch a caller/\(track=true ->Yl caller ev 112=Yl a ev 112) /\ reached Yz a YeQ caller/\YX6 caller ev rec msg(n2w 2) /\ YiE4 a caller/\(forall anchor,YiBN a u anchor ->Yu0 caller anchor) /\ YiA5 caller/\YZ caller/\qbb a ev rec caller/\Yjb caller ev/\ evaluate(YeQ,caller)=(Some(panSem.Return rv),last) /\Yj u=Yj last/\ exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry/\ Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yj entry=Yj caller/\ evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\ reached Yz a YnP ready/\Yj ready=Yj opened/\ Yiz ready(strlit "csnap"::YfL) /\locals ready=locals caller/\ evaluate(YnP,ready)=(Some(panSem.Return rv),last) /\ exists sp child cr mark mark2 entry0 final out,FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec/\ frame=ValWord child/\YH child/\w2n child+280<=w2n sp/\ FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\ Ya ready(strlit "child_mark")mark/\Ya ready(strlit "child_mem_mark")mark2/\ reached Yz a(Yh guestFn_frame_start)entry0/\mapped entry0/\ globals entry0=globals opened/\(forall addr,~YIJ cr addr ->memory entry0 addr=memory opened addr) /\ Yju entry0 cr ev rec(n2w 2)msg/\ Yl entry0 cr 48=panSem.Word mark/\Yl entry0 cr 56=panSem.Word mark2/\ evaluate(Yh guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\ Yx u=Yx final.
Theorem YiEA track watch(a u:S)ev rec:mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiE5 track watch a u ev rec ->YiE9 track watch a u ev rec.
Proof.
intros Ma Fe Gap(msg&caller&last&rv&Tracked&Slot&Visit&Bind&Origin&Tagged&Launch&Arena&Q&Room&Run&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C&Ev&Prev&_).
destruct Arena as(hp&fp&sp& (_&Fe0&Se0) &_&_&Floor&Low&_).
destruct(Yft caller ev rec(proj1(proj1 Q)))as(top&H&_&Le).
rewrite Se0 in H;injection H as<-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite<-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(Y7E en opened ev fp sp frame(proj1 Me)Ev Fe0 Se0 Floor Low ltac:(lia)Fe Open)as(child& -> &Fr&End&_).
destruct(Y5o en opened ev rec(n2w 2)msg _(proj1 Me)Ev Prev K M Open)as(c&cr& [= <-] &_&Cur&OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:Yju ready cr ev rec(n2w 2)msg)by(change(Yju(Yj ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhA5 Yz a ready last cr ev rec(n2w 2)msg mark mark2 rv After(path_mapped _ _ _ _ Ma After)CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&A&B&Body&Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(Yx(Yj u)=Yx final);rewrite Exit;exact Fin.
Qed.
Definition YiEB:=YiEA false None.
End QcOo.
Module QcOp.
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
Import QcNj QfZ QbgU Qdl QD8 QZ QU Qtt QcNL QN Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiEC(s en:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yl en msg off=Yl s msg off) ->Ya s(strlit "cm")msg ->YiA5 s ->Ygio en msg/\exists key,YiBA en msg key.
Proof.
intros Frame J Cells Cm(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&m&recipient&sender&sp&fp& (R&Ix&Fld&Links) &Log&Mark&Name&Recv&B&Send&A&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
pose proof(Yq1 s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,Ycp bs tx anchor fence first s key ->Ycp bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yca s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yv4 s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(Yca s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(Yv4 s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient(or_intror B)))))).
Qed.
End QcOp.
Module QcOq.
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
Import ListNotations.
Import Qc1S Qc1B QyV Qc1M QZ QU QwB QaF Qaa Qap QaG QbD QzN QJ QaU Qab Qbv QcOn QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiED(start d t s last:S)ev(rec:word 64)child cr sp fp rv lower:reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,t) ->lower<=clock t ->reached Yz d YeQ s ->evaluate(YeQ,s)=(Some(panSem.Return rv),last) ->Yj t=Yj last ->YiE4 d s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yl t cr 48=panSem.Word sp ->Yl t cr 56=panSem.Word fp -> (forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YhNL t child cr ->YhNd start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit(b&w&Rb&Rw&Fbw&W&Names)Fr Gap(p&Ptr&Base&Len&Fit)Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as<-.
unfold Ya in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as<-.
assert(Cut:forall q y,reached Yz d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(YaP _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists(nonce_tail false),b,YeQ,s,last,rv.
pose proof(YaP _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj(or_intror eq_refl)(conj Rb(conj(N.le_trans _ _ _ Time(Cut _ _ Rb)) (conj(or_intror eq_refl)(conj Visit(conj Call(conj(N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last)_)))))))).
assert(Mark:load_table(memory t)cr 56=fp)by(change(theWord(Yl t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory s)ev i).
{ intros i Bound;unfold load_table;rewrite Upper;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhMz;rewrite !Fields by lia;auto.
- split.
+refine(YhNc start d t t cr _ _ _(reached_root _ _)Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists YhP,w,YZq;refine(conj(reached_trans _ _ _ _ _ _ Root Rw)(conj _(conj(Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-.
Qed.
End QcOq.
Module QcOr.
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
Import ListNotations.
Import QHO Qc1x QbgV QbgU QZ QT Qag Qa4 QU QcOp Qgp Qhh Qco Qc8 QaF Qaa Qain QbQ Qap QiK Qbk QaG QbD Qah QbP Qj7 QQ QbF Qj1 Qg5 Qxf Qqk Qac Qai QzN QJ QpW QcOo QjY Qlr QY QN QG QdU Qwz Qae Qar QfZ QcOq Qc1M Qc1S Qab QCG QcNl QcNj QcNk Qzi Q8j Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiEE track watch input ctxt s0 k lower(d t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz d ->mapped d ->YH ev ->w2n rec+104<=w2n ev ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Yz,d)=(None,t) ->YiE9 track watch d t ev rec -> (track=true ->Yl t ev 112=Yl d ev 112) /\ (forall anchor,watch=Some anchor ->Yl t anchor 32=Yl d anchor 32) /\ YhNd(set_clock k s0)d t ev lower/\Yeu d t ev rec/\ (exists caller,reached Yz d YeQ caller/\qbb d ev rec caller/\Yjb caller ev/\ (forall i,i<280 ->Yl t ev i=Yl caller ev i)) /\ YiBP d t/\exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yju t cr ev rec(n2w 2)msg/\Yad t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run(msg&s&last&rv&Tracked&Slot&Visit& (Cs&Ev&Old&Cm&_) &Origin&Tagged&Launch&Arena&Q&Fits&Call&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed&sp&child&cr&mark&mark2&entry&final&out&Sp&Le& -> &Fr&End&Cur&W1&W2&LocalStart&Men&Gentry&Keep&Link&Cell48&Cell56&Body&Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&top&_&_&_&_&Name&_&_&_&_&_&_&Size&Sc&_).
unfold Ya in Name;rewrite Cm in Name;injection Name as<-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp&fp&st& (Hp&Fp&St) &Ord).
rewrite Sp in St;injection St as<-.
pose proof Ord as(_&Limit&Floor&Low&_).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen;auto).
pose proof P as(_&Fe&Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:Yrz en)by(exists rec;now rewrite Gen).
assert(Em:empty_word en).
{ destruct Q as((((_&_&Emp&_) &_) &_) &_);unfold empty_word;rewrite Gen;exact Emp. }
pose proof(YH7 en opened ev msg fp msg _(ValWord child)Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr0& [= <-] &Act&Cur0&Bottom&Gap&Placed&_).
rewrite Cur in Cur0;injection Cur0 as<-.
destruct(YVJ en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXu en opened ev(n2w 2)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl s msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(Registered:forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(Yao key _ C(Yh guestFn_frame_open,en) (proj1 Me)H _ _ Open);exact(f_equal(fun g=>FLOOKUP g key)Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
*exact Hp.
*unfold Yn;rewrite Gentry;exact Ho.
*exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
*exact(conj(N.le_refl _)Limit).
*exact(Registered _(or_intror(or_introl eq_refl))).
*exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
*now rewrite(proj2 Men),(proj2 Ms).
*rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
*intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i&I& ->);rewrite Yq in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbU _ _(YbM _ 10)_ Check en opened _(proj1 Me)Open),Gen;reflexivity. }
pose proof(YiEC s entry msg hp TableFrame Journal(fun i I=>Fields i ltac:(lia))Cm Launch)as Seeds.
destruct Seeds as(Rows&key&Seed).
assert(Paid:Yz1 entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(YfS1 en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YuF opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbVf en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygit input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef&CurF&Watch&_&Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite Yq in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold Yl;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,Yu0 s anchor -> (exists bs tx fence first,Yci t bs tx anchor fence first key) /\Yl t anchor 32=Yl s anchor 32).
{ intros anchor AtLaunch.
pose proof(YiBF s msg anchor Cm AtLaunch)as StartRows.
pose proof(YiBC s entry msg anchor hp TableFrame Journal(fun i I=>Fields i ltac:(lia))StartRows)as RowsAtEntry.
pose proof(YiBD input ctxt s0 k lower d t entry final child cr msg key out anchor D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr(proj1(proj2 Paid)) (proj2(proj2 Paid))RowsAtEntry(proj1 Seed)Body Final)as(Key&WordKeep).
split;[exact Key|exact(eq_trans WordKeep(YiBE s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row&Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YhNO input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out D Init(reached_trans _ _ _ _ _ _ Root Ro)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Gentry Keep(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr(or_intror Paid)U Pairs(N.le_trans _ _ _ Time Cl)Body)as Bank.
unfold Ya in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&saved&_&_&_&_&_&_&_&_&_&Mk&_&_&Fm).
unfold Ya in Mk;rewrite W2 in Mk;injection Mk as<-.
refine(YiED _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0(proj2 Q)Fm W1 W2 _ _ _ Upper(YhNN final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y9t child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell48.
- unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y9t child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y9t child cr cr 16 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(Yl t child 112=panSem.Word msg).
unfold Yl;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
- unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y9t child cr cr 40 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+unfold Yl;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,Yq in High by lia;lia].
+split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor(Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i I Ne;unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y9t child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yju;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- destruct(YdZq en opened ev(n2w 2)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YjP opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold Yn8 in I;apply Above;rewrite Yq by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yem final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(YhON input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
End QcOr.
Module QcOs.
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
Import QcLj Qbt Qlu Qbcb QFf QSI QfZ Qvv QFY Qdl QbZ QeA QT QU QcLx Qkq QcN0 QcNR QcNO QcMw QcN5 Qb3w Qan QaF Qaa Qap QaG Qtt Qf8 QrE QQ QbF Qba Qbc Qac Qw7 QWL Qai QJ Q8j QY QN Qc5 QG Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Definition YiEF msg(d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,w2n YG<=w2n bs/\Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ Yci s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yaj bs tx/\YH ev/\YF s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma YiEG msg(d s t:S)ev:YiEF msg d s ->YF s ev ->gas_step s t ev ->YYV s t ->YiEF msg d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YTV s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymd bs tx msg fence first s t sender Pass Key).
+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Yq1 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma YiEH msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiEF msg d s ->QJ.entry_call s(strlit "is_account_alive")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->YiEF msg d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi5K input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yca z q bs tx msg fence first ca(Ya0 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Yi4b en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymd bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya0 z q _ _ _ _ _ eq_refl X(Pass X(Ya0 s en _ _ _ _ _ eq_refl X R))).
- refine(Yd0 z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(YiAH input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr(Yd0 s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma YiEI msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiEF msg d s ->QJ.entry_call s(strlit "account_deployable")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,YDQ(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya0 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi9R input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(YiAB input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yd0 s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qlu.Yfz s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya0 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yd0 z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YTV s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ymd bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiEJ msg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) -> (forall w s,reached Yby en Ygg w ->evaluate(YsG,w)=(None,s) ->YiEF msg a s) ->exists child,YDQ t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi9M en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYy,YgZ2 in E,Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye4I _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiEH msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9a ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiEG msg a q x ev Post Active Gas Names)as X.
unfold YIm in PathX,Reach.
destruct(Ye4I _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3w.YUE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiEI msg input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcOs.
Module QcOt.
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
Import Qjr Qbt QWa QSI QfZ QQ0 QbeX Qbgd Qdl QbZ QkC QZ QT QU Qkq QcMJ Q0f QC0 QcNT QcMH QcMx QcMr QwB Q7n QcMs Q4t Qko Qmv Qan Qco QaF Qaa Qap QP6 QFc QaG Qah Qtt Qf8 Qj7 QrE Qsl QQ QbF Qba Qac Qw7 QSU QQH QWL Qai Qbr QJ Qab Qaj Q8j QcOs Qbv QY QN Qc5 QG Qae Qby QpF Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YiEK msg(a s:S)ev:=exists bs pl rows n bo arr tx log builder fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\YjZ s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd5 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma YiEL msg(a s t:S)ev:mapped s ->YiEK msg a s ev ->evaluate(YsG,s)=(None,t) ->YiEF msg a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(YZV s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Y9O s t ev(load_table(memory s)ev 168)ca M K Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(YiAR s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ymd bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
Theorem YiEM input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YJh a h ev bs tx msg fence first ->reached Yby h Ygg w ->Yi5Y w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->YiEK msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycp bs tx msg fence first c addr).
{ refine(Ymd bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya0 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6k input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfg z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5Z w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjZ w msg 152).
{ apply(Y9a z w msg Frame);apply Linked;apply(Y9a x c msg eq_refl).
refine(Yi6S h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yua c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi92 Yi94 warming_closed Yby warming_spine h w Ygg(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yek7(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yca z w bs tx msg fence first ca(Ya0 z w _ _ _ _ _ Frame) (Yca c z bs tx msg fence first ca Move(Yca x c bs tx msg fence first ca(Ya0 x c _ _ _ _ _ eq_refl) (YTV h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YK9 c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymd bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya0 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yn x hp);unfold Yn;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yq1 h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yd0 z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi4R input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YZU input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yl(Yj w)ev 168=Yl(Yj w)msg 152);rewrite Frame.
change(Yl z ev 168=Yl z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yl z ev 168=Yl x msg 152).
assert(MsgX:Yl x msg 152=Yl h msg 152).
{ unfold Yl;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YKL input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yl;apply Keep;intros i In E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Definition YiEN(a u:S)msg:=forall(second:bool)e h ev rec w last,reached Yz a(YfB second)e ->Yj e=Yj a ->reached(YfB second)e YcK h ->qbb a ev rec h ->reached YcK h YhP w ->evaluate(YcK,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yj u=Yj last ->forall en,reached(YfB second)e Yby en ->reached Yby en YcK h ->exists owner bs tx fence first ca,YJh a en owner bs tx msg fence first/\ Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152.
Theorem YiEO input ctxt s0 k lower(a u:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YiEN a u msg ->YiBN a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
change(reached(YfB second)e YcK h)in AtH.
destruct(Yi9N second e h(proj1 Me)AtH)as(en&Entry&Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)as(owner&bs&tx&fence&first&ca&Tables&Addr&K&Link).
assert(Warm:forall b s,reached Yby en Ygg b ->evaluate(YsG,b)=(None,s) ->YiEF msg a s).
{ intros b s Hit Body.
pose proof(proj2(YiEM input ctxt s0 k lower a u en b owner bs tx msg fence first D U P Site Gc Run Low Men Tables Hit)ca Addr K Link)as Index.
exact(YiEL msg a b s owner(path_mapped _ _ _ _ Men Hit)Index Body). }
destruct(YiEJ msg input ctxt s0 k lower a u en h YcK D U P Site Gc Run Low Men Path(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact Contract.
Qed.
End QcOt.
Module QcOu.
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
Import Qjr QbYl QEb QbiJ QT QU Qan Qah QmG Qf8 QQ QbF Qac Qai QJ Qnu QY Qbh QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiEP {F}(s:state 64 F)bs tx key:=Ycv bs key \/ (Yfp s tx 8 20 key/\Yfp s bs 72 20 key).
Theorem YiEQ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiEP s bs tx key ->Ya s(strlit "addr")key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->YIG bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yet s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygo s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YgQg input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YMw input ctxt initial k(Yh guestFn_get_account)s s t ret(YIG bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(YgQb bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y6n bs pl rows n bo arr tx log builder msg fence first s u v A(YgQb bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y6n bs pl rows n bo arr tx log builder msg fence first s u v A(YgQc bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Y6n bs pl rows n bo arr tx log builder msg fence first s en last A(Ygo5 input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key(YoZ s en tx 8 20 key Fr TxKey) (YoZ s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QcOu.
Module QcOv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbYl QuM QbOl Qdl QKv QzG Qb2 QZ QT QU QoG Qb1 Qan QaF Qap QaG Qft QbD Qf8 QaV Qpf Qsl QDV QQ Qac QUq QYI QSU Qai Qaq QJ Qab QcOu Qnu QY QaJ QN QG Qak Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiER input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (YiEP x bs tx key \/Yet x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(Ygo en bs tx key(proj2(proj2 Ien)) (YC6 x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(proj1(proj2(YgQg input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Tx Bl Arg(proj1 Ien)))). }
assert(Q:YiEP en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoZ x en _ _ _ _ eq_refl Tx)(YoZ x en _ _ _ _ eq_refl Bl)). }
destruct(YiEQ input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien)as(_&Kept&_).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiES input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Ycp bs tx msg fence first x addr) ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi6G op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiER input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiET input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->sender_site site=true ->YJ site(strlit "get_account")args ->forall x p ls rt r z,reached(YeM op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysk a u e x z Yb8 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiES input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YLy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a x addr Reg Key)).
Qed.
End QcOv.
Module QcOw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QbgL Qdl QT QcMG QcMF QcMP Qan QaF Qap QcB Q6b Qbo Qsl QQ Qba Qac Qw7 QcOH QSU QWL Qai QJ QcOa QcOY QP3 QcOv QY QN QG QpF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEU input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->QcMP.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:YhzG e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(YiDS msg 32 start e pre e d ev rec r(or_intror(YhzI e msg Msg))C Root M Fr Gap _(YiDQ e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiCj input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi6P start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi6O start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCl e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLy 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymd bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgiH e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiER input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOw.
Module QcOx.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qdl QZ QcNY QcNV QcMH Qaw Qb1 Qko Qan QaF Qap QbD Qah Qzs Qf8 QbFL QbFM QcB QrE Qql QQ Qac Qai QJ Qab Qaj Q8j QcOt QY QN Qc5 QG QdB Qkg Qa0 Qar QBv Qkq Q0f QfZ QU Qbo QcOw QcOY QpF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiEV input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->YZ a ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->forall d e,reached Yz a(YfB d)e ->Yj e=Yj a -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yd0 a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YiEU input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(YiAe input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAY input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y9a a e msg Ea Init))))].
Qed.
Lemma YiEW input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->YZ a ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->YiBN a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(YiEO input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea)en AtG)as(Seed&ca&Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End QcOx.
Module Q91.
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
Import QfZ Qyi QU Qkq Q0f QwB Qb1 Qko QaF QaG QQ Qac Qai QJ Q8j QcOs Qzi QcOt QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiEX input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->reached Yby en YcK h ->YaE h ev rec ->reached YcK h YhP w ->evaluate(YcK,h)=(r,t) ->YrA r ->Yu0 w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached Yby en Ygg w ->YiEK msg a w ev).
{ intros w0 At;exact(proj2(YiEM input ctxt s0 k lower a u en w0 ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcK) ->exists child,YDQ h child msg).
{ intros branch h0 At Kind;refine(YiEJ msg input ctxt s0 k lower a u en h0 branch D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YiEL msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child&Packet).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1 Stack))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
exact(YiBL msg input ctxt s0 k lower a u h w t ev rec r D U P Site(reached_trans _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow).
Qed.
End Q91.
Module QcOy.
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
Import Qbt Qbf QSI QfZ QbZ QbiJ QZ QT QU Qkq QcM2 Q75 Q4t QoG QaF Qap Qbl QrE Qsl QQ Qac Qai Qkm Qaq QJ Q68 QcOt Qfz Qfv Qnu QjJ QY Q4V QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiEY msg(a s:S)ev:YiEK msg a s ev ->Yi5b s ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9(split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.
Lemma YiEZ msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiEK msg a s ev ->YJ site(strlit "is_account_alive")args ->Yhc(before_mark gc_m2 Ygg)s(Y3X msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi5R input ctxt s0 k lower a u s o ev rec gc_m2 Ygg site args D U P Site R DRun Low M Fr Gap Here(Yi5f s ev M(YiEY msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Yfj _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(YiEL msg a s w ev M Seed Warm)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yip(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfg w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya0 w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlJ en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx&Bl).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
cbn[Yh body guestFn_is_account_alive]in V,Body.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ V Body)as(values&b&l&ty&val&mid&last&Eval&Lk&AtB&Read&Tail&Post&Frame&ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:Ya en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as<-.
assert(Fo:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=Yi)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(Ygo5 input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first D AtB U P Read Tm Floor ca(YoZ en y _ _ _ _ eq_refl Tx) (YoZ en y _ _ _ _ eq_refl Bl)eq_refl(YTt en y _ _ _ _ _ _ _ _ _ _ _ _(proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(YI _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check sx last _(proj1 My)Post)as Data.
unfold Yl;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
Qed.
End QcOy.
Module QcOz.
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
Import QB4 Qqz QZ QT Qkq Q2L QcLo QwB Q8U Qli Qaw QaF Qap Qbl Qah QaV Qj7 QQ Qf2 Qac Qai QgV Qaq QJ QcOg QcOe Q68 Qfz QY QN SiteTracker QG Qos.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiEa msg input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->w2n(msg+n2w 32)%w+8<=scratchStart ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->Yhc(before_mark mark body)h(Y3X msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4s input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxt _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMo start a Yz lower site' x args Map(Qaw.Yaa _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YI3(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YTT(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
rewrite<-Fits;unfold Yl;apply Outside;left;lia.
Qed.
Theorem YiEb msg input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->YiDf msg 32 en o ev rec -> (forall h,reached Yby en YcK h ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc(before_mark Yp8 YcK)h(Y3X msg 32 h o ev rec)site(strlit "increment_nonce")args) ->qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yah r ->Y3X msg 32 en o ev rec t \/YiDo msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap(or_intror Below) (YiDi msg 32 en o ev rec Me Fr Gap(or_intror Below)t r Writers Init Run Flow)_ Flow).
intros h At site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(YiEa msg input ctxt s0 k lower a u h o ev rec Yp8 YcK site args D U P Site(reached_trans _ _ _ _ _ _ R At)Body Low Below Fr Gap Here).
Qed.
End QcOz.
Module QcP0.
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
Import Qbt Qbcb QSI QfZ QbZ QT Qkq QcM1 QcN0 QcMD QcMC Q75 Q4t QaF Qap Qbl QrE Qsl QQ QbF Qf2 Qac Qai Qkm Qaq QJ QcOy QcOs Q68 QcOt Qfz QjJ QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiEc msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiEK msg a s ev ->YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)s(Y3X msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi5P input ctxt s0 k lower a u s o ev rec gc_m2 Ygg site args D U P Site R DRun Low M Fr Gap Here(Yi6D input ctxt s0 k lower a u s ev D U P Site R DRun Low M(YiEY msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYy,YgZ2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(YiEH msg input ctxt s0 k lower a w fin b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (YiEL msg a s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
pose proof Post as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&f0&i0&ca0&sender0&child&sp0&_&_&_&_&_&_&Active&_).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi6C child q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiEG msg a q x child Post Active G Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&owner&sp&Floor&Ix&Created&K&Order&Owner&Ev&Sp&SpLow&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Ya0 x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(Yi9Q input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Ev Sp SpLow Floor Order Addr(Yca x en bs tx msg fence first ca Enter Created) (Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QcP0.
Module QcP1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt QWa Qbgd Qdl QT Qkq QcLl QcMr QcMu Q7K QaF Qbl Qsl QQ Qac Qw7 QWL Qai Qaq QJ Q68 QcOv Qfz QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiEd input ctxt s0 k lower(a u h o:S)ev rec bs tx msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->YJ site(strlit "get_account")args ->Yhc(before_mark gc_m1 Yby)h(Y3X msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&_)Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split.
{ refine(Yi4h input ctxt s0 k lower a u h o ev rec gc_m1 Yby site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite<-Slot.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yi90 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysk a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
exact(YiER input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr Decl U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcP1.
Module QcP2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt QZ QT Qkq Q4t Qaa Qbl Qsl QQ Qbr Qkm Qaq Q68 QcOt Qfz QjJ Q4V QN Qau Qat SiteTracker QbnJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma creation_warm_word a(s o:S)ev rec site args msg:mapped s ->w2n rec+104<=w2n ev ->YiEK msg a s ev ->YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(Y3X msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fe&Ev&Link&Tr&K&Key&I&_)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi5a s o ev rec site args M Fe Gap(Yi5Z s ev bs pl rows n bo arr tx log builder msg fence first(proj1 I)Link)Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YSu)s site x)in Route.
assert(E:x=s).
{ destruct(YdW _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F en z ex(proj1 M)Body). }
pose proof(YTt s en _ _ _ _ _ _ _ _ _ _ _ _(proj1 I)eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yl s msg 152=Word(Yo peer))in Slot.
assert(S168:Yl en ev 168=Word(Yo peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo&Span&Top).
assert(Away:Yau(fun c len=>c=fence/\len=w2n first-w2n fence)peer).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygxe en z ev hp peer addr rv fence(w2n first-w2n fence)M Ev(conj(Ycr en ev 168 M Fe ltac:(lia)eq_refl)S168)Addr(proj1(proj1 Gr _ Member))Hp Lim Body Lo Span Top(proj1(YfV _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcP2.
Module QcP3.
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
Import QfZ QU Qkq Q2L Q0f QwB Q7K Qko QaF Qbl QaV Qj7 QQ Qac Qai Qaq QJ Q8j QcOy QcOz QcP0 QcOg QcP1 QcP2 QcOs Q68 QP3 QcOt Qfz QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiEe(en o:S)ev rec msg:=forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcK/\root=before_mark Yp8 YcK) ->reached Yby en branch h ->(exists child,YDQ h child msg) ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc root h(Y3X msg 32 h o ev rec)site(strlit "increment_nonce")args.
Theorem YiEf input ctxt s0 k lower(a u en o t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->YiEe en o ev rec msg ->qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yah r ->Y3X msg 32 en o ev rec t \/YiDo msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y0n en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10(split;[assumption|]);exact Aa. }
assert(Root:YhzG en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached Yby en Ygg w ->YiEK msg a w ev).
{ intros w At;exact(proj2(YiEM input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcK) ->exists child,YDQ h child msg).
{ intros branch h At Kind;refine(YiEJ msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiEL msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(YiEb msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap(YhzI en msg Root)_ _ Init Run Flow).
2:{ intros h At;exact(Nonce YcK h _(or_intror(conj eq_refl eq_refl))At(Contract _ _ At(or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
exact(YiEd input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At(Contract _ _ At(or_introl eq_refl))site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rw.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap(Ready w At)Here).
+apply bool_decide_spec in A;subst f.
exact(YiEZ msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
+apply bool_decide_spec in B;subst f.
exact(YiEc msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
Qed.
End QcP3.
Module QcP4.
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
Import Qbt QWa QfZ Qdl QbZ QZ QT Qkq QAn QcLm QcN1 QHr QwB QaF Qaa Qap Qs4 Qsl QQ QbF Qf2 Qac Qai QJ Q8j QcP3 QY QN Qau Qc5 SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiEg input ctxt s0 k lower(a u en o:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YiEe en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At(child&Packet)site args Here x p ls rt r z Route(Bank&Slot)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Y8 _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YLW x site _ args p ls rt Here Enter)).
- exact(proj2(Ysk a u h x z Yp8 YcK site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi9S h x child hit site args Mh Act L Here)as(Gas&Names& ->).
all:destruct(YiBJ h x child msg Packet Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Owner&Active&Tables&Sender&Key&J&Floor&_);destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QWa.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yd0 x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qdl.Ycp bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(QbZ.Ya0 x c _ _ _ _ _ eq_refl)Created));split.
all:try solve[refine(Yi4n input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(YqP o x c ev rec eq_refl Bank));right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all:rewrite<-Slot;unfold Yl;refine(proj1(YiA2 input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time)_ _);destruct(proj1 Tables)as(hp&_&_&_&_&_&_&_&_&_&Fit&_);unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcP4.
Module QcP5.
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
Import QBv QXZ QfZ QZ QU Qkq Q0f QVx QwB Qko QaF Qap QGj QaV QRF Qbo Qj7 Qs4 QQ Qbc Qac Qai QJ Qab QcP4 QcP3 Q68 QcOY QP3 QY QN QG Qkh QpF.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiEh d(e t:S)ev rec msg(r:option(result 64)):=exists en h z w last v mid,reached(YfB d)e Yby en/\reached Yby en YcK h/\ qbb e ev rec h/\Yj t=Yj z/\evaluate(YcK,h)=(mid,z) /\ reached YcK h YhP w/\Y3X msg 32 e e ev rec w/\ evaluate(YhP,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/ (v=r/\mid=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Theorem YiEi input ctxt s0 k lower(a u e t:S)d ev rec r bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre) -> (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) ->evaluate(YfB d,e)=(r,t) ->Yah r ->Yl t msg 32=Yl e msg 32 \/YiEh d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in*.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Saved).
assert(Q:qbb e ev rec en)by exact(YqP e pre en ev rec(eq_sym Data)(conj Banks Buffer)).
assert(Msg:Yl en msg 32=Yl e msg 32).
{ unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>YiEf input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link(YiEg input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap)Q)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(_&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;unfold Yl;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_&Bad)|(E&_)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVx.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;pose proof(Yho e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call Men).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(YYo post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls&_&Words&Apart&_).
unfold Yl;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yf9U _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+destruct Cases as[(-> &Eq)|(_&err&Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x post w _ Hs Tail)as(ret& ->).
assert(Final:Yj t=Yj mid).
{ rewrite Back,(QGj.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QcP5.
Module QcP6.
Import SourceSemantics Parameters SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbfn Qma QZ QT QU QC1 QcLu QwB QaF Qap QQ Qac Qai QJ Qab QY QN QG Qzi QcLv Qau Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiEj msg input ctxt s0 k lower(a u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yf5 s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->Yi5E s msg ->Ya s(strlit "kind")(n2w 2) -> (forall m,Ya s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->evaluate(Yf5,s)=(None,z) ->Yl z msg 32=Yl s msg 32.
Proof.
intros D start U P Root Rd Body Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Kind Sp Pre.
pose proof(proj1(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Rd Body Cut M T J Floor Cm Cell K Kind(Sp m Cm)Pre))as Words.
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound&_).
pose proof(w2n_lt hp);unfold Yl;apply Words;unfold YD;rewrite Yq by lia;lia.
Qed.
Lemma YiEk msg input ctxt s0 k lower(a u w last:S)ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped w ->Yu0 w msg ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yl last msg 32=Yl w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_&_&_&_&_&Sp&_)Run.
assert(Seed:Yi5E w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi5F msg w last ex(proj1 Mw)Seed Run)as(s&z& (Ready&Kind&Name) &At&Frame&Pre&Data).
assert(Sp0:forall x,Ya s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold Ya in H;rewrite Name,Cm in H;injection H as<-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(YiEj msg input ctxt s0 k lower a u s z D U P Root(reached_trans _ _ _ _ _ _ Rd At)Body Cut(path_mapped _ _ _ _ Mw At)Ready Kind Sp0 Pre)as Saved.
unfold Yl in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End QcP6.
Module QcP7.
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
Import QBv QfZ QZ QT QU Qkq QbFX Q0f QwB QgH Qb1 Qko QaF Qap Qft Qah Qbo Qj7 QQ Qbc Qac Qai Qay QJ Qab Qaj Q91 QcOi QcP5 Qru QcP6 Q68 QcOY QP3 Qgz QY QN QG Qao QfP QpF.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiEl d(e t:S)ev rec msg:=exists h z w last,reached(YfB d)e YcK h/\qbb e ev rec h/\Yj t=Yj z/\ evaluate(YcK,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached YcK h YhP w/\ Y3X msg 32 e e ev rec w/\evaluate(YhP,w)=(None,last) /\Yj t=Yj last.
Lemma YiEm input ctxt s0 k lower(a u:S)op ev rec bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->w2n(msg+n2w 32)%w+8<=scratchStart -> (forall(d:bool)e,op=(if d then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec/\ (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) /\ (YiEl d e u ev rec msg ->Yl u msg 32=Yl a msg 32)) ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfB d)by(rewrite Kind;destruct d;reflexivity).
pose proof(Yjn Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 a(n2w op))=Yi)by exact(proj1 M).
destruct(YYo a ev rec _ Fe Gap Sx Below)as(_&Hand&_).
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfYf _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&Normal).
assert(Back:Yj(set_locals(locals a)z)=Yj t')by exact HEnd.
destruct(YiEi input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Below Setup Sender HRun Logic.I)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw&Start&Test&End&Cases)].
+unfold Yl in Eq|-*;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq, (f_equal(@memory 64 _)En:memory h=memory a);reflexivity.
+destruct Cases as[(-> & -> &_)|(_&_&err&Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(reached_trans _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfYg _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDz input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&_).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yl z msg 32=Yl a msg 32).
{ change(Yl(Yj z)msg 32=Yl(Yj a)msg 32);change(Yj h=Yj a)in En;rewrite HEnd,<-En.
destruct(YiEi input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low Mh Fe Gap Below Setup Sender HRun eq_refl)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw& (Bank&Saved) &Test&End&Cases)].
- exact Eq.
- destruct Cases as[(_&_&val&Bad)|(-> & -> &_)];[discriminate Bad|].
destruct(Sender en Path)as(Seed&ca&Arg&Key&Link).
pose proof(reached_trans _ _ _ _ _ _ AtH Path)as R.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R At)Bw)as Visit.
pose proof(YiEX input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca D U P Root R Call Low(path_mapped _ _ _ _ Mh Path)Gap Seed Arg Key Link At(proj1(proj1 Bh))Bw Hit(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(YiEk msg input ctxt s0 k lower a u w last exn D U P Root Visit Call Low(path_mapped _ _ _ _ M Visit)Rows Test)Saved). }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
pose proof(YI _(Ya2 a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcP7.
Module QcP8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgd BBCopy Qab QcE QZ Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QbD Qah Qbp QaP QQ QbF QaH QkJ Qac Qai Qay QJ QY QN QDh QG Qao Qar.
Import QcOh Qhx Qzi Q8j QcOn QcOo QcOr Qj7 QgA Qb2 Qco Qan Qf8 Qdl QcOx QcP7 QP3 QcNH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiEn input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->forall bs pl rows n bo arr tx log builder msg fence first,Ym3 bs pl rows n bo arr tx log builder msg fence first a ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ybi a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiDx input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&Ix0&_&_&_&Fields&Rows).
pose proof(proj1 Ix0)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof(proj1 Ix)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as<-.
assert(Link:Yl a ev 168=Yl a msg 152).
{ rewrite !Ybx,(proj1 Links);reflexivity. }
pose proof(Yi9n a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:YhzG a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix)Floor)).
refine(YiEm input ctxt s0 k lower a u(w2n op)ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex(YhzI a msg Root)_).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
destruct(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup&Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yl e msg 32=Yl a msg 32)by(unfold Yl;now rewrite Mem).
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiBN a u anchor ->Yu0 w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiBM anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Contract:YiBN a u msg).
{ exact(YiEW input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:YiDu false(Some msg)a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as<-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiE7 false(Some msg)input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiEA false(Some msg)a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(YiEE false(Some msg)input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
Qed.
End QcP8.
Module QcP9.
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
Import QuM QeA QT Qag Qb1 QP6 QQ Qai Qcc QJ Qaj QN Qkc QG Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiEo(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.
Lemma YiEp(start s:S)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_get_account)s ->lower<=clock s ->YZ s.
Proof.
intros M B U P Site Time.
refine(Yld YiEo start s(Yh guestFn_get_account)lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.
Lemma YiEq {F} op(h pre:state 64 F): (op=241 \/op=242) ->mapped h ->evaluate(YeM op,h)=(None,pre) ->FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(Yao _ _(proj2(proj1 journal_globals_fixed)) (YeM op,h) (proj1 M)_ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
Local Opaque evaluate guestAst Yi.
Lemma YiEr(s t pre:S)ev rec rv:mapped s ->YZ s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->Yx pre=Yx t ->YaE pre ev rec ->w2n rec+104<=w2n ev ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M(hp&fp&sp& (_&_&Sp) &_)Run Data Ex Gap.
destruct(Yft pre ev rec Ex)as(p0&Ptr&_&Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(YK9 s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as<-.
exists sp;split;[exact Sp|lia].
Qed.
End QcP9.
Module QcPA.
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
Import Qbf QuM QKv Qji QT QbJs Qsl QaM QQ QbF Qa7V Qac Qaq QJ Qaj QN Qak.
Open Scope N_scope.
Import ListNotations.
Lemma YiEs op:(op=241 \/op=242) ->exists sh args tail,prefix_target sender_site[] (YeM op)=Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\ arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with|- context[prefix_target sender_site nil(YeM ?op)] =>let t:=eval vm_compute in(prefix_target sender_site nil(YeM op))in lazymatch t with Some(DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst Yi.
Lemma YiEt {F} op(h pre:state 64 F): (op=241 \/op=242) ->mapped h ->evaluate(YeM op,h)=(None,pre) ->exists site x args ls rt rv z,reached(YeM op)h site x/\sender_site site=true/\YJ site(strlit "get_account")args/\ QJ.entry_call x(strlit "get_account")args(Yh guestFn_get_account)ls rt/\ evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\ Yx pre=Yx z/\memaddrs pre=memaddrs z/\be pre=be z/\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(YiEs op Op)as(sh&args&tail&Target&Read).
destruct(YbB2 _ _ _ _ Target _ _ _ _(reached_root _ h)Run)as(x&last&Path&At&_&Whole).
destruct(Ykq _ _ _ _ _ Path _ _ Whole)as(fin&Back&Frame).
rewrite Run in Back;injection Back as<-.
destruct(YfkG _ _ _ _ _ _ _ Whole)as(b&ls&rt&rv&z&next&Entry&Call&Edge&Tail&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs&_&Lookup&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(YdJ _(Yb3 12)_ Read _ _ _(proj1 Mt)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
pose proof(reached_child _ _ _ _ _ _ At(YLW x(DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account")args _ ls rt(conj eq_refl eq_refl)Entry))as Hit.
exists(DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal(@Yx F)Frame)Data)(conj(eq_trans(f_equal(@memaddrs 64 F)Frame)D) (conj(eq_trans(f_equal(@be 64 F)Frame)B)_))).
exact(Ya7 _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End QcPA.
Module QcPB.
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
Import Qjr Qdl QT QU QcMJ Qan Qap Qf8 Qba QcMe QSU QQH Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiEu input ctxt s0 k lower(s t:S)ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Ycp bs tx msg fence first s addr ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Y2r s t ev bs tx msg fence first/\Yd5 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:YH4 true s tx addr).
{ destruct(YwL bs tx msg fence first s addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo s bs tx addr(proj2(proj2 Ix))(Yi6E s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo&_);change(scratchStart<=w2n ev)in Lo.
exact(YKL input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first D Site(proj1 Ix)addr Phase Arg Sp ltac:(lia)ltac:(lia)U P Run Time). }
destruct(Yi6k input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret D Site U P Ix Arg Key Floor Order Run Time)as(Move&Post&Cells&_).
refine(conj(conj(conj(Cells 32 ltac:(lia))High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End QcPB.
Module QcPC.
Import QcOc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QuM QzG QBV QZ QT Qap Qcf Qft QV1 QCM Qbo QtB QbOP Qql QAB QQ QjM Qfx Qac Q3r Qaq QJ QbK QcOY QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YiEv op:=if(op=?241)%N then YEm else cc_bnd.
Lemma YiEw base off(start e y o:state 64 HostMemory.HostMemory)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->YcR(YeM op)e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(YeM op,e)=(r,y) ->YaX r ->launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yjk Yns(effect_function(YiEv op)5)(YeM op)=true)by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(YiDK base off start e y o _ ev rec r Yb8 _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YEm f=true)in B||change(cc_bnd f=true)in B;unfold YEm,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
- assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
- intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(Yfxv _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHt(set_locals ls(dec_clock x))z ev _ YbOb r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(YiDV ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End QcPC.
Module QcPD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Qdl QKv QzG Qb2 QZ QT Qb1 QaF Qap Qcf QaG Qft QbD Qbo Qpf QJg Qql QQ QjM QUq QcOG QcMU QcMW QYI QcOH QSU Qai Qaq QJ QbK Qab Qaj QcOE QcPC QY QaJ QN QG QdU Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcOY QOk QaV.
Definition YiEx {F}(e:state 64 F)op ev rec base off site f args:=forall x p ls rt r z,reached(YeM op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z base off=Yl x base off.
Lemma YiEy(e o:S)op ev rec base off site f args:YH ev -> ((base=ev/\off=112) \/(o=e/\YiEx e op ev rec base off site f args)) ->YiCY(YeM op)e o ev rec site f args ->YcR(YeM op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr[(-> & ->)|(-> &WordKeep)]W.
- exact(YiCa _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At(Ix&Slot)Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl)) (eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.
Lemma YiEz(o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev -> (Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args -> ((base=ev/\off=112) \/(o=e/\YiEx e op ev rec base off site f args)) ->YcR(YeM op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiEy;[exact Fr|exact Mode|]. exact(YiCh input ctxt s0 k lower a u e o ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiEy;[exact Fr|exact Mode|]. exact(YiCj input ctxt s0 k lower a u e o ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLy op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(YiCg o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Yi7J input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl) (eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiEy;[exact Fr|exact Mode|].
exact(YiCd o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma YiF0 base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->evaluate(YeM op,e)=(r,pre) ->YaX r ->YS2 ev base off -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args -> (base=ev/\off=112) \/YiEx e op ev rec base off site f args) ->rjbL e ev rec pre/\Yl pre base off=Yl a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(YeG a e ev rec Data Ex)as Se.
pose proof(Yem a e ev Data Pb)as Be.
assert(Ae:YZ e)by(unfold YZ,YaH in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yl e base off=Yl a base off)by(unfold Yl;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiEw base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YiEz e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma YiF1 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->evaluate(YeM op,e)=(r,pre) ->YaX r ->rjbL e ev rec pre/\Yl pre ev 112=Yl a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YiF0 ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QcPD.
Module QcPE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Qdl QzG Qb2 QT Qaw Qb1 QaF Qap QaG Qft QbD Qah Qf8 QrE Qpf Qsl QQ Qac QUq QcMe QcP9 QYI QcMf QSU QcPA QcPB Qai QJ Qab QcPD QY QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiF2 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->evaluate(YeM op,e)=(None,pre) ->Y2r a pre ev bs tx msg fence first/\ Yd5 pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiEt op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysk a u e x z Yb8 _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi6G op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt Op Me Fr Ev At Yes Here En Ix(YLy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a x addr Reg Key)))as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiEp start c lower M(Yaa _ _ _ D)U P Hit(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(YiF1 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiEr c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ymd bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiEu input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(Yfg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YJ5 a x pre ev bs tx msg fence first(conj Keep Reg) (YJ5 x c pre ev bs tx msg fence first Enter(YJ5 c z pre ev bs tx msg fence first Pass(Yi86 z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(YiX z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiEq op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QcPE.
Module QEI.
Import Qc5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Qdl Qb2 QT Qb1 QaF Qap Qft QbD Qah Qpf QQ Qac QSU QcPE Qai QJ Qab QbgK QY QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiF3 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgiF h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YiF2 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(YLy 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QEI.
Module QcPF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites Qa7 RunInvCont Qjy.
Import Qq3 SiteEm.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition YiF4:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f YiF4.
End QcPF.
Module QcPG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QJ QN QT Qap Qaa ProtectedGlobal QcK Qk2 SiteTracker QcI QZ.
Import panSem.
Import Qk2 Qdx QG QpI.
Import QSu QRp QyS QN QT Qac QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qav Qca QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QN Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QZ Qaa Qac Qes.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QcI.
Import alignment.
Import alist.
Import QG QT QN QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QaZ QeG Qcs Qjc QcG Qby Qae Q2V QRp QcI QcK Qac.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ QZ Que Qap Qes Qae QN QT QJ Qac Qab.
Import Qtl Qk2 Qlc Qav QcI.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QbI QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qac.
Import Qes Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef Qav QbI.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import Qix QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QbRf QFt.
Import QP2 QzB Que SiteTracker QbRO QAJ ProtectedGlobal.
Import QaQ QbRj QbRk Qtl QRk QhD Qav.
Import Qef.
Import Q7l Qae QbRy Qac Qaa Qbp QaP QaH Qbu Qa2 QPP QQh Qow Quj QbX Qap QCu.
Import QtL QbI QcI Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QN QG QT.
Import QaZ QaX.
Import ffi.
Import Qqb QaMp QjO QCJ Qcs QzL.
Import ProtectedGlobal.
Import QkO QbX QZ QtK Qa7.
Import MessageFields Qaa.
Import Qa2i QaA8 QaA7 QxR QaZ Qtd.
Import Qq3 SiteEm Qav.
Import Qa3.
Import QcI Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Que Qap Qr7 Qbe QzB QmZ Qab.
Import Qe0 SiteTracker.
Import QAJ QaM QJ QN QT Qa3C.
Import Qca Qbfs EndsPush QcPF QP2 QbRk QbRj QbRf QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition fd_if:=match YeJ with Seq a _=>a|_=>panLang.Skip end.
Definition YiF5:=match YeJ with Seq _ b=>b|_=>panLang.Skip end.
Definition YiF6:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YiF7:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition YiF8:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:YeJ=Seq fd_if YiF5/\fd_if=If YiF6 YiF7 fd_msg/\fd_msg=Seq YiF8 YtP.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push YiF7=true/\ends_push YiF8=true.
Proof. vm_compute;split;reflexivity. Qed.
  Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(YaD stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiF9 {F}(x z:state 64 F)args p ls rt r a:code x=Yi ->QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(YeI _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
assert(Sep:YfJ(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(YaR stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(YaR stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(Yh0 _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.
  Lemma YiFA(fin m w:state 64 HostMemory.HostMemory)child rec parent prev:YGz fin child rec parent prev ->lreach(Yh guestFn_finish_child)fin YtP m ->evaluate(YtP,m)=(None,w) ->memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)P E.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ P))as Mm.
rewrite cc_eq in E,P.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock m=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock m)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
set(c:=set_var(strlit "actual")val(set_locals(locals m)z))in*.
destruct(evaluate(_,c))as[r' last]eqn:Body in E;injection E as -> <-.
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");YlN 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(YiF9 m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite<-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(YghN c last _ _ Body)as(vs2&b2&ls2&rt2&v2&u2&A2&L2&Ck2&Run2& ->).
assert(Cc:code c=Yi)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(Yg7j c _ b2 ls2 rt2 Cc En2)as(d&src&n&Av).
destruct(Yg7l fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd&Nb&Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(Yg7Z c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;reflexivity.
Qed.
  Theorem YiFB(fin ds w:state 64 HostMemory.HostMemory)child rec parent prev:YGz fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8) ->lreach(Yh guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->exists sp cap,Yl fin parent 16=panSem.Word sp/\Yl fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ Yl w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(YghO fin child rec parent prev EF Cr)as(sp&cap&S&C&Room&Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_&Fi&Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds YiF6)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(YghK _ fin parent sp Site(YiF7,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(Ya5 _ _ _ _ E)as(m1&Ea&Ec).
pose proof(YghK _ fin parent sp Site(YiF8,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold Yl in*;rewrite(YiFA fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QcPG.
Module QcPH.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY.
Import Parameters.
Import QBE QQh QzB.
Definition YiFC:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition YiFD:=Y6p(strlit "scratch_release")(Yb5s(local_mark(strlit "child_mark"))).
Definition YiFE:=Y6p(strlit "frame_mem_release")(Yb5s(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:Yj3=Seq YiFD(Seq YiFE YiFC).
Proof. reflexivity. Qed.
End QcPH.
Module QcPI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QJ QN QT Qap ProtectedGlobal Qag QcK Qk2 Qcu SiteTracker QZ QBE.
Import panSem.
Import Qk2 Qc0 Qdx QpI.
Import QSu QRp QU QN QT QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qag QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QN QU Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QZ Qes.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qag CoreSites2 Qc0 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN QZ Qgk QaH QJ Qa3 QaP Qab QaA QU.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Qae Q2V QRp QcK.
Import extra.
Import Qvj.
Import QRp QBE.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ QZ Qap Qes Qae QN QT QJ Qtb QU Qab Qag QaA.
Import QSN Qtl Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby Qag ProtectedGlobal Qae.
Import Qes Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qc0 SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QaA QLE QbX QdS QtK Qcu QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 Qc0 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qc0 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QzB SiteTracker QbRO QAJ ProtectedGlobal.
Import QaQ Qtl QRk QhD.
Import Qef.
Import Q7l Qae QbRy Qbp QaP Qag Qcu QaH Qbu Qa2 QU Qtb QPP QBE QQh Qow Quj QbX Qap QCu.
Import QtL Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QaA QZ Qab Qcs QeG QJ QN QT.
Import QaX.
Import ffi.
Import Qqb QaMp QCJ QzL.
Import QbX QtK.
Import MessageFields.
Import Qa2i QaA8 QaA7 QCv QxR Qtd.
Import Qq3 SiteEm.
Import Qa3.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qr7 Qbe Qab Qe0 QAJ QaM Qa3C.
Import EndsPush QP2.
Import Qag QEM.
Import Qx4 QpM Qs9 QEg QIQ QdS Qc0 ProtectedGlobal.
Import QT QN QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Qap Qcu QF7 Qtb Quj QJ QaA Qcs.
Import QBf QjO QbRx QhD SiteTracker.
Import QbRy QVW QtL QIY.
Import QBE QQh QzB QU.
Import QN QT QeQ QdH Q53 Qa7 Qa0d Qf0 QtK.
Import GasLimit.
Import Qag QtL QBf QcPG QA5 QcPH QCv Qcu QSN QBE QzB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition cr_ev:=match YOG with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match YOG with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:YOG=Seq cr_ev(Seq cr_cur YeJ) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\ exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true/\no_return cr_cur=true/\no_return fd_if=true/\keeps_key(strlit "ev")YnL fd_if=true/\YiF5=Yj3.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YiFF {F}(w t:state 64 F)rv parent:code w=Yi ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->evaluate(YiF5,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_&_&_&_&Tl);rewrite Tl,finish_arena_code in E.
destruct(YdO _ _ _ _ _(YnG YiFD eq_refl)E)as(u&S&Next).
destruct(YdO _ _ _ _ _(YnG YiFE eq_refl)Next)as(v&Fc&Tail).
destruct(Yb5q(strlit "scratch_release")(strlit "scratch_ptr")(Yb5s(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1&_&G1&M1&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(Yb5q(strlit "frame_mem_release")(strlit "frame_mem_ptr")(Yb5s(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2&_&G2&M2&_).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold YiFC in Tail.
destruct(YrT _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&value&z&Ar&Lr&Cr&Er).
assert(Lp:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_&&_)%bool in Lr;[injection Lr as<- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(YaSt _ z parent value 16 ltac:(vm_compute;reflexivity)ltac:(discriminate)Evv Cr)as(Mz&_).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _<-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.
  Theorem YiFG(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:YGz fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sp cap,Yl fin parent 16=panSem.Word sp/\Yl fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ Yl t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' &cp' &hp' &ew' &b' &sp' &cap' &fp' &_&M&_&Cur&_&G0&_).
destruct(Yg8d fin t rv rec parent Cur G0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Yl4(strlit "parent")YcH eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh&Sev& (e8&Scur)).
destruct fh_checks as(Nev&Ncur&Nif&Kif&_).
rewrite Sh in Rest,Pmid.
destruct(YdO cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1&A1&R1).
destruct(YdO cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds&A2&R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(YfsW _ _ _ _ A1)as((v1&V1&G1) &_).
cbn[eval]in V1;unfold Ya in Pm;rewrite Pm in V1;injection V1 as<-.
rewrite Scur in A2;destruct(YfsW _ _ _ _ A2)as(_&K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(YdO fd_if YiF5 ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w&Ei&Et).
destruct(YiFB fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp&cap&S&C&Room&Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite(Yao _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold Yl in*;rewrite Mt,(YiFF w u rv parent Cw Evw Et);exact Hw.
Qed.
End QcPI.
Module Qua.
Import QaQ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqI QlR QfH Qcs Qdz QkX QG.
Import QaX QJ Qac QQ QN QT FrameIterationWork.
Import QZ Qad Qab Qbw Qbp QaP Qa3 QaG QbP Qah QnF Qag Qcu QjI.
Import QY QaH Qap SiteTracker Qae QtL QjO.
Import Qes QcS Qlx QaZ Qm2 Qjc Qvs Qtl Qmt QKP QbD QhD QbRr QCn QRk Qyz Qtd Qrm Qw9 QbSP QadJ Qia QkE QsN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import asm.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Lemma YiFH input ctxt s0 k lower head pre site fin a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->lower+1<=clock pre ->reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->reached QG.entry_call start YR(dec_clock pre) ->follows_route YwE YR(dec_clock pre)YmH site ->child_run YmH site Qcs.finish_body fin ->w2n Yy<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start(Live&Restore&_)Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:Yj fin=Yj site)by(inversion Edge;reflexivity).
destruct(classic(Y0V(dec_clock pre)))as[Same|Dirty].
- pose proof(YdDZ _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(Yj fin)a=memory(Yj(dec_clock pre))a);rewrite E;reflexivity.
- destruct(YdDY _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Mid;exact Mi).
change(memory(Yj fin)a=memory(Yj(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+pose proof(YdxV mid ep(proj1 Mm)Zero Run)as Eq.
change(memory(Yj ep)a=memory(Yj mid)a);now rewrite Eq.
+destruct(Ye8 input ctxt s0 k QG.entry_call YR(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(YdxW _ _ _ Route Step)as AtMid.
assert(F:YF fin child).
{ unfold YF;change(FLOOKUP(globals(Yj fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yj mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YBh mid child)by exact(YV1(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
exact(proj1(proj2(YgNa mid ep child Mm S(Yf2q _ _ child Mid(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem Y2A input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory)ep en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->reached QG.entry_call start YR(dec_clock x) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en -> (forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a) /\ (forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(YiFH input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+exact(Ydyd _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ydyd _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(YdyO _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem YiFI input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->reached QG.entry_call start YR(dec_clock x) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd -> (((forall a,parent_watch parent prev a ->YeK(w2n a)(globals(dec_clock x))))) -> ((FLOOKUP(globals(dec_clock x))(strlit "ev")=Some(ValWord child))) -> ((FLOOKUP(globals(dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) -> ((memory(dec_clock x)rec=Word parent)) -> ((Yl(dec_clock x)rec 0=panSem.Word parent)) -> ((YH child)) -> ((YH parent)) -> ((w2n child+280<=w2n prev)) -> ((w2n prev+104<=w2n parent)) -> ((scratchStart<=w2n prev)) -> ((Yhs(dec_clock x)parent)) -> ((Yl(dec_clock x)parent 144=panSem.Word rd)) -> ((Yl(dec_clock x)parent 216=panSem.Word cp)) -> (((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) -> ((Yl(dec_clock x)parent 8=panSem.Word base)) -> ((Yl(dec_clock x)parent 16=panSem.Word sp)) -> ((Yl(dec_clock x)parent 232=panSem.Word cap)) -> ((w2n sp<w2n cap)) -> ((w2n cap<=1024)) -> ((w2n base+32*w2n cap<=w2n parent)) -> (((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) -> ((holds(suspended_output parent rec)(memory(dec_clock x)))) -> ((Yad(dec_clock x)parent)) -> ((FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) -> ((w2n fp<=w2n prev)) -> (((forall ds a,lreach(Yh guestFn_finish_child)en YeJ ds ->memory ds=memory en ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) -> (((forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16))) -> (((forall ds v a,lreach(Yh guestFn_finish_child)en YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) -> ((YqF en child)) -> (((forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->YqF mid child))) -> (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev)))) ->YGz en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(Y2A input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(Yg8g(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(Yg8h(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->YeK(w2n a)(globals en))))by(intros a A;eapply Yg8l;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(Yl en rec 0=panSem.Word parent))by(unfold Yl in*;rewrite R0;exact X5).
assert(E12:(Yl en parent 144=panSem.Word rd))by(unfold Yl in*;rewrite Pk by lia;exact X12).
assert(E13:(Yl en parent 216=panSem.Word cp))by(unfold Yl in*;rewrite Pk by lia;exact X13).
assert(E18:(Yl en parent 8=panSem.Word base))by(unfold Yl in*;rewrite Pk by lia;exact X18).
assert(E19:(Yl en parent 16=panSem.Word sp))by(unfold Yl in*;rewrite Pk by lia;exact X19).
assert(E20:(Yl en parent 232=panSem.Word cap))by(unfold Yl in*;rewrite Pk by lia;exact X20).
assert(E11:(Yhs en parent))by exact(Yg8i(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(Yg8k(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(Yad en parent))by exact(Yg8j(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(YgA2 input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem YiFJ input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->lower<=clock fin ->reached QG.entry_call start Qcs.finish_body fin ->YF fin child ->YH child ->YqF fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(YgNb input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdBb _ _ _ AR)(conj(YdBb _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L&_);lia.
Qed.
End Qua.
Module QlF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qa7 RunInvCont.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT QkO QbX QtK QmZ Qap Qa7.
Import MessageFields.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu QyS ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QUo Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QtL Qap SiteTracker QbRO QJ QT QAJ ProtectedGlobal.
Import QaQ QRk QhD Qbp QaX Qef.
Import Q7l QbRy Qcs.
Import ffi.
Import QT QJ Qqb QaMp QAJ Qap Qa2 QCJ Qcs QzL.
Import SiteTracker.
Open Scope N_scope.
Lemma YiFK(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.
  Lemma YiFL {F} p(s:state 64 F)q u:lchild p s q u ->forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(YiFK _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(evaluate(p,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,Eq in Ep.
destruct rq;[injection Ep as _<-;apply N.le_refl|exact(evaluate_clock _ _ _ _ Ep)].
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,H,Eq in Ep.
injection Ep as _<-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
cbv beta iota delta[ValWord]in Ep.
destruct(negb(bool_decide(w=n2w 0)))in Ep,Eq;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,Eq in Ep.
destruct rq as[r0|];[destruct r0|];try(injection Ep as _<-;apply N.le_refl);exact(evaluate_clock _ _ _ _ Ep).
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H2 in Ep.
destruct H3 as[-> | ->];rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(YiFK _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(YiFK _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(YiFK _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(YiFK _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
Qed.
  Theorem YiFM {F} root(s:state 64 F)q u:lreach root s q u ->forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _<-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(YiFL _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End QlF.
Module QqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef QjO.
Import SourceSemantics.
Import lemmas.
Import asm.
Import QP2 SiteTracker QF4 Qe0 QFr QtL QjO QAJ QJ.
Import QUo Qat QiF QT Qa7 Qap Qbe QgI Qab Qa9.
Import alignment.
Import Qat QYL Qhl QhD.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qa7 RunInvCont.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qjy CoreSites2 QpM CoreSites3 Qbe.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ ProtectedGlobal.
Import QT QkO QbX QtK QmZ Qap Qa7.
Import MessageFields.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR Qk2 Qlc.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel QIS LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI.
Import QSu QyS ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QjO QDq.
Import QT Qap QaH FrameIterationWork QJ Qab.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QUo QFr QjO Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel QIS.
Import QFt.
Import QP2 QtL Qap SiteTracker QbRO QJ QT QAJ ProtectedGlobal.
Import QaQ QRk QhD.
Import Q7l QbRy Qcs.
Import ffi.
Import QT QJ Qqb QaMp QAJ Qap Qa2 QjO QCJ Qcs QzL.
Import SiteTracker.
Import QhD.
Open Scope N_scope.
  Lemma prefix_child {F}(e sn:state 64 F):lreach(Yh guestFn_finish_child)e YcH sn ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcH<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfss _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(Yfsq _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  End QqP.
Module QcPJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import QaG QJ QN QT Qap Qaa QQ.
Import SiteTracker QY QaV QZ Qac Qab QG.
Import QbQ QU Qae Qad Qbv QtL.
Import QjO QaH FrameIterationWork Qes QcS Qa3 Qb7.
Import QaP Qdz Qlx Qm2 Qcs Qjc Qvs Qtl QvD QAJ Qmt Que Qtb Q4s Qah Qai QaX Qwn QzB QKP QbD QhD QbRr QCn QRk Qbp QfH QcO QjI QbRw QbRy QdH Qcm Qiu QzL QA5 Qrm QA4 Qgx Qcj Qtd Qia QkE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import Qua QA5 Qtd QaQ Qaa Qa3 QaP Qcs QY Qtl.
Theorem YiFN input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev rd cp hp ew base sp cap fp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcs.finish_body fin -> (forall a,parent_watch parent prev a ->YeK(w2n a)(globals fin)) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yhs fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\ w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqF fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev)) ->YOp fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(Yg8N fin t rv Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:YOp fin mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Fsn;exact(proj1 M)).
split.
+intros a A;pose proof(proj1(Yg7b parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite<-Gsn in Oa.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Ev).
destruct(YgNf input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC(Y8 _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_&KeepMid&_).
rewrite(KeepMid a ltac:(lia)ltac:(right;lia)),Msn;reflexivity.
+exists ew;rewrite(Yg6h sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(YdDa sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(Yg8J fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu& (ew' &Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma YiFO input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcs.finish_body fin ->YGz fin child rec parent prev ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->YOp fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Run.
exact(YiFN input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem YiFP input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcs.finish_body fin ->mapped fin ->YF fin child ->YH child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->Yl fin rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YeK(w2n(rec+n2w 8)%w)(globals fin) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(Yg8d fin t rv rec parent Cur P0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Yl4(strlit "rec")YcH eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Yl4(strlit "parent")YcH eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL&FcH&FcA).
assert(Mid:Yl mid rec 8=panSem.Word prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':YeK(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Act).
destruct(YgNf input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo(conj FcL(conj FcH FcA))(Y8 _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_&KeepMid&_).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply Yq;lia).
unfold Yl;rewrite(KeepMid(rec+n2w 8)%w ltac:(lia)ltac:(left;lia)),Msn;exact P8.
- pose proof(YdDa sn mid NK Pre)as ->.
unfold Yl;rewrite Msn;exact P8. }
destruct(Yg8e mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev&Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem YiFQ input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->lower<=clock y ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->Yl(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->YeK(w2n(rec+n2w 8)%w)(globals(dec_clock x)) -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->YGz en child rec parent prev/\Yg8V en/\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8)) -> (forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)) /\ exists en z rv,evaluate(Yh guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\Yj y=Yj z/\ YGz en child rec parent prev/\(forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ym1 y)by(destruct(Yfo y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg8Z(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcs.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)]; [|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_&Room&_);exact(Yg8W en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF&_&Cr8).
destruct(YiFO input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz& (ew&Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(destruct EF as(_&_&_&_&_&_&_&_&_&_&_&Cu&_);exact Cu).
destruct(Yg8f en z rec rv(proj1 Men)CurEn FRun)as(Fz3&Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(YiFH input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(YiFH input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48))).
{ change(FLOOKUP(globals(Yj y))(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)));rewrite Fz4;unfold load_table;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56))).
{ change(FLOOKUP(globals(Yj y))(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)));rewrite Fz3;unfold load_table;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a)by(intros a Ha;exact(YiFH input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:Yl en rec 8=panSem.Word prev).
{ assert(H8:w2n Yy<=w2n(rec+n2w 8)%w)by(rewrite Yq by lia;change(w2n Yy)with scratchStart;lia).
unfold Yl;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:YeK(w2n(rec+n2w 8)%w)(globals en)).
{ unfold YeK;rewrite(Ydyd _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(Ydyd _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_&_&_&_&_&_&_&_&_&_&EvEn&_&_&G0en&FcEn&_).
destruct(YiFP input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz&Cuz).
assert(R5:YF y parent)by(unfold YF;change(FLOOKUP(globals(Yj y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(Yj y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(Yg7b parent prev a FrP Gp A))as Up.
change(memory(Yj y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(YiFH input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n Yy)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(Yj y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End QcPJ.
Module QcPK.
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
Import asm.
Import alignment.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QG QT QN QQ Qap QZ QaG QJ Qaf Qa3 QaP Qab QU Qcs QjI QjO Qah Qai Qtl.
Import SiteTracker Qes Qae Qad QadJ QhD Qcf.
Import QcS Qjc QlF Qbxf QqP Qia QkE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import QqP QjI Qap.
Theorem YiFR input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall rec,Yf7 start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Qcs.finish_body fin ->evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YF fin child ->YH child ->forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->evaluate(YcH,sn)=(None,mid) ->YqF mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(YiFM _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(YgNb input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(YV1 fin sn child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
assert(NR:YBh mid child).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdDa sn mid Other Run)].
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(YgNf input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc(Y8 _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdBb _ _ _ AR)(conj(YdBb _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L&_);lia.
Qed.
Theorem YiFS input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r(child parent prev:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall rec,Yf7 start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Qcs.finish_body fin ->evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YF fin child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Yhs fin parent ->Yss fin parent prev ->forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\ Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
pose proof(Y8 _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(YiFM _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Frame;exact(YN _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base&sp&cap&fp&top&C8&C16&C232&Le&Cap&Lb&Fit&Tp&Fpt&Lfp&Ord&Top).
pose proof Fp as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(YfSB i I)as Small.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdDa sn mid Other Run);unfold Yl;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(Qtl.frame_offset parent i Fp Small).
assert(O:YeK(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n Yy<=w2n(parent+n2w i)%w)by(change(w2n Yy)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Ch;exact Ev).
destruct(YgNf input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc Visit Frame Child Kind Run Lmid)as(_&Keep&_).
unfold Yl;rewrite(Keep(parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(YhHA sn mid(w2n parent)Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]])Run)as(fp' &sp' &Fp' &Sp' &Ord').
pose proof Fp' as Fm;rewrite(YhH9 sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as<-.
destruct Ord' as(O1&O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(YfSL fin mid parent prev Fields Room)|].
split;[exact(YhHC input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End QcPK.
Module QcPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QaG QJ QT Qap Qaa QQ SiteTracker.
Import QY QaV QZ Qac Qab QG QbQ Qae Qad Qbv QtL QjO QaH.
Import FrameIterationWork Qes QcS Qa3 Qb7 QaP Qdz.
Import Qlx Qm2 Qcs Qjc Qvs Qtl Qmt Qah Qai Qco QaX Qkz Qa2 QKP QbD QhD QbRr QCn QRk Qbp QfH QcO Qbu Qgf Qcm Qiu Qgx Qcj Qw9 QaKL Qb1 Qwd QDP QBa QuV QdH QcE QcPI QA6 Qit Qia.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcPJ Qua QcPK QaQ Qaa Qa3 QaP Qcs QY Qtl.
Theorem YiFT input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->lower<=clock y ->Yb4 start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) -> (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) -> (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yl x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en YeJ ds ->memory ds=memory en ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev)))))) ->exists child rec parent prev rest root stack fp,YaE x child rec/\nested_frames root stack((child,rec)::(parent,prev)::rest) /\ spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack/\parked_banks(memory x)((parent,prev)::rest)=true/\ Yad x child/\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true/\ (forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\Yv8 y parent prev/\Yhs y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ym1 y)by(destruct(Yfo y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg8Z(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcs.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y2A input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YZc start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yl x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yq by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yl in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yl in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg7e x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->YqF en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiFJ input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->YqF mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiFR input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:YeK(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yl x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiFS input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(Yg8i(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yl;rewrite(Yg8g(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybx x parent 144)as R144.
destruct(YiFQ input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with conj Mg(conj CMg IC)=>let RC:=RcMake ep en r z Route Edge Ven FRun Lz in let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in let RF:=RfMake ep en r z Route Edge Ven FRun Lz in let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in let EF:=YiFI input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(YghG en child rec parent prev EF Cr2)Cr8)end))as(W&E&R3&R5&R6&Rsp& (en' &z' &rv' &FRun' &Fz' &EF' &Cr8' &Hi')).
destruct(YiFG en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0&cap0&S0&C0&Room0&Hz).
pose proof EF' as(_&_&_&_&_&sp1&cap1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&S1&C1&_&Lim1&_).
rewrite C0 in C1;injection C1 as<-.
assert(HBy:exists sp',Yl y parent 16=panSem.Word sp' /\w2n sp'<=w2n(load_table(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold Yl;change(memory(Yj y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n Yy<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
assert(Cx:load_table(memory x)parent 232=cap0).
{ unfold load_table;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite<-(Hi' _ H232);unfold Yl in C0;rewrite C0;reflexivity. }
rewrite Cx,Yq by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:Yv8 y parent prev).
{ exists base,cap,(load_table(memory x)rec 48).
split;[unfold Yl;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold Yl;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:Yhs y parent).
{ destruct HBy as(sp' &S' &Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold Y2n,YcDd in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_&_) & ((Lo56&Le56) &_)).
pose proof PlP as(b1&s1&c1&f1&t1&B1&_&_&_&_&Lb1&_).
rewrite B in B1;injection B1 as<-.
assert(Cx:load_table(memory x)parent 232=cap)by(unfold load_table;unfold Yl in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(load_table(memory x)rec 56),(load_table(memory x)rec 48).
split;[unfold Yl;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold Yl;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QcPL.
Module QcPM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QJ QT Qap QQ SiteTracker QaV.
Import QZ Qab QG Qae Qbv QtL.
Import QaH FrameIterationWork Qa3 QaP Qdz Qlx.
Import Qm2 Qcs Qjc Qtl Qmt Qah Qai Qaw QaX QKP QbRr QCn QRk Qbp QfH QcO Qcm QBa Qgp QdH QcE QAK Qoc Qia.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcPL QaQ Qa3 QaP Qcs Qtl.
Theorem YiFU input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(lower+1) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->lower+1<=clock y ->Yb4 start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\ (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) /\ (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yl x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en YeJ ds ->memory ds=memory en ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev))))))) ->Yg5r start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiFT input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(YgA3 start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QcPM.
Module QQI.
Import Qia QcPL QcPM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QuE Qlu QfY QeJ QcE QZ Qgp Qhh QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ Qbp QaP QaH QkJ Qai Qay Qb4 QJ QiV QcKd Qo1 QN QG Qao Qih.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Definition YiFV {F}(x:state 64 F):=exists child top tail p r,YaC x child top tail/\List.In(p,r)tail/\Yl x r 16=panSem.Word(n2w 2).
Lemma YiFW input ctxt s0 k cut head x y j bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->YbS(dec_clock x)y j -> (YiFV x ->Yfz x y bs tx msg fence first) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(YiFU input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiFT input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaC x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(YiFV x))as[Yes|No].
- exact(Yi1G bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs(Pass Yes)Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:YaC y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T);injection T as<- <- <-.
exact(YqU x y parent prev _ _ More(proj1(Yra _ _ _ _ _ Sub))Obs). }
apply(Yi16 bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite<-Tag;symmetry;apply Obs;exact(proj1(Yra _ _ _ _ _ Sub) (p,r)I 16 ltac:(cbn;tauto)).
Qed.
Definition YiFX {F}(start head:state 64 F)cut bs tx msg fence first:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->YbS(dec_clock x)y j -> (YiFV x ->Yfz x y bs tx msg fence first) ->Yb4 start y/\Yo4 bs tx msg fence first y.
Definition YiFY {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j ->YiFV x ->Yfz x y bs tx msg fence first) /\ (~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybp(YaZ(dec_clock x))pc in ~Ye6 a b ->List.In(w2n b)Yf2 ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->Yb4 start y/\Yo4 bs tx msg fence first y).
Lemma YiFZ {F}(start head:state 64 F)cut bs tx msg fence first Live:YiFX start head cut bs tx msg fence first ->YiFY start head cut bs tx msg fence first Live ->Yi1b start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop&Dispatch).
destruct(classic(YbS(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QQI.
Module Qor.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QdN BBCall QbSX QpO Qlu QfZ QZ QbSR Qhh Qc8 QbJ Qj7 Qpd Qbu QiV Qa2 Qih.
Import QcNl QaG.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YiFa {F}(a u:state 64 F)bs tx msg fence first:=forall ev rec tail child fresh m,YaC a ev rec tail ->YaC u child fresh((ev,rec)::tail) ->Yju u fresh ev rec(n2w 2)m ->exists key,Yl u m 32=panSem.Word key/\ w2n child+280<=w2n(m+n2w 32)%w/\Yci u bs tx msg fence first key.
  Definition YiFb {F}(a u:state 64 F)bs tx msg fence first:=forall key,YiBO a u key ->Yci u bs tx msg fence first key.
Lemma YiFc {F}(a u:state 64 F)bs tx msg fence first:YiBP a u ->YiFb a u bs tx msg fence first ->YiFa a u bs tx msg fence first.
Proof.
intros(c&r&cm&key&Act&Cur&_&_&Slot&Addr&Above&Trace)Hold ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E&R&_);unfold YF in Act.
rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as<-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.
Lemma YiFd(start a u:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec tail root stack:YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YYz start a a u ev rec tail lower/\YiFa a u bs tx msg fence first ->Yfz a u bs tx msg fence first ->Yo4 bs tx msg fence first a ->Yo4 bs tx msg fence first u.
Proof.
intros C Nest[((Out&Obs) &_)|((Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_) &New)]Pass Keys.
- pose proof(proj1 Out)as(E&R&_).
exact(Yi18 bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(Yra _ _ _ _ _ Nest))as Links.
pose proof(YqU a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaC u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(Yi1A bs tx msg fence first a u ev rec tail root stack child fresh C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_&_&T&Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as<-.
exact(New ev rec tail child fresh m C Next Link).
Qed.
Definition YiFe {F}(a u:state 64 F)(v:N):=List.In v Ypd/\ ((v=244 \/v=250) ->exists z,YgA9 a z v/\u=set_locals(locals a)z) /\ (v=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) /\ (v=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) /\ ((v=240 \/v=245) ->exists z,YgAc a z v/\u=set_locals(locals a)z).
End Qor.
Module QdL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy QMC Qlu QfY QeJ QcE Qqn Qsm QmM QaF Qcm FrameIterationWork Qa3 QbS Qam Qgv Qbp QaP QaH QkJ Qay Qb4 QDv QJ QiV QQI QN QDh Qao QoX Qr6 Qfw Qga.
Import Qor.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yw5 v:List.In v Yf2 ->v<>86/\v<>87/\~List.In v YfTF/\v<>81/\v<>82/\v<>83/\ v<>243/\v<>253/\~List.In v[55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(YfTF++[86;87;81;82;83;243;253;55;57;62;94;32])))Yf2=true)by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v(YfTF++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite<-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.
Lemma YBk {F}(x y:state 64 F)j pc(b:word 8):let a:=Ybp(YaZ x)pc in eval x(Ybc(strlit "ev")0)=Some pc ->eval a Yar=Some(ValWord(w2w b)) -> ~Ye6 a b ->List.In(w2n b)Yf2 ->Ysv x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(Yw5 _ Writer)as(J&Ji&Ar&LoadN&Wide&Narrow&_).
assert(Bad:YrB(w2n b)=false).
{ destruct(YrB _)eqn:E;[exfalso;apply No;left;exact(YfLF b E)|reflexivity]. }
assert(Code:forall v,v<256 ->eval a Yar=Some(ValWord(n2w v)) ->w2n b=v).
{ intros v Small Fv;unfold w2w in Fetch;rewrite Fv in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as B;change(dimword 8)with 256 in B.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
assert(Other:forall(c:word 8),eval a Yar=Some(ValWord(w2w c)) ->w2n b=w2n c).
{ intros c;apply Code;exact(w2n_lt c). }
split;[split;[split;[split|]|]|].
- right;split;[right;exists pc,b;tauto|].
intros(p&c&P&G&I);rewrite Pc in P;injection P as<-;apply Ar;now rewrite(Other c G).
- right;intros(p&P&G);rewrite Pc in P;injection P as<-;exact(LoadN(Code 81 ltac:(lia)G)).
- right;intros((p&P&G) &_);rewrite Pc in P;injection P as<-;exact(Narrow(Code 83 ltac:(lia)G)).
- right;intros((p&P&G) &_);rewrite Pc in P;injection P as<-;exact(Wide(Code 82 ltac:(lia)G)).
- right;intros(p&c&P&G&ev&E&Short);rewrite Pc in P;injection P as<-.
apply No;right;right;exists ev;split;[exact E|].
unfold w2w;rewrite(Other c G);exact Short.
Qed.
Import HostMemory.
Definition YQQ {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/ (v=49 \/v=63) \/v=59 \/ (v=60/\YeD a) \/ (List.In v Yoi/\YeD a).
Definition Yqx(start:state 64 HostMemory.HostMemory)lower:=dispatch_ready 71 YiBZ start lower/\ (forall byte,List.In byte Yoi ->dispatch_ready byte YiCL start lower) /\ dispatch_ready 255 Yt9 start lower/\ dispatch_ready 93 Yi2m start lower/\ dispatch_ready 84(Y5I start)start lower/\ dispatch_ready 85(Yxx lower)start lower/\ YVE[60;59]start lower.
Definition YiFf {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j ->YiFV x ->Yfz x y bs tx msg fence first) /\ (~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybp(YaZ(dec_clock x))pc in ~Ye6 a b ->List.In(w2n b)Yf2 ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc -> ((YQQ a(w2n b) \/List.In(w2n b)Ypd) ->Yfz a u bs tx msg fence first) /\ (~YQQ a(w2n b) ->Yb4 start y -> (YiFe a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiFb a u bs tx msg fence first) /\ (~List.In(w2n b)Ypd ->Yo4 bs tx msg fence first y))).
End QdL.
Module QcPN.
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
Import asm.
Import QbZ5 QZ QmC QmM Qb1 Qaa Qap Q7k QaV Qql QQ Qf2 Qac QcOY QcOc QN Qlk QbEK Qar Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YiFg {F} base0 off(s t:state 64 F)ev rec err:mapped s ->YH ev ->YS2 ev base0 off ->w2n rec+104<=w2n ev ->YZ s ->child_arena s rec ->YaE s ev rec ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->Yl t base0 off=Yl s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
assert(Il:Yl last base0 off=Yl u base0 off).
{ destruct Cases as[->| ->].
- exact(YiDX base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:YZ u)by(unfold YZ,YaH in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
apply(proj2(YgRU u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yl in Il|-*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiDV ev base0 off _ Fr Loc);lia.
Qed.
Lemma YiFh {F} base0 off(s t o:state 64 F)ev rec r:mapped s ->YH ev ->YS2 ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->evaluate(Ybn,s)=(r,t) ->Yah r -> (r=Some(panSem.Return(ValWord(n2w 1))) ->Yl t base0 off=Yl s base0 off) ->Yl t base0 off=Yl s base0 off.
Proof.
intros M Fe Loc Gap((Sen&_) &_&Aen)Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(YiDY base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(YiFg base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End QcPN.
Module QcPO.
Import QaM QcOY.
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
Import QaB QuM Q3c QbgS QcA QzG Qji QZ QT QmC QU Qb1 Qap Qft QGj QaV QCw QFJ QCM QRF Qbo QbOP Qj7 Qql QaM QQ Qf2 Qbc Qac QcOJ QJ Qab Qaj Q68 QcPN QN Qkh QSe QcL.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiFi base off(e t:S)ev rec op r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall pre rr,evaluate(YeM op,e)=(rr,pre) ->YaX rr ->rjbL e ev rec pre/\Yl pre base off=Yl e base off) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YBm en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeM op,e)=(None,pre) ->caller_path Yb8 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFe v en ->Yl mid base off=Yl en base off) ->Yl t base off=Yl e base off/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=Yh(Yax op))in*.
assert(Cut:exists tgt reject pay,prefix_target Yb8 nil p=Some tgt/\ tgt=Seq(If Yy0 reject pay)QGj.after_started/\ QcL.falls_through(If Yy0 reject pay)=true/\ (reject=YAh \/reject=YCZ) /\(pay=cc_pay \/pay=Yvi)).
{ unfold p;destruct Op as[->| ->].
- exists YLX,YCZ,Yvi;destruct Y41 as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YL0,YAh,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeM op,e)=(r,t) \/exists u last,caller_path Yb8 tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YDG _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaX r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:Yl u base off=Yl e base off)by(unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite<-K;unfold Yl;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If Yy0 reject pay,u)=(None,m) /\ evaluate(QGj.after_started,m)=(r,last)) \/exists err,evaluate(If Yy0 reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaG _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:YaE m ev rec ->Yl m base off=Yl u base off ->Yl last base off=Yl u base off/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(YeG last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
exact(proj1(YOV m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)). }
rewrite<-Same;destruct(YiDG m ev rec base off Fe Gap St Loc)as(Cls&_&Words&Apart&_).
exact(Yf9U _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(YiDb base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfxq u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(Yfy1 u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(paid_run pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:Yl mid base off=Yl en base off).
{ apply(YiFh base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(Y3o _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:Yl m base off=Yl u base off).
{ unfold Yl in Keep|-*;now rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y2x m last _ Hs TailRun)as(v& ->).
split;[rewrite(QGj.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
*refine(Tail _ Km);apply(YeG mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)).
exact(proj1(proj2(Yfxe en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+split;[exact(YiDb base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(YeG last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfxr u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(Yfy2 u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj last=Yj mid).
{ destruct Kp as[->| ->];[exact(YfYH _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfYU _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(YiFh base off en mid e ev rec _(path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
*unfold Yl in Keep;now rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
*intros err0 _;apply(YeG mid t ev rec(f_equal(@Yx HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(Yfxm en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)).
Qed.
Definition YiFj(e t:S)ev rec op r Op M Fe Gap:=YiFi ev 112 e t ev rec op r Op M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcPO.
Module QcPP.
Import QaM QzG Q3c QcOY QuM QbgS Qbo Qql.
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
Import Qdl Qb2 QZ QT QU QgH Qb1 QaF Qap QcNf Qft QbD Qah QaV QbFU Qpf QQ QbF Qf2 Qbc Qac QcOJ Qai Qay QJ Qab Qaj QcPO QcPD Qgz QY QaJ QN QG Qao QfP Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiFk base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->paid_ready h(Yax op)) ->YS2 ev base off -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre rr,evaluate(YeM op,h)=(rr,pre) ->YaX rr ->rjbL h ev rec pre/\Yl pre base off=Yl a base off) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall en mid,reached(Yh(Yax op))h(Yh guestFn_generic_call)en ->rjbL h ev rec en ->YBm en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeM op,h)=(None,pre) ->caller_path Yb8 tgt v(Yh(Yax op))h ->Yx pre=Yx v ->Yx en=Yx v ->YFe v en ->Yl mid base off=Yl en base off) ->Yl u base off=Yl a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->evaluate(Yh(Yax op),h)=(r,t') ->Yah r ->Yl t' base off=Yl a base off/\ (forall err,r=Some(Exception evm_tag err) ->YaE t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yl h base off=Yl a base off)by(unfold Yl;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
refine(YiFi base off h t' ev rec op r Test Mh Fe Gap Loc _(Ready h AtH En)Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(Yjn Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 a(n2w op))=Yi)by exact(proj1 M).
destruct(YiDG a ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(Yaz YA Yz a)as(kk&W).
destruct(YhL a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfYN _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(Yl z base off=Yl a base off).
unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(YfYO _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep&St).
assert(Slot:Yl z base off=Yl a base off).
{ unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeG t' z ev rec MGz(St exn eq_refl))as Sz.
pose proof(YI _(Ya2 a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
Lemma YiFl input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->paid_ready h(Yax op)) ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(YiFk ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready(or_introl(conj eq_refl eq_refl))_ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(YiF1 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as At.
destruct(YiB2 input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent.
Qed.
End QcPP.
Module Qgs.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QG QmN QcMR QT Qab QaF QQ Qac QcO8 QcOA QcOC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpf QaJ Qb2 QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qb1 Qap.
Import ListNotations.
Import Q0n QIF.
Import QcMS.
Import BBCall BBCopy QcE Qgr Qsm QaF Qcm FrameIterationWork Qa3 QbS Qam QcK7 Qbp QaP QaH QkJ Qay QDh QG Qao QmN QpS Qar.
Import Qac QQ QN QJ Qab Qb1 Qap QcKS QbD Qpd Qbu QcNg QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import BBCall Qbl QzG QUq QOk.
Import QcMU QcMW QcMY QcMd QXF Qft QaG QSU QbX9 Qdl QgY QYI QcMe.
Import QhV.
  Import QpS QcOG QcOH QcOJ QcOK QbgS QY QcOL QbgK Qc5 QaM QkC QrH.
Definition YA0(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yak a bs pl rows n bo arr tx log builder msg fence first/\ Ybi a ev msg/\YcA bs tx msg fence first x ev/\ (Yad a ev ->YZ(dec_clock x) ->forall h pre,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(Ya2 a(n2w(w2n op))) ->evaluate(before_mark Yb8(Yh(Yax(w2n op))),h)=(None,pre) ->lower<=clock pre ->Y2r x pre ev bs tx msg fence first/\ Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).
Lemma YiFm start lower:YA0 start lower ->Yi8j start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
Lemma YiFn start lower:mapped start ->YA0 start lower ->YiCs start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
refine(Y0B h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qgs.
Module QcPQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfZ QuM QbOl Q3c QDQ Qdl Quw QzG QZ QT Qap QaG Qft QmG QaM QQ Qbc QJ Qaj QcNe Qnc QN Qc5 Qlk Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiFo {F}(h pre:state 64 F)ev root:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybu pre bs pl rows n bo arr tx log builder root fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ exists pm addr,Yl h ev 112=panSem.Word pm/\Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\Yl pre pm 32=panSem.Word addr/\ (Ycv bs addr \/Yci pre bs tx root fence first addr).
Lemma YiFp(h pre u en:S)ev op root tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->evaluate(YeM op,h)=(None,pre) ->caller_path Yb8 tgt u(Yh(Yax op))h ->reached(Yh(Yax op))h Ybn en ->Yx pre=Yx u ->Yx en=Yx u ->YFe u en ->YiFo h pre ev root ->YiB0 en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&Tables&Log&Key).
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(YTe h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,Ycp bs tx root fence first pre addr ->Ycp bs tx root fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx root fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(YbH _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbH _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QcPQ.
Module QcPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QbSb Qgd BBCopy QbgK Qdl QcE QkC QZ Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG QbD Qah QaI QTa Qcj Qbp QaP QQ QbF QaH QkJ Qac QSU QhV Qai Qay QJ QgY QdL QcPP QrH QY QN Qgs QDh QG Qao QmT Qfw QkK QpS Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Import QT Qab QuM Qbo Qft QcOJ Qdl QcPD QP3 QaF QfZ Qcf QjM Qaq Qb2 Qg7 QaJ Qpf.
Definition YiFq {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->YiEx h op ev rec root 32 site f args.
Definition YiFr {F}(a:state 64 F) (op:N)root:= (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre rr,evaluate(YeM op,h)=(rr,pre) ->YaX rr ->Yl pre root 32=Yl a root 32).
Import QcNf QcPQ.
Definition YiFs {F}(a:state 64 F) (op:N)ev lower root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->YiFo h pre ev root.
Definition YiFt {F}(a:state 64 F) (op:N)ev lower root:=YiFr a op root/\YiFs a op ev lower root.
Lemma YiFu input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->YhzG a msg ->YiFq a op ev rec msg ->YiFr a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(YiF0 msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow(or_intror(YhzI a msg Root)) (fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.
Lemma YiFv input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->YA0 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->forall base off,((base=ev/\off=112) \/ (off=32/\YhzG a base/\YiFt a(w2n op)ev lower base)) ->Yl u base off=Yl a base off.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(YiBt _ _(YiBv _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcA bs tx msg fence first a ev)by exact(Yfh bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(Ya2 a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(Y0B h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> &Root&Pre&Success)].
- exact(YiFl input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(YiFk base 32 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready(or_intror(YhzI a base Root))_ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(YiF1 input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow)) (Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ CutPath)as(w&RunW&L).
unfold YeM in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia. }
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec D Visit(path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien))Fr Gap(proj1(proj1 Ien)) (or_intror Rows)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Path Body Call))Call)base Rows(YiFp h pre v en ev(w2n op)base tgt Lop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))Fr Ev Prefix CutPath Inner Data MGen Args(Success h AtH En pre Prefix Time))).
Qed.
End QcPR.
Module QcPS.
Import QEI Qc5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Qdl Qb2 QT Qb1 Qan QaF Qap Qft QbD Qpf QSU QcPE Qai QJ Qab QcPR QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFw input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->YiFs a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(YiF3 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QcPS.
Module QcPT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM QKv QzG Qb2 QZ QT Qqq QU QIF Qb1 QaF Qap QzY Qft QaV Qpf Qsl QQ Qac QcMV QOk Qai Qaq QJ Qab Qaj QcOv QY QN QG Qak QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFx input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->YJ site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeM op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->Yl fin msg 32=Yl v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ysk a u e v fin Yb8 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi7V site=true).
{ unfold Yi7V;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi7g _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YT8 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiER input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcPT.
Module QcPU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QuM Qdl QKv QzG Qb2 QZ QT Qqq Qli QoG QIF Qb1 QaF Qaa Qap Qcf QzY Qft QbD QaV QrE Qpf Qql Qsl QQ QbF QjM Qac QcMj QYH QUq Qai Qaf Qaq QJ Qab Qaj QcPT QcOv QY QaJ QN Qkc QG Qak QIk Qg7 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFy input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeM 241)e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Yl fin msg 32=Yl x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
destruct(Ysk a u e x fin Yb8 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
destruct(Yft x ev rec(proj1(proj1 Live)))as(sp&Spen&SpLo&SpRec).
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yi8L input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _ Order(proj1 Range)(proj2 Range)Arg Ien Spen(proj1 Fe)ltac:(lia))as(_& (Keep&_) &_).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiFz input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YJ site f args ->forall x p ls rt r z,reached(YeM op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YJb f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiET input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiFx input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiFy input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcPU.
Module QcPV.
Import Qbo.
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
Import QZ QT Qb1 Qap Qcf QbD QGj QaV QbEJ QJg Qql QaM QQ QjM Qbc Qac Qq8 Qaq QJ QbK Qaj QcOY QlI QN QG Qkh Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiG0 base off(start e t:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall pre rr,evaluate(Ydu(Yh f0),e)=(rr,pre) ->YaX rr ->launch_cell e ev rec base off pre) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(r,t) ->Yah r -> (forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->Ymc en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yl mid base off=Yl en base off) ->Yl t base off=Yl e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(Ydu(Yh f0),e)=(None,pre) ->Yx pre=Yx en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre&Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(YfRT op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+unfold Yl;now rewrite(f_equal(@memory 64 _) (One Success):memory t=memory mid).
+pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfxe en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_&Bm).
assert(Sp:YaE post ev rec)by exact(YeG mid post ev rec(f_equal(@Yx HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(YiDG post ev rec base off Fe Gap Sp Loc)as(Cls&_&Words&Apart&_).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Fp:memory post=memory mid).
exact(Yf9U _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfRU op _ e t err Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&Inner&Qg&Throw&End)].
+exact(proj2(PrefixCells t _ Early eq_refl)).
+destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold Yl;now rewrite(f_equal(@memory 64 _)End:memory t=memory mid).
Qed.
Theorem YiG1 base off(start e t:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(launch_cell e ev rec base off)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(r,t) ->Yah r -> (forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->Ymc en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yl mid base off=Yl en base off) ->Yl t base off=Yl e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(YiG0 base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(YiDL base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
Qed.
End QcPV.
Module QcPW.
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
Import QZ QT QU QbSR QgH Qb1 QaF Qap Qcf QbD QaV QJg Qql QQ QjM Qbc Qay Qq8 QbFR Qaq QJ QbK Qab Qaj QcNd QcOY QcPV QlI Qgz QY QN QG Qao QdU QfP Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiG2 base off(start s t:S)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YS2 ev base off ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 s(n2w op)) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args) -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 s(n2w op)) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(launch_cell e ev rec base off)site f args) ->evaluate(Yz,s)=(None,t) -> (forall h en mid flag,reached Yz s(Yh guestFn_generic_call)en ->quiet_path s en ->Yx h=Yx s ->rjbL h ev rec en ->Ymc en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yl mid base off=Yl en base off) ->Yl t base off=Yl s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(Yjn Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YgA8 op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w op)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(YiDG s ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(Yerp _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yl t' base off=Yl h base off).
{ refine(YiG1 base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yl z base off=Yl s base off).
{ unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(YfXy _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yl t' base off=Yl h base off).
{ refine(YiG1 base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yl z base off=Yl s base off).
{ unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(Yfxn start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeG t' z ev rec MGz St)as Sz.
pose proof(YI _(Ya2 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
Qed.
End QcPW.
Module QcPX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QZ QT Qqq Q0n QIF Qb1 QaF Qaa Qap Qcf QQX Qpf QJg Qsl QQ QjM Qai Qaq QJ QbK Qab QlI QaJ QN QG QCO QAu Qg7 QcOD Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiG3 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(Yi45 e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At(Ix&Ptr)Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(Yi7C a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(Ydu(Yh f0))e site x1 ->QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->Y9b rec(set_locals ls1(dec_clock x1)))by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+exact(YgAE input ctxt s0 k lower a u e e ev rec YgI(Yh f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+rewrite<-Ptr;unfold Yl.
apply(YiCW _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yi7A input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz&Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End QcPX.
Module QcPY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QZ QT Q0n QIF Qb1 QaF Qap Qcf QQX Qpf QJg QQ QjM Qai Qaq QJ QbK Qab QlI QaJ QN QG QCO QAu Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qql QaV QcOY QP3 QaR QcPW QcPX QcPN Qac QbD Qah QcNf QcMS QbF QY.
Definition YiG4 {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yj e=Yj a ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Lemma YiG5 base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 -> ((base=ev/\off=112) \/ (base=msg/\off=32/\YhzG a msg/\ (exists owns,Y7 a bs tx msg fence first owns) /\YiG4 a ev rec msg)) ->Yl u base off=Yl a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 a(n2w op)) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi7B input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(YgAE input ctxt s0 k lower a u e e ev rec YgI(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi7C a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:YS2 ev base off).
{ destruct Mode as[Ptr|(-> & -> &Root&_)];[left;exact Ptr|right;exact(YhzI a msg Root)]. }
refine(YiG2 base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> &_&_&Writer)].
2:{ intros x p ls rt r z At(Ix&Slot)Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(YiG3 input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiFh base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(YiB2 input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Run))Run)as(child&cr&cm&_&_&_&_&_&_&_&RootKeep&Parent&_).
destruct Mode as[(-> & ->)|(-> & -> &_& (owns&R) &_)].
- exact Parent.
- exact(RootKeep Quiet a(proj1 Ma)Site Path bs tx msg fence first owns R).
Qed.
Lemma YiG6 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(YiG5 ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2(or_introl(conj eq_refl eq_refl))).
Qed.
End QcPY.
Module QcPZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV Qb2 QZ QT Qqq QU Q0n QIF QcM9 Qb1 Qco QaF Qaa Qap QaG QaV Qsl QmL QQ QjM QbSU Qac Qbr Qaq QJ Qab QcF QlI QaJ QkB QN Qau Qat QCO Qak QAu QbnJ QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiG7 {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v:mapped y ->YF y ev ->YH ev ->Ykw y bs pl rows n bo arr tx log builder msg fence first ev ->Ya y(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,y)=(Some(panSem.Return v),z) ->Yl z msg 32=Yl y msg 32.
Proof.
intros Mx Act Fr(a&b&RM& (fl&Rows) &Links)Key Run.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yl y msg 152=Word(Yo peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Yba y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low&Span&Top).
assert(Away:Yau(fun c len=>c=fence/\len=w2n first-w2n fence)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygxe y z ev hp a addr v fence(w2n first-w2n fence)Mx Act(conj(Ycr y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run Low Span Top(proj1(YfV _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YiG8(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->forall site x args p ls rt,reached(Ydu(Yh f0))e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yl t msg 32=Yl x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(Yi7C s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5p op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiG7(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Import QbD Qql Qpf QcPY Qai QG Qah QbF QcMS QY.
Definition YiG9 {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yj e=Yj a ->forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Lemma YiGA input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YiG9 a ev rec msg ->YiG4 a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args(YJb f Wm Ne Nw)Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiG8 a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPZ.
Module QcPa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM QbSV Qb2 QZ QT Qqq QIF Qb1 QaF Qap Qcf QzY Qft Qah QaV Qpf Qsl QQ QjM QbSU Qac QUq QcMU QcMT Qai Qaq QJ Qab Qaj QcPD QcPR QcPZ QY QaJ QN QG QCO Qak QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Theorem YiGB(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YsM(YeM op)e P ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yl t msg 32=Yl x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgS9 op Op)as(Cut&Only&Scan&_).
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YsM(YNS op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi7O op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi7Q op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
destruct(Yi7T s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiG7(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Definition YiGC {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YiEx h op ev rec root 32 site f args.
Lemma YiGD input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YiGC a op ev rec msg ->YiFq a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor&Order&Ix&Handles).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(YiGB a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPa.
Module QcPb.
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
Import QXi QDc QQ QJ QN Qae Qar.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
  Lemma YiGE {F}(s t:state 64 F)ret q:mapped s ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->YZ z/\(exists hp,Yn z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q) ->memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>YZ z/\(exists hp,Yn z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(Y6b s t ret P M Run _(fun x H=>proj1 H)_ Code))).
- intros x y G _ _ H;unfold P,YZ,YaH,Yn in*.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y(hp&stop& [H T Al[Lo Hi]_ _ _ _ Keep] &Keys&_) ((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) & (v&V&Fit) &Eq).
unfold Yn in H,V;rewrite H in Ptr,V;injection Ptr as<-;injection V as<-.
split.
+exists stop,fp,sp;split.
*unfold YaH;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
Qed.
End QcPb.
Module QcPc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdS Qb2 QZ QT Qqq QU Qli QDc Qav Qb1 QaF Qaa Qap QzY QbD Qah Qf8 QcM7 QcMS QaV Qpf QcLa QZp Qql Qsl QQ QbF Qac Qai QbG1 Qaq QJ Qab Qaj Qbb8 QcPb QcPZ QlI QY QaJ QN QG QCO Qak QAu QIk Qg7 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qcf QjM Qbl QzG Qft QbdV QUq QcPa QcPD.
Lemma YiGF mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (((op=244 \/op=250) /\Ygd op=f0/\mark=YgI) \/ ((op=241 \/op=242) /\Yax op=f0/\mark=Yb8)) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->YJ site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Shapes:forallb(YaD(Yi4D op)outside_price)(functions guestAst)=true/\ excludes_site(Yi4D op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YhS op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi4D]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Ylj x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ Ya x(YhS op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(Ygb1 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgbH op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YLW x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi41 en z ex(proj1 Mx)Run). }
refine(YiGE en z rv(msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
pose proof(YiX x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(YgVO input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body)as(Keep&_).
pose proof(Yi5k input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Ype x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) (YiX x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.
Definition YiGG {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yj e=Yj a ->forall site args,YJ site(strlit "ext_code_of")args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Lemma YiGH input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YiGG a ev rec msg ->YiG9 a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiGF YgI input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low(or_introl(conj Op2(conj Lf eq_refl)))Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
Definition YiGI {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->YJ site f args ->YiEx h op ev rec root 32 site f args.
Lemma YiGJ input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YiGI a op ev rec msg ->YiGC a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiGF Yb8 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low(or_intror(conj Op(conj eq_refl eq_refl)))Me En Fr Gap Ex Arena Layout Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
End QcPc.
Module QcPd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QT QoG Q0n Qb1 QaF Qap QzY QbD Qah QcMS Qpf Qsl QQ Qac Qai QJ Qab Qaj Qbb8 QcPc QlI QY QaJ QN QG Qak QAu QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QZ QKi QaV QOk QUq QcPD Qft QzG Qcf QjM Qaq.
Lemma YiGK input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(YgVN input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiGL input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YiGG a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf);subst f0.
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(Ysk a u e x z YgI _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiGK input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YQD input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
Definition YiGM {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YJ site f args ->YiEx h op ev rec root 32 site f args.
Lemma YiGN input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YiGM a op ev rec msg ->YiGI a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(Ysk a u e x z Yb8 _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiGK input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YT8 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
End QcPd.
Module QcPe.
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
Import Qjr Qc2K Qc8u QGR QEb QbiJ QT QU Qan Qf8 QbF Qx7 Qai QJ QgY QcOu Qnu QY Qbh QaJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiGO sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiEP s bs tx key ->Ya s(strlit "addr")key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ymb s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yet s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygo s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YhP1 sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time(proj1 Ix)Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t/\Ymb s t bs tx msg fence first sel).
{ refine(YMw input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>G u/\Ymb s u bs tx msg fence first sel)D Visit(reached_root _ _)(conj(proj1 Ix)(Ypf s s _ _ _ _ _ sel eq_refl))_ _ _ _ Run).
- intros u v E(R&A);split.
+exact(Ycu u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+exact(YiS s u v _ _ _ _ _ sel A(Ypf u v _ _ _ _ _ sel E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A)Fr;split.
+exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+refine(YiS s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(YuI u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
apply Keep;unfold YD in Cell;lia.
- intros en last v At Fr Ad(R&A)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(YoZ s en tx 8 20 key Fr TxKey)as Ty.
pose proof(YoZ s en bs 72 20 key Fr BlockKey)as By.
split.
+exact(proj1(Ygo5 input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)).
+exact(YiS s en last _ _ _ _ _ sel A(YhZF sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)). }
exact(proj2 Pair).
Qed.
End QcPe.
Module QcPf.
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
Import QbZD Qdl Q2r QC0 QdX QeY Qb1 QaF Qap QP6 QFc Qah Qf8 Qfp QrE QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ Qaj QcOu QP3 QQz QY QN Qkc QYd QG Qkh Qad QcPe Qau QaR Qan.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiGP input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->forall addr,Yna ev rec addr ->Yfq ev rec addr ->cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,YhzG a root_msg/\addr=(root_msg+n2w 32)%w) \/ (w2n YG<=w2n bs/\exists owns ptr len,Y7 a bs tx msg fence first owns/\ owns ptr len/\w2n msg+176<=w2n ptr/\YD ptr len addr)) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(YZu Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(Yfh bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 Yz a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y56 stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y0p a h en ev(YNf a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFQ ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfg a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKL input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKu en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg&RootRecord&EqAddr)|(Sponge&owns&ptr&len&R&O&Big&Cell)]].
+exact(YOS en z ev rec addr _ Fr Gap Above Q Stack High).
+subst addr.
destruct(YhzH a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)as(Sponge&p&rs&count&b0&ar&lg&tag&f0&j&RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(YhzI a root_msg RootRecord).
pose proof(YFQ ev bs p rs count b0 ar tx lg tag root_msg f0 j a en(conj A RootIx)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Actual).
destruct(YiEQ input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j D Hit U P Get ltac:(lia)Sponge target Query Arg Actual)as(_&Kept&_).
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans Kept(proj2(proj2 Q)))).
+pose proof(Yi63 a en bs tx msg fence first owns R Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
destruct(YiGO(fun _ _=>True)input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re)as(_&Keep).
destruct R as(hp&_&_&_&_&_&HeapTop&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len O)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YD in Cell;change(w2n Yy)with scratchStart in HeapTop;lia).
exact(Y1d z ev rec addr _ LowWord Stack(eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End QcPf.
Module QcPg.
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
Import Qdl QZ Qb1 QaF Qaa Qap Qf8 Qbc Qai QJ QP3 QcPf QYn QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiGQ input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Yl u ev 112=Yl a ev 112/\forall root_msg,YhzG a root_msg ->Yl u root_msg 32=Yl a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(YiGP input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(Yhyh a ev rec Fr Gap St)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(YhzI a root_msg RootRecord).
destruct(YYo a ev rec _ Fr Gap St LowWord)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End QcPg.
Module QcPh.
Import Qia QcPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QcE Qgp Qcm FrameIterationWork Qa3 QbJ QaG Qbp QaP QaH Qai Qay QJ QN QG Qao QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Lemma YiGR input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->YbS(dec_clock x)y j ->exists child rec parent prev rest,YaC x child rec((parent,prev)::rest) /\YF y parent/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\ Yeu x y parent prev/\Yl y parent 112=Yl x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiFT input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaC x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QcPh.
Module QcPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeS QZ QT QaF QcO FrameIterationWork Qa3 QbS QsI QxC Qe0 Qaq QJ QWw QN SiteTracker QRX Qa2 Q54.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YiGS {F} (s t:state 64 F)p:allcalls(strlit "op_dispatch")p=[] ->lreach p s Yz t ->False.
Proof.
intros Absent At.
pose proof(Ygi _ _ _ _ _ _ At(conj eq_refl eq_refl:YJ Yz(strlit "op_dispatch")[Yar]))as Here.
now rewrite Absent in Here.
Qed.
Local Lemma YiGT {F}(s t:state 64 F)g tail:lreach(If g Yahq tail)s Yz t ->eval s g=Some(ValWord(n2w 0)) /\lreach tail s Yz t.
Proof.
intro At;destruct(YdNE _ _ _ _ _ _ At)as[(Impossible&_)|(w&Guard&Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(YiGS s t Yahq eq_refl Branch).
Qed.
Local Lemma YiGU {F}(s t:state 64 F):lreach Yz s Yz t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&u&Edge&Rest)];[reflexivity|].
unfold Yz in Edge;inversion Edge;subst.
exfalso;exact(YiGS _ _ Yxl eq_refl Rest).
Qed.
Theorem YiGV {F}(s caller:state 64 F):lreach YR s Yz caller ->memory caller=memory s/\globals caller=globals s/\ (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgL s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq Yex Ybo))s Yz caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible&_)|(value&V&Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as<-.
set(ready:=YaZ s)in*.
change(lreach(Seq Yex Ybo)ready Yz caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible&_)|[Selection|(next&_&Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(YiGS next caller Ybo ltac:(vm_compute;reflexivity)Finish). }
destruct(YiGT ready caller _ _ Selection)as(Done&RunGuard).
destruct(YiGT ready caller _ _ RunGuard)as(Running&PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible&_)|(pc&_&Test)];[discriminate Impossible|].
destruct(YiGT _ _ _ _ Test)as(_&ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible&_)|(err&_&Call)];[discriminate Impossible|].
pose proof(YiGU _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(YgL ready ev rec=1);unfold YgL.
rewrite(Yayx ready false _ rec 32 Cur Done),(Yayx ready true _ ev 104 Ev Running);reflexivity.
Qed.
Lemma YiGW {F}(s:state 64 F)n:Yfx s n ->n<=YazO -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgL s ev rec=1) ->exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 64=panSem.Word gas/\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(Yayk s n Potential)as(ev&rec&tail&Ev&Cur&_&Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=YJa s(ev,rec)+Yhk s tail)in Rank.
unfold YJa in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(Yl s ev 64)as[gas]eqn:Gas.
unfold Ybw in Rank;rewrite Gas in Rank;unfold YazO in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End QcPi.
Module QcPj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy QeJ QcE QcPi Qee Qco QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qbp QaP QaH Qay QJ Qab QiV Qo1 Q1F QWw QN Qao Qa2 Qku Q54.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Y0u {F}(x:state 64 F):= (exists n,Yfx x n/\n<=YazO) /\ (forall ev,YF x ev ->YdU x ev).
Lemma YiGX {F}(x a:state 64 F):Y0u x ->Yj a=Yj x -> (forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YgL x ev rec=1) ->YeD a/\(forall ev,YF a ev ->YMF(memory a)ev=true) /\ forall op,~YgBX a op.
Proof.
intros((n&P&Bound) &Al)Frame Ready.
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
destruct(YiGW x n P Bound Ready)as(ev&g&Ev&Gas&Cap).
rewrite Ybx in Gas;injection Gas as<-.
destruct(Al ev Ev)as(len&Len&Multiple).
rewrite Ybx in Len;injection Len as<-.
assert(Unique:forall e,YF a e ->e=ev).
{ intros e A;unfold YF in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold YzO;apply andb_true_iff;split.
+now apply N.eqb_eq.
+now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(Ye2n x ev(Al ev Ev)Cap).
- intros op(e&A&Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.
Lemma YiGY {F}(x y:state 64 F)j:evaluate(YR,dec_clock x)=(None,y) ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->Y0u x ->YeD x/\forall op,~YgBX x op.
Proof.
intros Run W NC Meter.
destruct(YEO _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiGX x x Meter eq_refl Ready)as(C&_&Safe).
exact(conj C Safe).
Qed.
Definition YiGZ {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> ~YbS(dec_clock x)y j ->forall pc(op:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w op)) ->reached driver head Yz(Ybp(YaZ(dec_clock x))pc) -> (List.In(w2n op)YgBV \/w2n op=60 \/List.In(w2n op)Yoi) ->Y0u x.
Lemma YiGa {F}(start head:state 64 F)cut bs tx msg fence first Live:YiGZ start head cut bs tx msg fence first Live ->Yi1b start head cut bs tx msg fence first Live ->Yi1Y start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
destruct Writer as[In|(Range&Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(YiGY x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site(or_introl Range)))(w2n b)Failure).
Qed.
End QcPj.
Module QcPk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QaD QbV QbW1 QbW2 Qb5 Qas QeH Qld QZ Qdv QeB Qaa QeR QQ QtD QcG QqA Qbh QaJ QN Qau Qat QayS Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiGb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->YbK s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YbW bs tx log bo arr floor -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YR2 bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M((hp&old&fresh&warm&L) &Cat)Sub(Before&After&Arr&End&Low)Keys Dom Byte W.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,YR2 bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:Ydn s hp(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y(Sub b len B)Seg). }
assert(Lay:Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(YgKI s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(YgKG s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al(conj(N.le_refl _)Max)ltac:(apply Keys;cbn;tauto)ltac:(apply Keys;cbn;tauto)Dom Byte Keep)as(_&_&_&_&_&_&_&_&BG1&TG1&Block1&Tx1&Warm1&_).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj(YlZ s t hp hp _ _ Gr(N.le_refl _)Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h&parts&records&zones&os&fs&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybl s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:YcW t hp dir parts records zones).
{ refine(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)ltac:(apply Keys;cbn;tauto)_).
intros b len Piece a C.
pose proof(Yon _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir _ _ _ floor Lists Floor b len Piece).
unfold YD in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
split;[exact(YlZ s t hp hp _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeMT s t hp hp r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Keep;[right|];assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(YeMT s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(Ydw s hp index b len Ready Seg).
unfold YD in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End QcPk.
Module QcPl.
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
Import QaD Q1E QbW1 Qas Qdv QaF QQ Qac Qb4 QJ QcPk QAq QcG QN QG Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem YiGc start a b:mapped start ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,a)=(None,b) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo((Reg&Links) &ev&rec&Fr&Small&Gap&Stack).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgKF start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[split|exists ev,rec;auto].
- exact(YiGb a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(path_mapped _ _ _ _ M Site)Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(Yf2D a b bs tx msg fence first hp hp owns hp 0(w2n bs+72) (proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte(N.le_refl _) (or_intror _)_ Links).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Sub;left;left;right;right;right;right;right;auto.
+intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End QcPl.
Module QcPm.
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
Import QbW6 Qf3 QaF QQ Qac Qb4 QJ QAq QtD Qb4w QcG QN Qgn QG Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Lemma YiGd a b:mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall k,List.In k Yjt ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->memaddrs b=memaddrs a ->be b=be a -> (forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split.
- refine(Yerm a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(YN7 a b bs tx msg fence first hp hp owns hp 0(w2n pl) (proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte Low(or_intror Prefix)_ Links).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros x Lw Hi _;apply W;lia.
Qed.
End Driver.
Theorem YiGe input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)a b op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ylf op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->Yis start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->let L:=fun s=>(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s) /\Ycs s in L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L(Reg&Stack).
destruct(YgKP input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St&Keys&_&_&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(conj(YiGd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b(path_mapped _ _ _ _ M Site)Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End QcPm.
Module QcPn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QtD QaD Qio QbV QfK Qb5 Qas QeH Qag Qb4u Qdv QeB QaF Qa6 QazD Qyf QeR QQ Qac Qb4 QJ QAq QcG QazI Qw2 QWs Qbh QaJ QN Qau QG Qaz Qbz QgP Qae QbEZ Qcp.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YiGf input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall hp,Yn s hp ->w2n hp<=scratchStart ->Ycs s ->Ycs t/\ (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->let Live:=fun u=>(YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u) /\Ycs u in Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Live((Reg&Links) &Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YIA s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(YN7 s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Ydn s hp owns items ->forall a,Yi1 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YD in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yerk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcE s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YBr s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yere s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Yon _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YD in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydw s hp ix b len Ready Seg).
unfold YD in C;apply W;lia.
Qed.
Theorem YiGg input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->let Live:=fun u=>(YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u) /\Ycs u in Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(YiGf input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes D M0 Site _ Call Sub End Geo State).
intros hp H Max(ev&rec&Fr&Small&Gap&Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G&_) &_) &_).
destruct G as(h&old&fresh&warm&L).
change(YIA s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr&_&HeapMax&BL&TL&MF&Fst&Limit&Bs&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Geo as(_&_&_&TxEnd&Low).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
destruct(YM5 input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold YWy;lia|lia].
Qed.
End QcPn.
Module Q3F.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaD Qlu Qf3 Qas Q9Y Qdv QaF QQ Qb4 QJ QcPl QcPm QcPn QcG QN Qgn QG Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P:= ((YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes/\Yav s) /\Ycs s).
  Lemma YiGh(s t:state 64 F):Live s owns -> (forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Live s wide ->Live t wide) ->Yfz s t bs tx msg fence first.
Proof.
intros(((Tables&Packet) &Links) &Stack)Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(YrV s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide(fun _ _ I=>or_introl I) (conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.
Theorem YiGi input ctxt s0 k a b(op:word 8)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) -> (Ylf op \/w2n op=64 \/w2n op=92) ->Yis start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (YbK a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav a) /\ Ycs a ->Yfz a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(YiGh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(YiGe input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto)Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiGc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(YiGg input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes D M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))End Geo Init).
Qed.
End Q3F.
Module Q4y.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QfL QZ QT QU QgH QFX QaF Qap QbTX QaV QQ QOf Qbc Qay Qct QJ Qab Qaj Qlj QtD QcG QkS Qgz QN Qad6 QbFu Qao QMy Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Variables ev rec:word 64.
Let observe:=fun s=>G s/\Ya9 s ev rec.
Lemma YiGj s t:Yj t=Yj s ->observe s ->observe t.
Proof.
intros Frame((R&Links) &St);split;[split|].
- exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(Ycc s t Frame Links).
- exact(YiU s t ev rec(f_equal(@Yx F)Frame)St).
Qed.
Local Abbreviation keep:=(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem YiGk s t op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->observe z) ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply YiGj with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz)).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YiGj with(s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R)Su).
Qed.
Theorem YiGl s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->eval s Yar=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yl s ev 112=Word current ->Yl s current 32=Word target -> (forall x u v,reached Yz s(Yh guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(Yjn Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=Ya2 s(n2w 71))in*.
eapply YiGk;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct Yahw as(cost&Route).
pose proof(Yd93 Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye27 en fin(n2w 71)YgEd(Yh guestFn_op_selfbalance)r observe(YiGj) (ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgEd(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YfZj _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St);exact(proj1 St).
- intros x y E;now apply YiGj.
- intros stmt x y o0 fuel Check Mx(R&St)Run0 Flow0.
destruct(Yt0 stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1&Keys&Low0).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr0&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom&_&Byte&_).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (fun p B=>Low0 p(N.le_trans _ _ _ B Max))R)St1).
- eapply YiGj with(s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Q4y.
Module QcPo.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaF QaV Qbo QQ Qbc Qay Qb4 Qct QJ QaU Qab Q4y QcG Qgz QN Qad6 Qao Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YiGm(s:state 64 F)(byte:word 8)lower:=let entry:=Ya2 s(w2w byte)in forall steps dest fn args ret,Ygr(w2w byte)dispatcher=Some(steps,Some(Seq(panLang.Call dest fn args)(panLang.Return ret))) ->reached Yz s(panLang.Call dest fn args)entry ->forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->YaX res ->lower<=clock z ->L entry ->L z.
Lemma YiGn s t:Yj t=Yj s ->L s ->L t.
Proof.
intros Same(Reg&ev&rec&Fr&Small&Gap&Stack).
destruct(YiGj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto].
Qed.
Lemma YiGo s(byte:word 8)lower cost p r z:let en:=Ya2 s(w2w byte)in YiGm s byte lower ->Ygr(w2w byte)dispatcher=Some(cost,Some p) ->YaES p=true ->reached Yz s p en ->evaluate(p,en)=(r,z) ->Yah r ->lower<=clock z ->L en ->L z.
Proof.
intros en Leaf R Check Here Exec Flow Cut Start.
destruct p;try discriminate Check.
- destruct p1;try discriminate Check;destruct p2;try discriminate Check.
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec;rewrite fix_clock_evaluate in Exec.
lazymatch type of Exec with context[evaluate(?q,en)]=>set(call:=q)in*end.
assert(At:reached Yz s call en)by(eapply reached_child;[exact Here|constructor]).
destruct(evaluate(call,en))as[[x|]u]eqn:E in Exec.
+injection Exec as<- <-;exact(Leaf _ _ _ _ _ R At _ _ E Flow Cut Start).
+assert(T:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
apply(YiGn u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _)in Exec;[destruct(_<=?_)in Exec|];injection Exec as _<-;reflexivity.
- apply(YiGn en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _<-;reflexivity.
Qed.
Theorem YiGp s t(byte:word 8)lower:eval s Yar=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YiGm s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time(Reg&ev&rec&Fr&Small&Gap&Stack).
set(en:=Ya2 s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))YBU)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaET in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Ygr(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(Yl2 _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
pose proof(Yjn Yz s s t _(proj1 M) (reached_root _ _)Fetch Call)as At.
assert(Here:reached Yz s p en)by exact(Yd93 _ _ en(w2w byte)eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:Yah r).
{ destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(w2w byte)k(proj1 M)Fetch Call W)as(y&j&J& [(rv&Ret&_)|(exn&h&Throw&_)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as ->_;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as ->_;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(YaP _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(YiGj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(YiGo s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz&next&cursor&Record&Low&Fits&Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->Yah o ->G y/\Ya9 y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as<- <-;exact(conj Gz Sz). }
destruct(YiGk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t(w2w byte)Fetch M Record Low Fits Own Room Transfer Call)as(End&S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End QcPo.
Module Qh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu QfY QeJ Qf3 QcE QZ QaF Qcm FrameIterationWork Qa3 QbS Qam QaG QmE Qbp QaP QQ QaH QkJ Qac Qay Qb4 QJ Qaj Qlj QiV QQI Qo1 Q3F QcPo QdL Qjx QcG QN Qao Qa2 Qcp.
Import Qor QdN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiGq {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j ->YiFV x ->Yfz x y bs tx msg fence first) /\ (~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybp(YaZ(dec_clock x))pc in ~Ye6 a b ->List.In(w2n b)Yf2 ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc -> (~YQQ a(w2n b) ->Yb4 start y -> (YiFe a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiFb a u bs tx msg fence first) /\ (~List.In(w2n b)Ypd ->Yo4 bs tx msg fence first y))).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
  Definition YiGr(a:state 64 F) (op:word 8)lower:=forall wide:word 64->N->Prop,(wide=owns \/YQQ a(w2n op) \/List.In(w2n op)Ypd) -> (forall p len,owns p len ->wide p len) ->YiGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.
Definition YBj(s:state 64 F)lower:=forall a u(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=71 ->Yny owns a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->L a ->Yfz a u bs tx msg fence first.
  Definition YiGs(s:state 64 F)lower:=forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ye6 a op ->List.In(w2n op)Yf2 ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a -> (YQQ a(w2n op) \/List.In(w2n op)Ypd) ->Yfz a b bs tx msg fence first.
Lemma YiGt(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall ev,YF s ev ->Ybw s ev 16=0) ->Yny owns s ->YBj s lower -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a ->List.In(w2n op)Yf2 ->YiGr a op lower) ->YiGs s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71/\Yny owns a))as[(Byte&Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(Yw5 _ Writer)as(_&_&Ar&_).
assert(Info:~Ylf op/\w2n op<>64/\w2n op<>74).
{ unfold Ylf;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr&Hash&Ne).
assert(Operands:forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(YerX a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:Yx a<>Yx s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
pose proof Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybw,Yl;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yl in*;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash(or_introl Writer)Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(YiGh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(YiGp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch(path_mapped _ _ _ _ M At) (Incl packet bytes Owned)Room(Leaf wide(or_intror Light)Incl)E Time Init).
Qed.
Lemma YiGu(start s:state 64 F)lower(I:state 64 F->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall ev,YF s ev ->Ybw s ev 16=0) ->Yny owns s ->YBj s lower -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a ->List.In(w2n op)Yf2 ->YiGr a op lower) ->YiGq start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x) ->YiFf start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&Other).
destruct Lx as(Lx&_).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(YiGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl(proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:Yd4 L s a(lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(YiGt s lower M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.
Lemma Yms {F}(Live:state 64 F->Prop)s a lower:Yd4 Live s a(lower+1) ->Yd4 Live s a lower.
Proof.
intros(x&Past&On&Time&Eq&Hist).
exists x;exact(conj Past(conj On(conj(N.le_trans _ _ _(N.le_add_r _ _)Time)(conj Eq Hist)))).
Qed.
End Qh4.
Module QcPp.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QfZ QaR Qat QaT Qae.
Open Scope N_scope.
  Lemma YiGv {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:Y7 s bs tx msg fence first owns ->Yci s other_bs other_tx msg f lo key ->Yci s bs tx msg fence first key.
Proof.
intros(hp&_&_&_&P&_&_&_&Lower&Middle&Upper&End&B&T&_) (Al&Floor&X& (h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&Rest) &Held).
rewrite B in Bs;injection Bs as<-.
rewrite T in Ts;injection Ts as<-.
unfold Yn in H,P;rewrite H in P;injection P as<-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End QcPp.
Module QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy Qlu QfY QeJ QcE QaF Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP QaH QkJ Qay Qb4 QJ QiV QcPj QQI Qor Qh4 QdL QN Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcPp Q8j QaR Qab QbZ.
Definition YiGw {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x -> (YbS(dec_clock x)y j ->YiFV x ->Yfz x y bs tx msg fence first) /\ (~YbS(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybp(YaZ(dec_clock x))pc in ~Ye6 a b ->List.In(w2n b)Yf2 ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->Yb4 start y -> (w2n b=240 \/w2n b=245) ->YiFe a u(w2n b) ->YiBN a u msg).
Lemma YiGx {F}(a:state 64 F)v:List.In v Yf2 ->~YQQ a v ->~List.In v Ypd -> (v=60 \/List.In v Yoi) /\~YeD a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v Yoi).
{ unfold YQQ in Heavy;unfold Yf2 in In;unfold Ypd in Outside.
unfold Yoi;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold YQQ;tauto].
Qed.
Lemma YiGy {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop): (forall y,Live y ->exists owns,Y7 y bs tx msg fence first owns) ->YiGZ start head cut bs tx msg fence first Live ->YiGw start head cut bs tx msg fence first Live ->YiGq start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns&Rt).
assert(Ru:Y7 u bs tx msg fence first owns)by exact(Ya0 y u bs tx msg fence first ltac:(rewrite End;reflexivity)owns Rt).
destruct(Trace msg Contract)as(b0&tx0&f&lo&K).
exact(YiGv u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(YiGx a _ Writer Heavy Outside)as(Range&Fail).
exfalso;apply Fail;exact(proj1(YiGY x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QcPq.
Module Qmg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy QeJ QZ QarE QcPi QaF FrameIterationWork Qa3 QbS QaG QaX Qbp QaP QaH QJ Qab QgQ QcPj Qo1 QN SiteTracker QG Qa2 Qku.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiGz {F}(s t:state 64 F):follows_route dispatch_edges YR s Yz t ->lreach YR s Yz t.
Proof.
intros R.
assert(L:lreach YR s YR s)by constructor.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct R as(q&u&D&Edge&R);injection D as<-;destruct(YdNC _ _ _ _ Edge)as[Step|(f&args&ls&rt&Bad&_)]; [pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_& ->);exact L.
Qed.
Lemma YHX {F}(start a x:state 64 F):code start=Yi ->reached QG.entry_call start Yz a ->Yj a=Yj x ->Y0u x ->YeD a/\forall ev,YF a ev ->YMF(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(YeX _ _ _ _ start a dispatch_iteration_route Code Site)as(iter&_&Route).
destruct(YiGV iter a(YiGz _ _ Route))as(Mem&Gl&Flag).
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YgL x ev rec=1).
{ unfold YgL,Ybw,Yl;rewrite<-M,<-G,Mem,Gl;exact Flag. }
destruct(YiGX x a Meter Frame Run)as(C&S&_).
exact(conj C S).
Qed.
Definition YkT {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->live_history Live head x ->forall a(op:word 8),Yj a=Yj x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> (List.In(w2n op)YgBV \/w2n op=60 \/List.In(w2n op)Yoi) ->Y0u x.
Lemma YiH0 {F}(start head:state 64 F)lower bs tx msg fence first Live:YkT head lower Live ->YiGZ start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (Ybp(YaZ(dec_clock x))pc)op eq_refl Site Fetch Range).
Qed.
End Qmg.
