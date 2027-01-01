From Candidate Require Import ProofBatch0064 ProofBatch0092 ProofBatch0091 ProofBatch0090 ProofBatch0123 ProofBatch0067 ProofBatch0014 ProofBatch0018 ProofBatch0003 ProofBatch0023 ProofBatch0058 ProofBatch0122 ProofBatch0000 ProofBatch0021 ProofBatch0066 ProofBatch0035 ProofBatch0039 ProofBatch0004 ProofBatch0007 ProofBatch0110 ProofBatch0108 ProofBatch0001 ProofBatch0024 ProofBatch0046 ProofBatch0082 ProofBatch0121 ProofBatch0053 ProofBatch0069 ProofBatch0065 ProofBatch0044 ProofBatch0089 ProofBatch0116 ProofBatch0119 ProofBatch0013 ProofBatch0022 ProofBatch0025 ProofBatch0002 ProofBatch0117 ProofBatch0118 ProofBatch0083 ProofBatch0084 ProofBatch0063 ProofBatch0081 ProofBatch0054 ProofBatch0057 ProofBatch0120 ProofBatch0045 ProofBatch0034 ProofBatch0086 ProofBatch0096 ProofBatch0106 ProofBatch0102 ProofBatch0093 ProofBatch0101 ProofBatch0100 ProofBatch0060 ProofBatch0006 ProofBatch0085 ProofBatch0012 ProofBatch0055 ProofBatch0047 ProofBatch0043 ProofBatch0040 ProofBatch0062 ProofBatch0059 ProofBatch0097 ProofBatch0010 ProofBatch0036 ProofBatch0041 ProofBatch0037 ProofBatch0005 ProofBatch0077 ProofBatch0080 ProofBatch0011 ProofBatch0099 ProofBatch0098 ProofBatch0073 ProofBatch0052 ProofBatch0076 ProofBatch0051 ProofBatch0095 ProofBatch0026 ProofBatch0109 ProofBatch0032 ProofBatch0078 ProofBatch0074 ProofBatch0038 ProofBatch0029 ProofBatch0049 ProofBatch0056 ProofBatch0068 ProofBatch0070 ProofBatch0075 ProofBatch0020 ProofBatch0088 ProofBatch0071 ProofBatch0072 ProofBatch0009 ProofBatch0019 ProofBatch0104 ProofBatch0111 ProofBatch0114.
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
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcPr.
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
Import BBCall QbSX BBCopy QpO QcE QcOh QbSR Qb1 QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QbD Qpd Qbp QaP QaH Qbu QkJ Qai Qay QcNb QJ QcOn QN QDh QG Qao Qar.
Import QcNl.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiH1(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,YgA9 a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgAR a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgAV a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaC x ev rec tail ->YaE a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall z,YiAt a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiDv a u ev rec ->YiE6 a u ev rec ->YYz start a a u ev rec tail lower/\YiBP a u.
Theorem YiH2 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiH1 start lower ->YiDw start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(YiE8 input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End QcPr.
Module QcPs.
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
Import BBCall BBCopy Qbwn QcPr QcOh QcOr FrameIterationWork Qa3 Qah Qbp QaP QQ QaH Qbu Qac Qai QJ QcOo QN QG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Theorem YiH3 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiH1 start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(YiEB a u ev rec Ma Fr Gap Open)as Resume.
destruct(YiEE false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)as(_&_&Capture&Obs& (caller&V&Q&Fits&Fields) &Address&child&cr&msg&Act&C&Fc&G&L&Link&B).
split;[|exact Address].
refine(conj Obs(conj(YhFg caller u ev rec tail root stack Nest(proj1(proj1 Q))Fits(fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End QcPs.
Module QcPt.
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
Import Qgd Qgr QaI Qai QJ QN QG QmN QcMR Qcf Qaq QT Qab QQX Qql QbK QaF QAu Qah QjM QlI QQ Qac Qq7 QcO8 QcOA QcOC QcLr QcOD QcNm.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QTa Qpf QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qap.
Import ListNotations.
Import QkK Q0n QIF QbSb Qcj.
Import QcMS.
Import BBCall BBCopy Qgr Qsm QaF FrameIterationWork Qa3 QcK7 Qbp QaP QaH Qai QG QmN.
Import Qac QQ Qah QN QJ Qab Qap QcKS QdN Qp3 Qpd Qbu QcNg QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiH4 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi78 start lower ->Ynp start lower ->YiCN start lower ->YiCM start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold Ypd in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 a(n2w(w2n op))) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args).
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
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 a(n2w(w2n op))) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiCV input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiCX _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi7C a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(YiCT start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)as[Ok|(z& (en&mid&Reach&ReturnG&Quiet&Origin&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiBS(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_introl Quiet)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(intuition congruence)Ex(fun _=>conj Quiet(conj Origin Operand))ltac:(intro Contra;contradiction)).
Qed.
End QcPt.
Module QcPu.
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
Import QbZU Qba5 QbZQ QbYi QbiV QbiX Qdl QZ QT QaF Qaa QfB QaG QbD Qah QaM QQ Qbu Qac Qai QJ Qab QY QN SiteTracker QG.
Import SourceSemantics Parameters.
Import QcLU Qzs QbFM Qah QG Qgv QbiY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Theorem YiH5 input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yt9 s ev rec ->Yad s ev ->Yl t ev 112=Yl s ev 112.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k s D Site)as(block&Hb&Floor).
rewrite Bs in Hb;injection Hb as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(YgoX input ctxt s0 k Yz s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root Yz s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YKM input ctxt s0 k Yz s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTu input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3l input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log(fun h' mid H E Path=>Y15 input ctxt s0 k Yz s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2&_&_&_&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(YgSv s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QcPu.
Module QcPv.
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
Import QiD Q27 QhV Qb1 QV9 QaF Qap QbD Qah Qzs QbFM QUa QQA Qj7 QcNn QQ QbF Qbc Qac Qai QJ QY QN QJ8 QG QQz QYn QeY QZ Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiH6 input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YU9 a ev rec ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YDf)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(Yhyh a ev rec Fr Gap St)as(_&Hand&_).
pose proof(YcS a ev rec St)as Floor0.
refine(YZu Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YVX h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yl t ev 112=Yl h ev 112).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(YiBn input ctxt s0 k _ YBD h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- exact(YiBn input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiBq input ctxt s0 k _ YAy size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
destruct(Yhyh t ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yl in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite<-Slot.
Qed.
End QcPv.
Module QpV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QbSb Qgd BBCopy QcE Qqn Qsm QcKB QmM Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG QbD Qah QaI Qcj QUa QcNy Qgv QcLO QcNo QcKA QcKS QcK7 Qbp QaP QQ QaH QkJ Qac Qai Qay QJ QdL QN QYd QDh QG Qao QoX QmT Qfw Qar.
Import QdN QcPu QQz QcPg QcPv QZ Qj7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiH7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->YQQ a(w2n op) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->qbb a ev rec u/\ (~List.In(w2n op)Yoi ->Yl u ev 112=Yl a ev 112).
Proof.
intros D start U P Warm(Self&Log&Destr&Transient&Storage&Writes&Core)head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u/\Yl u ev 112=Yl a ev 112) ->qbb a ev rec u/\(~List.In(w2n b)Yoi ->Yl u ev 112=Yl a ev 112))by(intros(Q&Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E&Buf)|(I&Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(YiGQ input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(YiBY input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(Yi3p input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(YiH5 input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YhzV input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap(Yi2n input ctxt s0 k a ev rec D Site Tab)). }
exact(YhzF input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap(Yi2n input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(YhzZ input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&aa&ak&Linked&_).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YhzW input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof Ex as((Act2&_) &_).
unfold YF in Act,Act2;rewrite Act2 in Act;injection Act as<-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yi0Q input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap(Yi0X input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(YiBu _ _ _ Warm(YiBv _ _ _ Core)Acc head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(YiH6 input ctxt s0 k lower a u ev rec(w2n b)D U P Site ltac:(tauto)Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiBp input ctxt s0 k lower a u ev rec(w2n b)D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBw[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl))head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YiH6 input ctxt s0 k lower a u ev rec 59 D U P Site(or_intror(or_intror eq_refl))Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiBr input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBw[60;59]_ _ 60 Warm Core(or_introl eq_refl)head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YiCH input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(Yi3S _ a u ev rec l(w2n b)M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Ex Logs Pb Arena Buf Body).
Qed.
Lemma YiH8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->YQQ a(w2n op) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->YdX a u ev rec/\Yad u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(YiH7 input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End QpV.
Module QpJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qhx Qgd BBCopy QnU QcPs QcPr QcOh Qaw Qb1 QaF FrameIterationWork Qa3 Q4O QbS Qah Qcj QQ QaH Qbu QkJ Qhb QcOL Qai Qcc QcPt Qaf Qaq QJ QiV QcKd QQI QdL QpV QY QN Qgs QG QmT Qfw Qp3 QqQ QpS Qar.
Import Qor QbJ Qj7 Qpd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma YiH9 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YVE[60;59]start lower ->YA0 start lower ->YAe start lower ->YiCM start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiBt _ _(YiBv _ _ _ Core))as Calls.
exact(YiH4 input ctxt s0 k lower D U P(Yi7L _ _(Yi8h _ _ Calls))Head(YiCt input ctxt s0 k lower D U P Calls Head(YiFm _ _ Paid) (YiFn _ _ M Paid) (YiDy input ctxt s0 k lower D U P Head Cr(YiH2 input ctxt s0 k lower D U P(YiH3 input ctxt s0 k lower D U P))))).
Qed.
Import QdN Qcm Qbp QDh QaP Qao Qay QkJ Qam QbD Qap QcE.
Definition payment_rejected(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->YZ(dec_clock x) ->List.In(w2n op)Ypd ->~YiFe a u(w2n op) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Lemma YiHA input ctxt s0 k head lower bs tx msg fence first Live:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Ynp start lower ->Yqx start lower ->YiCM start lower ->YgA4 start lower/\payment_rejected start lower ->YiFf start head lower bs tx msg fence first Live ->YiFY start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch(Dispatch&Reject)Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop&Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass&Other).
pose proof(YBk(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[I _];contradiction).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:YZ a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg59(w2n fp)(globals(Ybp(YaZ(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybp(YaZ(dec_clock x))pc)p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start s p lower M(Yaa _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg5G _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(YQQ a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New&Outside).
destruct(classic(List.In(w2n b)Ypd))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qj7.qbb a ev rec u \/Qpd.YYz start a a u ev rec tail lower/\ YiFa a u bs tx msg fence first).
{ destruct(classic(YiFe a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec(YeG x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\YeD(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YQQ;do 7 right;left;exact(conj(eq_sym Q)C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(YeG x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_&_&Tag&_).
destruct(proj1(Kind fresh(proj1(proj2 Cu)))Tag)as(Create&Address).
exact(YiFc a u bs tx msg fence first Address(New Create)parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(Yi1F u(Yku(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(YiFd start a u lower bs tx msg fence first ev rec tail root stack(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest Step Pass(Yi1F x a bs tx msg fence first eq_refl Keys)). }
pose proof(YiH8 input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out&Obs) &_).
pose proof(proj1 Out)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi1F u(Yku(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yi18 bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest Et Ct Obs Pass(Yi1F x a bs tx msg fence first eq_refl Keys)).
Qed.
End QpJ.
Module QjV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QZ QbJ QiV QmG QfZ Qa2.
Open Scope N_scope.
Definition YiQ {F} bs tx msg fence first(s:state 64 F)ev:=exists pm addr,Yl s ev 112=panSem.Word pm/\Yl s pm 32=panSem.Word addr/\ (Ycv bs addr \/Yci s bs tx msg fence first addr) /\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
  Definition YtC {F}(s:state 64 F)ev rec tail:= (Yl s rec 16=panSem.Word(n2w 2) /\Yl s ev 112=Yl s rec 40) \/exists(p:word 64)r m pm,List.In(p,r)tail/\Yl s r 16=panSem.Word(n2w 2) /\ Yl s r 40=panSem.Word m/\Yl s ev 112=panSem.Word pm/\ w2n ev+280<=w2n(pm+n2w 32)%w/\Yl s pm 32=Yl s m 32.
Lemma Yuz {F}(s:state 64 F)bs tx msg fence first ev rec tail:YaC s ev rec tail ->Yo4 bs tx msg fence first s ->YtC s ev rec tail ->YiQ bs tx msg fence first s ev.
Proof.
intros C Keys[ (Tag&Pointer) | (p&r&m&pm&I&Tag&Slot&Pointer&Gap&Same) ].
- assert(M:exists m,Yl s rec 40=panSem.Word m).
{ destruct C as(_&_&Chain).
inversion Chain as[? ? Root|? ? parent prev kind m rest NZ Link More];subst.
- rewrite Root in Tag;discriminate Tag.
- exists m;exact(proj2(proj2(proj2 Link))). }
destruct M as(m&Slot).
destruct(Keys ev rec tail C ev rec(or_introl eq_refl)Tag m Slot)as(key&Addr&Gap&K).
exists m,key;exact(conj(eq_trans Pointer Slot)(conj Addr(conj(or_intror K)(or_intror Gap)))).
- destruct(Keys ev rec tail C p r(or_intror I)Tag m Slot)as(key&Addr&_&K).
exists pm,key;exact(conj Pointer(conj(eq_trans Same Addr)(conj(or_intror K)(or_intror Gap)))).
Qed.
End QjV.
Module QcPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU QgH Qb1 QwK QR7 QFI Qvr QaF Qaa Qap QaV Qx8 Qbo QQ Qbc Qay Qaj QYn Qmx QN Qao Qkh QST QMT QfP.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Definition slot_state {F}(origin x:state 64 F)ev rec:=YaE x ev rec/\Yl x ev 112=Yl origin ev 112.
Lemma YiHB {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(YeG x y ev rec D S)|].
unfold Yl;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YiHC {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->slot_state s z ev rec) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(Yhyh s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yl;fold a.
set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma YiHD {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaE s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YaE t ev rec/\Yl t ev 112=Yl s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(Ye0w s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev&R&Empty&Placed) &Bank&Record).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0s s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem YiHE {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaE t ev rec/\Yl t ev 112=Yl s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YaE x ev rec/\Yl x ev 112=Yl s ev 112).
refine(Ye0v ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(YeG x y ev rec D S)|].
unfold Yl;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(Y3a stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(Yhyh x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(Yf9U stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Good)Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(YiHD x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.
Lemma YiHF {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->slot_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YiHB origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(YiHD en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans K W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YiHG {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya2 s(n2w(YNP exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(Ye2B exchange)as(Route&Look).
apply(YAT en z _ _ _(fun x=>slot_state s x ev rec)r Route Look eq_refl M(fun x y=>YiHB s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange; [refine(Ye1q ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye1p ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:slot_state s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YiHB s x y ev rec) |exact(fun x y a b i j sp r=>YiHF s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split; [exact(Y3a stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(Yhyh x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(Yf9U stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Fw)W)). }
exact(YiHC s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.
Theorem YiHH {F}(s t:state 64 F)ev rec b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(YiHC s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiHE b(Ya2 s(n2w b))z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End QcPw.
Module QcPx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT Qag QU Q28 Q20 QeY Qb1 QwK QaF Qaa Qap QNX QNU QpL QL0 QNm Q1t QaV QaY Qbo QQ Qbe Qbc QPk Qaj QYn QcPw QN Qkh Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiHI {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaE s ev rec ->evaluate(YSY,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaE u ev rec).
{ apply(Ydzl s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
destruct(Yhyh u ev rec Fr Gap Lu)as(Cls&_&_&Apart&_).
pose proof(Yf9U YUk u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(Ydzm s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold Yl;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Fr as(_&HiEv&_);change(w2n ev+280<=2965299200)in HiEv.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiHJ {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaE s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVo s nbytes Arg)in Run.
destruct(Yhyh s ev rec Fr Gap(conj Stack(conj Bank Packet)))as(Cls&_&_&Apart&_).
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(Y3a(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+exact(Yf9U _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Good).
- pose proof(Y3a(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Yf9U _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YiHI u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem YiHK {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(YiHJ en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(YeG u t ev rec End Next)|unfold Yl;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.
Theorem YiHL {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(YiHC s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiHK b(Ya2 s(n2w b))z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QcPx.
Module QcPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QZ QmM QaF QaG Qfp QQ Qbu Qbc Qb4 QJ QN QG Qkh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qb1 QwK Qap FrameIterationWork Qab Qfx Qfa.
Import QYn QcPx QcPw QM7 Qad QbbL Q8y QeY.
Local Opaque Yyl YcN.
Theorem YiHM input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8)hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Ye6 a op ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->YaE a ev rec ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Yz,a)=(None,out) ->YdX a out ev rec/\Yl out ev 112=Yl a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS a ev rec Sx)as Low.
assert(B:YrB(w2n op)=true ->YdX a out ev rec)by(intro Test;exact(Ye2F a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(Yhyi a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(YiHL a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(YiHH a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(Yhyj input ctxt s0 k a out root stack ev rec tail op D Site(or_introl LoadOp)Fetch M N Sx Call).
- exact(Yhyj input ctxt s0 k a out root stack ev rec tail op D Site(or_intror Jump)Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(YiHG ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(YgVh a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other&Active&Test)].
+exact(Yfet a out ev rec op E Fetch M Fe Gap Sx Call).
+unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2l a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QcPy.
Module QcPz.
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
Import QcH Qek Qau QfZ QaR QUn Qbh Qat Qae.
Open Scope N_scope.
Lemma YiHN(owns:word 64->N->Prop)key:aligned 3 key ->Ycg 20 owns key ->forall j,j=0 \/j=8 \/j=16 ->exists b n,owns b n/\w2n b<=w2n key+j/\w2n key+j+8<=w2n b+n.
Proof.
intros Al(Size&Cover)j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _(ex_intro _ j(conj Small eq_refl)))as(b&n&O&Fit).
unfold YD in Fit;rewrite(YoW key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.
  Lemma Y8h {F}(s:state 64 F)bs tx msg fence first owns key:Y7 s bs tx msg fence first owns ->aligned 3 key ->w2n msg+176<=w2n key ->Ycg 20 owns key ->Yci s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(YiHN owns key Al Cover 0(or_introl eq_refl))as(b0&n0&O0&L0&H0).
destruct(YiHN owns key Al Cover 8(or_intror(or_introl eq_refl)))as(b1&n1&O1&L1&H1).
destruct(YiHN owns key Al Cover 16(or_intror(or_intror eq_refl)))as(b2&n2&O2&L2&H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key/\len=24);split;[|right;auto].
apply(Yf1J s bs tx msg fence first owns(fun b len=>b=key/\len=24)R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k(-> & ->)Seg.
destruct(proj1 G r I)as((Base&_&Wide&Contents) &Away).
pose proof(YcE s hp _ _ _ _ Contents Base Wide c k Seg)as(_&Size&_).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold YU in*;lia.
- intros b len(-> & ->).
destruct R as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b0 n0 O0)as(B&_).
pose proof(Bounds b2 n2 O2)as(_&_&T).
split;[lia|split;[reflexivity|intros hp P]].
unfold Yn in H,P;rewrite H in P;injection P as<-;lia.
Qed.
End QcPz.
Module Qim.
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
Import QcPz QjV Qek QaR QmG QZ Qap Qaa.
Open Scope N_scope.
Definition Yjv {F}(head:state 64 F)msg owns:=forall key,Yl head msg 32=panSem.Word key ->Ycg 20 owns key.
  Definition YiHO {F}(head x:state 64 F)bs msg ev:=exists pm key,Yl x ev 112=panSem.Word pm/\Yl x pm 32=panSem.Word key/\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\ (Ycv bs key \/Yl head msg 32=panSem.Word key/\aligned 3 key/\w2n msg+176<=w2n key).
Lemma YuM {F}(head x:state 64 F)bs tx msg fence first ev owns:Yjv head msg owns ->Y7 x bs tx msg fence first owns ->YiHO head x bs msg ev ->YiQ bs tx msg fence first x ev.
Proof.
intros Root R(pm&key&Link&Field&Place&Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At&Al&Low)];[now left|right].
exact(Y8h x bs tx msg fence first owns key R Al Low(Root key At)).
Qed.
Lemma YiHP {F}(head x:state 64 F)bs msg ev pm parent:YH parent ->Yl x ev 112=panSem.Word pm ->Yl x pm 32=panSem.Word(parent+n2w 240)%w ->w2n ev+280<=w2n(pm+n2w 32)%w ->YiHO head x bs msg ev.
Proof.
intros(Low&High&_)Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240/\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qim.
Module QcQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QbcD QZ Qgp Qhh Qaa Qbu QiV QjV Qim Qih Qs7.
Open Scope N_scope.
Local Opaque evaluate.
Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
  Definition YiHQ(s:S) (frames:list(word 64*word 64)) :=forall prefix p r rest,frames=List.app prefix((p,r)::rest) ->YiHO head s bs msg p \/YtC s p r rest.
Lemma YiHR s p r rest:YiHQ s((p,r)::rest) <-> (YiHO head s bs msg p \/YtC s p r rest) /\YiHQ s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All((p,r)::pre));cbn;now rewrite<-E.
- intros(H&T) [|a pre]q u xs E;cbn in E.
+injection E as<- <- <-;exact H.
+injection E as _ E;exact(T pre q u xs E).
Qed.
Lemma YiHS(s t:S)ev rec tail root stack tx fence first:nested_frames root stack((ev,rec)::tail) ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 ->Yl t msg 32=Yl s msg 32 -> (forall p r,List.In(p,r)((ev,rec)::tail) ->Yi13 bs tx msg fence first s p r) ->YiHQ s((ev,rec)::tail) ->YiHQ t((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(Yra _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->forall i,List.In i Yayh ->Yl t u i=Yl s u i)by(intros q u I i W;exact(Obs _(Links(q,u)I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(YgXZ _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in A;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u[Eq|I];[injection Eq as<- <-;lia|].
pose proof(proj1(Ymh _ _ _ _ _ N q u I)).
pose proof(YgXZ _ _ _ N q u(or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:Yl t p 112=Yl s p 112).
{ destruct I as[Eq|J];[injection Eq as<- <-;exact Active|].
destruct(Ymh _ _ _ _ _ N p r J)as(B&_&Roof&_).
pose proof(YgXZ _ _ _ N p r(or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm&k&A&B&Place&Src)|[(Tag&Ptr)|(q&u&m&pm&J&Tag&Slot&Ptr&Gap&Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _(conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold Yl;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I)by(cbn;tauto).
rewrite(Keep p r I 40)by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k&_&Bound&_).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40)by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold Yl;rewrite !High by lia;exact Same.
Qed.
Lemma YiHT(s:S)ev rec tail child top cm pm:YiHQ s((ev,rec)::tail) ->Yl s child 112=panSem.Word cm ->Yl s ev 112=panSem.Word pm ->Yl s cm 32=Yl s pm 32 ->w2n child+280<=w2n(cm+n2w 32)%w ->YiHQ s((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply YiHR;split;[|exact Frames].
destruct(proj1(proj1(YiHR s ev rec tail)Frames))as[(p&k&A&B&_&Src)|[(Tag&Ptr)|(q&r&m&p&I&Tag&Slot&Ptr&_&Same)]].
- rewrite Parent in A;injection A as<-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as<-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End QcQ0.
Module Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgp QbJ QaG Qbu QiV QjV QcQ0 Qim Qb0 Qa2.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
Definition Yp2(s:S):=forall ev rec tail,YaC s ev rec tail ->YiHQ head bs msg s((ev,rec)::tail).
Lemma YiHU:Yoy head -> (forall ev,YF head ev ->Yl head ev 112=panSem.Word msg) -> (exists key,Yl head msg 32=panSem.Word key/\aligned 3 key=true/\w2n msg+176<=w2n key) ->Yp2 head.
Proof.
intros(e&r&E&R&Tag)Pointer(key&Cell&A&Floor)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YmQ _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply YiHR;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros[|i pre]p q rest Bad;discriminate Bad.
Qed.
Lemma YuQ(s:S)ev rec tail:Yp2 s ->YaC s ev rec tail ->~YtC s ev rec tail ->YiHO head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(YiHR head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.
Lemma YiHV(s:S)ev rec tail:YaC s ev rec tail ->YiHQ head bs msg s((ev,rec)::tail) ->Yp2 s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma YiHW(s t:S)ev rec tail root stack tx fence first:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 ->Yl t msg 32=Yl s msg 32 ->Yo4 bs tx msg fence first s ->Yp2 s ->YiHQ head bs msg t((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(YiHS head bs msg s t ev rec tail root stack tx fence first N O A M(Keys ev rec tail C)(Old ev rec tail C)).
Qed.
Lemma YiHX(s t:S)child top ev rec tail root stack tx fence first:YaC s child top((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YaC t ev rec tail ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 ->Yl t msg 32=Yl s msg 32 ->Yo4 bs tx msg fence first s ->Yp2 s ->Yp2 t.
Proof.
intros C N Ct O A M Keys Old.
apply(YiHV t ev rec tail Ct).
exact(YiHS head bs msg s t ev rec tail root stack tx fence first N O A M(fun p r I=>Keys child top _ C p r(or_intror I)) (proj2(proj1(YiHR head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End Qi4.
Module QcQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QuE QbeA QCi QXZ QbgF QyV Qbdr QcE QZ Qgp Qhh QbJ QaG Qbu QJ QiV QcQ0 Qi4 Qa2 Qih.
Open Scope N_scope.
Local Opaque evaluate.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(Yp2 head bs msg).
Local Abbreviation Keys:=(Yo4 bs tx msg fence first).
Lemma YiHY(start s t:S)child top parent prev tail:Yb4 start s ->YaC s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yeu s t parent prev ->Yl t parent 112=Yl s parent 112 ->Yl t msg 32=Yl s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Ptr Cell Old Targets.
refine(YiHX head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(YqU s t parent prev _ _ More(proj1(Yra _ _ _ _ _ Sub))Obs).
Qed.
Lemma YiHZ(start s t:S):Yb4 start s -> (forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yeu s t ev rec/\Yl t ev 112=Yl s ev 112) ->Yl t msg 32=Yl s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&rec&tail&root&stack& ((Act&Cur&_) &_) &Nest&Ch&_)Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A&C&Obs&Ptr).
apply(YiHV head bs msg t ev rec tail).
- exact(conj A(conj C(YqU s t ev rec _ _ Ch(proj1(Yra _ _ _ _ _ Nest))Obs))).
- exact(YiHW head bs msg s t ev rec tail root stack tx fence first(conj Act(conj Cur Ch))Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End QcQ1.
Module QcQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcE QZ QeY Qb1 QaF Qaa Qcm FrameIterationWork Qa3 QbS QaG Qcj Qbp QaP QQ QaH Qbu Qb7 Qac Qay Qb4 QlP QJ Qab Qaj QiV QcPy Qi4 QcQ1 QY QaR QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qam QkJ QlE.
Definition YiHa {F}(x y u:state 64 F)j pc:= ~YbS(dec_clock x)y j/\ eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ y=Yku(dec_clock x)u pc.
Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Yp2 head bs msg).
Definition YiHb:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->T x ->T y/\Yl y msg 32=Yl x msg 32.
Definition YiHc:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->T x -> (YbS(dec_clock x)y j \/ (exists pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in YiHa x y u j pc/\reached driver head Yz a/\ reached QG.entry_call start Yz a/\ eval a Yar=Some(ValWord(w2w op)) /\ ~Ye6 a op/\ evaluate(Yz,a)=(None,u) /\ Yj y=Yj u)) ->T y/\Yl y msg 32=Yl x msg 32.
End Driver.
Theorem YiHd input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiHc start head cut bs tx msg fence first Live ->YiHb start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Ym9 _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&byte&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(Yk6 _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(classic(Ye6 a byte))as[Test|No].
2:{ assert(Path:YiHa x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(YbN0(dec_clock x)y(proj1 Mi)Run)as[(mid&fin&Sel&Done&Fm&FinRun& ->)|(q&v&Q&E&Y)].
- exfalso;apply NC.
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as<-;fold a in E;rewrite Call in E;injection E as<-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns&hp&old&fresh&warm&H&Al&Hi&_&_&_&Msg&Bound&_).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl LiveX)as Entry.
destruct(YiHM input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)as((EndStack&Obs) &Ptr).
destruct(YH0 a u ev rec hp byte Test Fetch Mi Fr(YcS a ev rec Entry)Gap(proj1 Entry)H Hi Call)as(_&_&Keep).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yl;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
refine(YiHZ head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(YeG u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yl;rewrite Mem;exact Ptr.
- unfold Yl;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcQ2.
Module QcQ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1E QbFx QbFw QbEY QMI QAx QbCW QbDe QZ Qag QdX QmM QeY Qb1 QaF Qaa Qap Qlh QazD Qyf Qfp QQ Qbc Qac QJ QcKh QYn QaR QN QG Qkh Qaz Qbz QgP QVr QbEZ.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Import HostMemory.
Lemma YiHe {F}(s:state 64 F)ev rec a:YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n a+8<=scratchStart ->Yna ev rec a/\Yfq ev rec a/\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(YcS s ev rec L)as Low.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(A:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Small|intros i I;apply A;cbn in I;lia]|split].
- split;[intros i I;apply A;cbn in I;lia|].
intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact L|split;[|reflexivity]].
intros bank c B C;destruct(proj2(proj2(proj2(proj1 L))))as(base&h&cap&fp&top&B' &_&_&_&_&Fit&_).
rewrite B in B';injection B' as<-;left;lia.
Qed.
Lemma YiHf input ctxt s0 k s t ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(w2w op)) ->Yi1P op ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Y7 s bs tx msg fence first owns ->w2n(YE bs)+64<=w2n tx ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yl t ev 112=Yl s ev 112/\Yl t msg 32=Yl s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&Bs&_)End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(YcS s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Yhyh s ev rec Fr Gap Live)as(Class&Hand&Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply Yq;pose proof(w2n_lt hp);lia).
destruct(YiHe s ev rec key Fr Gap Live ltac:(lia))as(Ck&Hk&Lk).
change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(Y99 input ctxt s0 k s D Site)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
destruct Ar as[A|A].
+assert(C:YfI4(w2w op)=true/\Y1V(w2w op)=true).
{ change(YfI4(n2w(w2n op))=true/\Y1V(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YWI input ctxt s0 k s t ev rec _ D Site(proj2 C)Fetch M Fr Gap Live Call)|split].
*exact(YfSo input ctxt s0 k s t ev rec addr ws _ D Site(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfSo input ctxt s0 k s t ev rec key ws _ D Site(proj1 C)Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
+destruct(Yfa0 _ A)as(C&Pr).
split;[exact(YWI input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
*exact(YfZr input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfZr input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
- rewrite B64 in Fetch.
split;[exact(YWI input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call)|split].
+exact(YfM5 start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfM5 start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia)ltac:(right;lia)Lk Call).
- rewrite B92 in Fetch.
split;[exact(YfSw input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+exact(YfT0 input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+destruct(YM5 input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.QbEZ.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
apply(W key);[unfold YWy;lia|lia].
Qed.
End QcQ3.
Module QcQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcE QZ Qb1 QaF Qcm FrameIterationWork Qa3 QbS QaG Qbp QaP QQ QaH Qbu Qay Qb4 QJ Qab Qaj QiV Qi4 QcQ1 QaR QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcQ2 QcQ3 QcKh Qap Qah QbZ Qaz.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Yp2 head bs msg).
Definition YiHg(other:S->word 8->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->T x -> (YbS(dec_clock x)y j \/ (exists pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in YiHa x y u j pc/\reached driver head Yz a/\ reached QG.entry_call start Yz a/\ eval a Yar=Some(ValWord(w2w op)) /\ other a op/\ evaluate(Yz,a)=(None,u) /\ Yj y=Yj u)) ->T y/\Yl y msg 32=Yl x msg 32.
End Driver.
Definition YiHh {F}(a:state 64 F)(op:word 8):= ~Ye6 a op/\ ~Yi1P op.
Theorem YiHi input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n tx -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiHg start head cut bs tx msg fence first Live YiHh ->YiHb start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YiHd input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(classic(Yi1P byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl LiveX)as Entry.
destruct(YiHf input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry(Ya0 x a bs tx msg fence first eq_refl owns Rt)Bound Call)as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yl;rewrite Mem;exact Msg].
refine(YiHZ head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(YeG u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yl;rewrite Mem;exact Ptr.
- unfold Yl;rewrite Mem;exact Msg.
Qed.
End QcQ4.
Module QcQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgp Qhh QbJ Qj7 Qpd Qbu QiV QcQ0 Qim Qi4 Qa2 Qih.
Open Scope N_scope.
Local Opaque evaluate.
Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
  Definition child_address(t:S)ev child fresh:= (Yl t fresh 16=panSem.Word(n2w 2) /\Yl t child 112=Yl t fresh 40) \/exists cm,Yl t child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\ (Yl t cm 32=panSem.Word(ev+n2w 240)%w \/exists pm,Yl t ev 112=panSem.Word pm/\Yl t cm 32=Yl t pm 32).
Lemma YiHj(start a u:S)lower ev rec tail root stack:YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YYz start a a u ev rec tail lower ->Yl u ev 112=Yl a ev 112 ->Yl u msg 32=Yl a msg 32 -> (forall child fresh,YaC u child fresh((ev,rec)::tail) ->child_address u ev child fresh) ->Yo4 bs tx msg fence first a ->Yp2 head bs msg a ->Yp2 head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(Yra _ _ _ _ _ N))as Links.
assert(More:Yeu a u ev rec ->YiHQ head bs msg u((ev,rec)::tail)).
{ intro Obs;exact(YiHW head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out&Obs) &_)|(Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_)].
- pose proof(proj1 Out)as(E&R&_).
apply(YiHV head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(YqU a u ev rec _ _(proj2(proj2 C))Links Obs))).
- pose proof(YqU a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaC u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(YiHV head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm&Site&Gap& [Mask|(pm&Parent&Copy)])].
+apply YiHR;split;[right;now left|exact(More Obs)].
+apply YiHR;split;[left|exact(More Obs)].
exact(YiHP head u bs msg child cm ev(proj1(proj1(YaK _ _ _ N)))Site Mask Gap).
+exact(YiHT head bs msg u ev rec tail child fresh cm pm(More Obs)Site Parent Copy Gap).
Qed.
End Published.
End QcQ5.
Module QcQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QZ Qgp Qhh QbJ Qj7 Qpd Qbu QiV QcQ0 Qi4 Qa2 Qih.
Open Scope N_scope.
Local Opaque evaluate.
Import QbOl QbcD QU QjV Qaa QJ QcNm QaG QcQ5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiHk {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/exists pm,Yl a ev 112=panSem.Word pm/\Yl a pm 32=panSem.Word recipient).
Import QaR Qad Qap.
Lemma YiHl(head:S)bs tx msg fence first ev: (exists owns,Y7 head bs tx msg fence first owns) ->Qap.YH ev ->Yfyv ev(msg+n2w 32)%w.
Proof.
intros(owns&hp&old&fresh&warm&_&_&Max&_&_&_&Size&Room&_) (Floor&Limit&_).
change(w2n Yy)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.
Lemma YiHm(head a u:S)bs tx msg fence first ev rec tail root stack child fresh op:YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yeu a u ev rec ->Yl u ev 112=Yl a ev 112 ->Yl u msg 32=Yl a msg 32 ->Yo4 bs tx msg fence first a ->Yp2 head bs msg a ->YF u child ->YiBQ a u op ->(exists owns,Y7 a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active(en&mid&ch&cm&At&Run&Exit&Act&Link&Above&Args&Supply) (owns&Rt).
unfold YF in Act;rewrite Active in Act;injection Act as<-.
assert(Bound:forall pm,Yl a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(YiHR head bs msg a ev rec tail)(Targets ev rec tail C)))as[(q&key&Eq&_&Place&_)|Saved].
- rewrite Parent in Eq;injection Eq as<-;exact Place.
- destruct(Yuz a bs tx msg fence first ev rec tail C Old Saved)as(q&key&Eq&_&_&Place).
rewrite Parent in Eq;injection Eq as<-;exact Place. }
assert(Keep:forall z:S,Yeu a z ev rec ->forall pm,Yl a ev 112=panSem.Word pm -> (Yl a ev 112=panSem.Word msg ->Yl z msg 32=Yl a msg 32) ->Yl z pm 32=Yl a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(YgXZ _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YiHl a bs tx msg fence first ev(ex_intro _ owns Rt) (proj1(proj1(YaK _ _ _ N))))as Safe.
destruct(Supply ev rec(proj1 C)(proj1(proj2 C)))as(Watch&ParentSlot&Quiet&Paid).
assert(Actual:YiHk a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm&Parent&Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(YaK _ _ _ N)))as(_&Limit&_).
change(w2n ev+280<=2965299200)in Limit.
rewrite Eq in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Quiet Q)as(Preserved&pm&Parent&sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right].
exists pm;split;[exact Parent|].
rewrite<-(Keep en Watch pm Parent(fun _=>eq_trans(eq_sym(Preserved bs tx msg fence first owns Rt))Root));exact Inherited. }
destruct Actual as(sender&recipient&Caller&To&Kind).
pose proof(proj2(Args sender recipient Caller To))as Field.
right;exists cm;refine(conj Link(conj Above _)).
destruct Kind as[->|(pm&Parent&Same)];[now left|right].
exists pm;split;[exact(eq_trans Ptr Parent)|].
symmetry;rewrite Field,<-Same.
exact(Keep u Obs pm Parent(fun _=>Root)).
Qed.
  Lemma YiHn(head start a u:S)bs tx msg fence first lower ev rec tail root stack op:YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YYz start a a u ev rec tail lower/\YiBR a u op ->Yl u ev 112=Yl a ev 112 ->Yl u msg 32=Yl a msg 32 -> (exists owns,Y7 a bs tx msg fence first owns) ->Yo4 bs tx msg fence first a ->Yp2 head bs msg a ->Yp2 head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(YiHj head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New&_)];auto.
- intros child fresh Next.
destruct Cases as[((Ex&Obs) &_)|(New&Kind)].
+destruct Next as(A&B&Ch).
destruct(proj1 Ex)as(Act&Cur&_).
unfold YF in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(YqU a u ev rec _ _(proj2(proj2 C)) (proj1(Yra _ _ _ _ _ N))Obs)as Old.
pose proof(YmQ _ _ _ _ Old _ Ch)as E.
apply(f_equal(@List.length _))in E;cbn in E;lia.
+specialize(Kind fresh(proj1(proj2 Next))).
destruct(classic(Yl u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(YiHm head a u bs tx msg fence first ev rec tail root stack child fresh op C N(proj1 New)Ptr Root Keys Targets(proj1 Next) (proj2(proj2 Kind)NC)Address). }
destruct(proj1 Kind Tag)as(_&ch&cr&m&key&Act&Cur&_&Link&Slot&_).
destruct Next as(A&B&_);unfold YF in Act.
rewrite A in Act;injection Act as<-.
rewrite B in Cur;injection Cur as<-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QcQ6.
Module QcQ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfY QZ Ql5 Qaw QmM QeY Qb1 Qan QaF Qaa Qap QbD Qnd Qmq QQ Qnf Qmb QdT Qhq Qac QJ QcKi QYn QaR QN QG Qku Qmc Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHo input ctxt s0 k a u v ev rec bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yar=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->YZ a ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a bs tx msg fence first owns ->w2n YG<=w2n bs ->YdX a u ev rec/\Yl u ev 112=Yl a ev 112/\Yl u msg 32=Yl a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_)S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YcS a ev rec L)as Lo.
pose proof(YVU start a M(Yaa guestAst _ s0 D)Site)as ReadyK.
split;[exact(proj1(Yi1T input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(YgEV input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)as(_&_&Keep).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yhyh a ev rec Fr Gap L)as(C&H&P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in*.
assert(O:w2n x=w2n ev+112)by(unfold x;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(YfWx input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Ywc a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(YfOc input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfOc input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfOK input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+exact(YfUS input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(YfMQ a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(YfNw input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold Ymy;cbn[YT7 List.In]in I;lia.
- destruct(Ye2p a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfNY a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+exact(YfNO a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcQ7.
Module QcQ8.
Import QcQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY QbZ QZ Qaw QmM Qb1 Qan QaF FrameIterationWork Qa3 Qap QbS QaG QbD Qah Qcj QQ QaH Qbu Qai Qcc QJ Qab Qaj QcQ4 QcQ7 Qi4 QcQ1 QY QaR QN QG Qaz Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiHp input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop) (before after:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start cut ->YB QG.entry_call start cut -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) -> (forall x a u ev rec op owns,Live x ->Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->before a op ->~after a op ->evaluate(Yz,a)=(None,u) ->YZ a ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a bs tx msg fence first owns ->YdX a u ev rec/\Yl u ev 112=Yl a ev 112/\Yl u msg 32=Yl a msg 32) ->YiHg start head cut bs tx msg fence first Live after ->YiHg start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl LiveX)as Entry.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:YZ a)by exact(Yme start x Yce cut M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap(Ya0 x a bs tx msg fence first eq_refl owns Rt))as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yl;rewrite Mem;exact Msg].
refine(YiHZ head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(YeG u y ev rec(f_equal(@Yx _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yl;rewrite Mem;exact Ptr.
- unfold Yl;rewrite Mem;exact Msg.
Qed.
Definition YiHq {F}(a:state 64 F)(op:word 8):=YiHh a op/\ ~Ynd a(w2n op).
Theorem YiHr input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->w2n(YE bs)+64<=w2n tx ->w2n YG<=w2n bs -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiHg start head cut bs tx msg fence first Live YiHq ->YiHb start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(YiHi input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(YiHp input ctxt s0 k head cut bs tx msg fence first Live YiHh YiHq D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YiHo input ctxt s0 k a u(w2n op)ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QcQ8.
Module QcQ9.
Import QcQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QeJ Qf3 Qan FrameIterationWork QbS QaG QaH Qai QJ Qmg Qo1 QcQ4 QcQ8 QaR QN QG Qaz Qku.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiHs {F}(a:state 64 F)(op:word 8):=YiHh a op/\ List.In(w2n op)Yf2.
Lemma YiHt {F}(a:state 64 F)(op:word 8):YiHq a op -> (List.In(w2n op)YgBV ->YeD a/\forall ev,YF a ev ->YMF(memory a)ev=true) ->YiHs a op.
Proof.
intros(Prev&No)Ranges;split;[exact Prev|].
destruct Prev as(P&Other).
assert(N:~Ylf op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(YgBh a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgBV in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Theorem YiHu input ctxt s0 k head lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YE bs)+64<=w2n tx ->w2n YG<=w2n bs -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YkT head lower Live ->YiHg start head(lower+1)bs tx msg fence first(payment_history Live head)YiHs ->YiHb start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(YiHr input ctxt s0 k head(lower+1)bs tx msg fence first(payment_history Live head)D At U P Bound Low(fun x H=>Heap x(proj1 H))_).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _(conj Call End))))).
apply(YiHt a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YHX start a x(evaluate_decls_functions _ guestAst s0 D)Site eq_refl(Meter x Past On ltac:(lia) (proj2 Lx)a byte eq_refl Here Fetch(or_introl Range))).
Qed.
End QcQ9.
Module QcQA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSb Qq7 Qgd BBCopy QcE QZ Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QbD QaI QTa Qcj Qbp QaP QaH QkJ Qai Qay QJ QdL QcPY QN QDh QG Qao QmT Qfw QkK QqQ QpS Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHv input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=244 \/w2n op=250) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Core)head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(Yi7L _ _(Yi8h _ _(YiBt _ _(YiBv _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(YiG6 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End QcQA.
Module QcQB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgd BBCopy Qab QcE QZ Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QbD Qah Qbp QaP QQ QbF QaH QkJ Qac Qai Qay QJ QY QN QDh QG Qao Qar.
Import QcOh QcOj Qhx Qzi Q8j QcOn QcOo QcOr Qj7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHw input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiDx input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(YiE0 input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
intros(_&h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yl e ev 112=Yl a ev 112)by(unfold Yl;now rewrite Mem).
rewrite Ptr.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiBN a u anchor ->Yu0 w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiBM anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Start:YiDu true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiE7 true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiEA true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(YiEE true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QcQB.
Module QcQC.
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
Import QgA QZ QT QhH QBS QeY Qb1 Qan QaF Qaa Qap QaG QbD Qah Qzs Qyf Qs4 QcKR QQ QbF Qac QJ QP3 QQz QY QN QG Qaz Qbz QcKQ Qab QoX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiHx input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->Yxx lower s ev rec -> (forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi0M s h ev rec lower watch) ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Low Below Memory Extra.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
pose proof(Yi0X input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
destruct(YYo s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YhzS Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:Yi0H s ev rec watch h).
{ split;[exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
destruct(Yi0N s h z ev rec kb bs lower r watch(or_intror Below)ltac:(lia)ltac:(lia) (Extra h At E)Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)Live Body Flow ltac:(lia))as(((Stack&Obs) &Bz) &Slot).
exact(Y1d z ev rec _ _ Below Stack Slot).
Qed.
Theorem YiHy input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->Yxx lower s ev rec ->Yi0Z lower s ev rec msg ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Sponge Memory Cells.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhzI s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(Yi0a input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp&_&_&_&_&_&_&_&_&_&Size&First&_).
refine(YiHx input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(YcS s ev rec St)|].
exact(conj Gap(conj(proj1 St)L)).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdJ QcKJ Qey Qmi Qau.
Theorem YiHz input ctxt s0 k(s t:S)ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yxx lower s ev rec ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeY s p base len ->forall watch,YD base len watch ->Yi0Y lower s ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L(X&Rt&All)Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own&Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(YiHx input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory(Yi0b input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(YcS s ev rec St)|exact(conj Gap(conj(proj1 St)L))].
- unfold YD in Cell;lia.
- destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YD in Cell;lia.
Qed.
End QcQC.
Module Qpn.
Import Qia QcKZ Qk4 QcKo QcLN Qey QcLQ Q5b QgQ Qcp QcLd QcP8 QcPS QcPU QcPa QP3 QcPd QcPc QcPZ QcPY QkK Qq7 QQz QcPg QcLP QbZ Qac QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QdN Qgd Qd2 BBCopy QcE QZ QcPh Qaw Qb1 QaF FrameIterationWork Qa3 Q4O QbS QbJ QaG Qah Qcj Qj7 Qbp QaP QQ QaH Qbu Qhb Qai Qcc Qay Qaf Qaq QJ Qab QcPq Qmg QiV QcKd Qor Qo1 QpJ QdL QpV QjV QcQ4 QcQ0 QcQ2 Qim Qi4 QcQ1 QcQ6 QcQ9 QY QN QG Qao Qp3 Qar.
Import QcQA QcPR Qgs QcQB Qhx QP3 QcPg Qdv QaJ QaE Qan QcLK QcL4 Qdl QcL2 QcKW QcQC QoX QcKl QcNy QcNp QgA QhV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiI0(head x y:S)bs msg:Yj y=Yj x ->Yp2 head bs msg x ->Yp2 head bs msg y.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(Yhj y x _ _ _(eq_sym Mem)Ch)as Sp.
specialize(Keep ev rec tail(conj A(conj B Sp))).
unfold YiHQ,YiHO,YtC,Yl;now rewrite Mem.
Qed.
Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiI1 rp rs rn ro ra rl rg:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->Yp2 head bs msg x -> (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in YiHa x y u j pc ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->YiHs a op ->evaluate(Yz,a)=(None,u) ->forall ev rec tail,YaC x ev rec tail -> (w2n op=85 ->Yi3I a bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail)) /\ (Ycx a bs tx msg fence first((ev,rec)::tail) ->Yi0n a msg((ev,rec)::tail)))).
End Duties.
Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yak a bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ Ym3 bs pl rows n bo arr tx log builder msg fence first a/\ YkS a/\Yav a/\YbC a log.
Theorem YiI2 input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Ynp start(cut+1) ->Yqx start(cut+1) ->YA0 start(cut+1) ->YAe start(cut+1) ->YiCM start(cut+1) ->payment_rejected start(cut+1) ->YkT head cut Live -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut+1<=clock x ->Live x ->forall a,Yj a=Yj x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yjv head msg owns) ->YiI1 start head(cut+1)bs tx msg fence first(payment_history Live head)rp rs rn ro ra rl rg ->Yi1o start head(cut+1)bs rp rs rn ro ra tx rl rg msg fence first(fun x=>payment_history Live head x/\Yo4 bs tx msg fence first x/\Yp2 head bs msg x) ->Yi3k start head(cut+1)bs tx msg fence first Live(fun x=>Yo4 bs tx msg fence first x/\Yp2 head bs msg x) ->YiHg start head(cut+1)bs tx msg fence first(payment_history(packet_live Live start bs tx msg fence first)head)YiHs.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps x y j Past On Run Next((Hx&Full&Stack&Own&Order) &Hpx) ((Hy&_) &Hpy)Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(Yi3h Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(Yi3h Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc&u&b&Path&Here&Site&Fetch&WriterTest&Body&Frame)].
{ destruct(YiGR input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)as(child&rec&parent&prev&rest&Chain&Active&Cur&Obs&Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))].
exact(YiHY head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur Obs Ptr(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))Keys Targets). }
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof Path as(NC&Pc&End).
pose proof WriterTest as((No&_) &Writer).
pose proof(YBk(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:YZ a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec(or_introl eq_refl))as Packet.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeG x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in*;lia).
destruct(RootAt x Past On TimeX(proj1 Lx)a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x(proj1 Lx))as(owns&RuntimeAtX&RootQuery).
assert(Watch:YQQ a(w2n b) ->qbb a ev rec u/\(~List.In(w2n b)Yoi ->Yl u ev 112=Yl a ev 112)).
{ intro Light;exact(YiH7 input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:YQQ a(w2n b) \/(~YQQ a(w2n b) /\List.In(w2n b)Ypd)).
{ destruct(classic(YQQ a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)Ypd))as[I|Not];[exact I|].
destruct(YiGx a _ Writer Heavy Not)as(Range&Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(YHX start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror Range)))). }
assert(Fields:Yl u ev 112=Yl x ev 112/\Yl u msg 32=Yl x msg 32).
{ destruct(classic(List.In(w2n b)Yoi))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
assert(Fa:eval a Yar=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(YiGQ input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer&Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec(w2n b)60)as[CopyOp|OtherCopy].
{ assert(Copy:YeD a).
{ exact(proj1(YHX start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_introl CopyOp))))). }
assert(Fa:eval a Yar=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(YiCI input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec(w2n b)84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a Yar=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(Ygt start x bs tx msg fence first Full Stack Own)as(Resv&_).
assert(Ra:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg&Rt&All).
exists reg;split;[exact(Ya0 x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX(conj Lx(conj Keys Targets))a u eq_refl Site Fa Body ltac:(rewrite End in Cut;exact Cut)ev rec tail Chain Ra)as(Cache&_).
pose proof ActWarm as(e&r&aa&ak&_&_&_&Link).
pose proof(proj1(proj1 Link))as Event;unfold YF in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as<-.
destruct(Yi3R input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak D Site(proj2 Link)Cache)as(Head&CacheGap).
exact(Yi1h input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut)Head CacheGap). }
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(YuM head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuQ head bs msg x ev rec tail Targets Chain Missing). }
pose proof(Yoz bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWT x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof(Yi2 input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec(w2n b)85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yar=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2u input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(Yfh bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi3L input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(Yfh bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(YiHy input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first D Site Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm FloorR Cells(Yi0g input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;rewrite End in Cut;exact Cut) (Yi2k input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (Yi2t start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(YiGL input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(YiGH input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(YiGA input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(YiG5 msg 32 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(Ya0 x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(YiFv input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:YhzG a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:YiFs a(w2n b)ev lower msg).
{ refine(YiFw input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(Yfh bs tx msg fence first x a ev eq_refl Target)Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:YiGM a(w2n b)ev rec msg).
{ intros h AtH En.
exact(YiFz input ctxt s0 k lower a u h(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut)ValueCall(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(Yfh bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(YiFu input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(Yfh bs tx msg fence first x a ev eq_refl Target)Root(YiGD input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiGJ input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiGN input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec(w2n b)255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yar=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:Yi4H a ev msg).
{ destruct Fields255 as(rt&stk&rest&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&c&d&Bal&_).
exact(Yi3X x a ev msg rec eq_refl Packet(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(Yi4I input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut)CallLayout Links(Yfh bs tx msg fence first x a ev eq_refl Target)Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold YQQ,Ypd in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(YiEn input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena bs rp rs rn ro ra tx rl rg msg fence first ActWarm(proj1(proj2(proj2 CallLayout))) (Yfh bs tx msg fence first x a ev eq_refl Target)Links Jname FloorR). }
exact(YiC1 input ctxt s0 k lower a u ev rec(w2n b)bs rp rs rn ro ra tx rl rg msg fence first D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a Yar=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(YhzU input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first(msg+n2w 32)%w D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap(or_intror eq_refl)). }
destruct Classify as[Light|(_&LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(YiHv input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+exact(YiFv input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112(or_introl(conj eq_refl eq_refl))).
+refine(YiHw input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold Ypd in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:YeD a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(YHX start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(Yi3V start a u ev rec l(w2n b)bs tx msg fence first owns M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Buf Arena Copy Body(Ya0 x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer&Field).
exact(conj Pointer(Field(Yi3W x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr&Msg).
split;[|unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact Msg].
apply(YiI0 head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->Yp2 head bs msg u).
{ intros((Out&Obs) &_).
refine(YiHZ head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold YF in Ap,E;rewrite E in Ap;injection Ap as<-.
rewrite Cur in Cr;injection Cr as<-;pose proof(proj1 Out)as(Et&Rt&_).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy&I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(YiFe a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec Entry Buf Fr Gap). }
refine(YiHn head start a u bs tx msg fence first lower ev rec tail root stack(w2n b) (conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Nest _ Ptr Msg _(Yi1F x a bs tx msg fence first eq_refl Keys)(YiI0 head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns(Ya0 x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\YeD(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YQQ;do 7 right;left;exact(conj(eq_sym Q)C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg59(w2n fp)(globals(Ybp(YaZ(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybp(YaZ(dec_clock x))pc)p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start s p lower M(Yaa _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg5G _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End Qpn.
Module QpP.
Import QcKZ QbFc Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhe QbZ QcE Qvo QaF Qa3 QbJ Qbp QaP QaH QJ Qab Qd3 QiV QgQ Qo1 QcKo QcLL Qpn QcQ2 Qi4 QcLK Qey QY QaJ QG Qcr.
Open Scope N_scope.
Import ListNotations.
Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N) (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).
  Definition YiI3(a:state 64 F)frames(byte:N) := (exists ws item,YbY a bs ws item/\sourceBase<=w2n ws/\Ycm a ws bs/\ (byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner/\ YbN a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/ ((byte=84 ->Yj1 a bs pl rows n bo arr tx log builder msg fence first/\Yi1m a frames) /\ (byte=85 ->Yi3I a bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first frames) /\ (Ycx a bs tx msg fence first frames ->Yi0n a msg frames))).
Definition YiI4:=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->live_history Live head x ->Yo4 bs tx msg fence first x ->Yp2 head bs msg x ->forall a u byte,Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w byte)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaC x ev rec tail -> ((byte=84/\Ycx a bs tx msg fence first((ev,rec)::tail)) \/ (byte=85/\exists y j pc,YiHa x y u j pc/\Yb4 start x/\ live_history Live head x/\Yam Yap y=true/\Live y)) ->YiI3 a((ev,rec)::tail)byte.
Lemma YiI5:reached QG.entry_call start driver head ->w2n bs<=w2n log -> (forall x,Live x ->Yak x bs pl rows n bo arr tx log builder msg fence first) ->YiI4 ->Yi1o start head lower bs pl rows n bo arr tx log builder msg fence first(fun x=>payment_history Live head x/\Yo4 bs tx msg fence first x/\Yp2 head bs msg x) /\ YiI1 start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time((L&H) &Keys&Targets)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain(or_introl(conj eq_refl R)))as[(ws&item&W&B&P&_)|(Read&_)].
+refine(Yi3P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(Ya0 x a bs tx msg fence first Eq _(Tables x L)).
+exact(Read eq_refl).
- intros x y j Past On Run Next(L&H) (Ly&_)Cut Work Bank Keys Targets pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a Yar=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_&_&End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia)L H Keys Targets a u 85 eq_refl(QY.reached_trans _ _ _ _ _ _ At Here)Fa Body Bound ev rec tail Chain(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws&item&W&B&P&Rows)|(_&Store)].
+destruct(Rows eq_refl)as(floor&kb&address&lo&inner&OK&Facts).
split;[exact(Yi3O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(write_guard a bs tx msg fence first((ev,rec)::tail))W B P Gap Facts OK)|].
intros ReservedAt w q(hp&_&_&_&_&Cache)p r I base len Rel d size Seg _.
pose proof(proj2(Yi3P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(Ya0 x a bs tx msg fence first eq_refl _(Tables x L))ReservedAt))as Apart.
exact(Apart hp w q(cache_transfer a(Yj a)hp w q eq_refl eq_refl eq_refl Cache)base len d size(ex_intro _ p(ex_intro _ r(conj I Rel)))Seg).
+exact(Store eq_refl).
Qed.
End Storage.
End QpP.
Module QcQD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu Qbld QbZ QZ QdM Qmj QbJ QtB Qbu Qhb QCW Qab Qaj QcKu Q5b Qm4 Qk4 QIa QaR QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiI6(s t:S)ev rec tail l bs tx msg fence first hp more:YaC s ev rec tail ->YPU s more ->Y7 t bs tx msg fence first more ->xinv ev rec tail l t ->Ygtr s t bs tx msg fence first ev hp ->exists X,Y7 t bs tx msg fence first X/\ (forall b len,more b len ->X b len) /\ forall h d c,Yl t ev 88=panSem.Word h ->Yl t h 0=panSem.Word d ->Yl t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d(8*c).
Proof.
intros C Old Rt(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_& (q&data&n&cap&Slot& (Data&_&Cap) &_&_&_&_&Room&_) &_) &_) &_) (_&Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A&D&K)|(_&_&fresh&Post&Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+exact(Yi6 t bs tx msg fence first more fresh Rt Post).
+split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.
Theorem YiI7(s t:S)ev rec tail l root stack bs tx msg fence first hp:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->YtB s msg ->Ytn s bs tx msg fence first ->Yu7 s ->Yfz s t bs tx msg fence first ->Ygtr s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->YtB t msg/\Ytn t bs tx msg fence first/\Yu7 t.
Proof.
intros C N(_& (_&Tl&_) &_)Ptr Floor(owns&R&Old)Order Move Headers(Xt& (del&Dt&DC) &Obs).
pose proof Headers as(Del&Log).
pose proof R as(h&_&_&_&H&_&_&_&_&_&MF&FH&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Back:forall b len,YcF t ev b len ->YcF s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(Yi2D s t ev rec tail root stack(Yi2C msg)C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+exact(Floor ev rec tail C ev rec(or_introl eq_refl)b len A).
+unfold Yi2C;lia.
- split.
+destruct(Move owns R)as(more&Rt&Sub).
assert(P:YPU s more).
{ intros e c rest K p r I b len Item;exact(Sub b len(Old e c rest K p r I b len Item)). }
destruct(YiI6 s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)as(X&RX&InX&Vec).
exists(fun b len=>X b len \/del b len);split.
*exact(Yi6 t bs tx msg fence first X del RX Dt).
*refine(Yi2D s t ev rec tail root stack(fun b len=>X b len \/del b len)C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len[D|(q&c&S0&Data&Cap&Small&Low& ->)].
++right;exact(proj1(DC ev rec(or_introl eq_refl)b len D)).
++left;exact(Vec q b c S0 Data Cap Small Low).
+refine(Yi2A s t ev rec tail root stack C N Tl Order St Obs _ _).
*intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0&D0&C0)|(_&Size&_)];[exact(Big q d A0 D0 C0)|lia].
*intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n(Old ev rec tail C p r(or_intror I)a n W));lia.
Qed.
Theorem YiI8(start x a u y:S)root stack ev rec tail l bs tx msg fence first hp:Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x ->xinv ev rec tail l a ->Yn a hp ->Yfz a u bs tx msg fence first ->Ygtr a u bs tx msg fence first ev hp ->rj_inv a ev rec tail l bs tx msg fence first u ->Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:YaC a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yhj x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
destruct(YiI7 a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr(YzZ x a msg Begin Floor)(YDa x a bs tx msg fence first Begin Own) (YEJ x a Begin Order)Move Headers J)as(New&Owned&Ord).
destruct J as(Xu&_&Obs).
split.
- refine(Yi3g start x y ev rec tail l Full Chain Time _(YfR u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yj y)p=memory(Yj x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(YzZ u y msg End New)(conj(YDa u y bs tx msg fence first End Owned) (YEJ u y End Ord))).
Qed.
End QcQD.
Module QcQE.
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
Import QiD QbYg QbYj QbZR Qbli QAC QbYV QbYU QbZQ QblR Qblf Qblh QbYi QbiV QbiX Qdl QbZ QI8 Qbid Qh0 QZ QT Qag Qcu Qan QaF Qaa QfB QaG Qah QcLU QaE QQ Qba Qbu Qac Qai Qaq QJ QaU Qab Qm4 QY Qnc QN Qc5 SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiI9 input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykl s bs tx msg fence first ev ->Yi25 s ev ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s hp ->Ygtu s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygte input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables&Cov&_).
destruct(Cov hp Hp)as(cursor&Ptr&Grow&_).
assert(Big:Yl s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab&keys&nodes&ord&oc&size&stride&_&_&_& (q&data&count&cap&S& (V0&V8&V16) &_) &_).
rewrite Slot in S;injection S as<-;exact(Ample l data Slot V0). }
destruct(Ygtw input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Log Big(fun owns Rt=>Ya0 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))) (proj1(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))Ptr Call)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above&Rest)];[now left|right;split;[lia|exact Rest]].
Qed.
Theorem YiIA input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykl s bs tx msg fence first ev ->Yi25 s ev ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s hp ->Ygtz s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YDo h x site args At Here)as Path.
pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(hp=top)by(unfold Yn in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YgPu s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YgQO s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgQX s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base&len&Seg&Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(Y15 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YgQQ input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_&_&Keep).
split;[|split].
- destruct Packet as(tab&keys&nodes&ord&max&size&stride&Pub&_).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d&keys&nodes&ord&c&S0&K&N&O&C&Rest).
destruct Packet as(tab&ok&on&oo&oc&size&stride&Pub&_& (_&_&_&_&Roof) &_).
assert(Sz:Yl z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yl z tab i=Yl s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(YiI9 input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
Theorem YiIB input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in Ykl s bs tx msg fence first ev ->Yi25 s ev ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yn s cursor ->Ygtz s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yji u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygte input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3l input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(cursor=hp)by(unfold Yn in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(Ygu3 s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YgSs h x site args(fun u=>Ygtu s u ev l hp bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Ygtv s u w ev l hp bs tx msg fence first Pre _ _).
+unfold YgPw,Yl;rewrite(f_equal fst Data:memory w=memory u);auto.
+intros owns Rt;refine(Yji u w bs tx msg fence first owns Rt Dm By _ _).
*intros name _;now rewrite(f_equal snd Data:globals w=globals u).
*intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YKM input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YGY s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub&Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(YiI9 input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ A)C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End QcQE.
Module QcQF.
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
Import QiD Qbld Qblm Qblp Qblh Qdl QI8 Qb2 QeY QdM QaF QbJ QbD Qah QcLU QaE QtB Qgv Qpf QQ Qbu Qac Qai QJ Qm4 QcQE Qey QN Qc5 QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiIC input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Yu7 s ->Ygtr s t bs tx msg fence first ev hp/\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(Yi3o input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Log Buf(proj1(Yi27 s ev rec tail l O Chain X))t Run)). }
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof X as(Live& (Packet&_) &_&Slot).
refine(Ygu1 s ev l hp bs tx msg fence first t Slot _).
refine(YguA s ev rec l hp bs tx msg fence first Yz s t lower Ms(proj1 Live) (reached_root _ _)Fetch Fr Gap(YcS s ev rec Live)Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++ [strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Ygu7 input ctxt s0 k Yz s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(YiIA input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(YiIB input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End QcQF.
Module QcQG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qoa QuE QbTA QbSI Qmi QZ Qgp Qhh Qmj Qaa QfB QbJ QaG Qbu QBh Qct QcKu Qm4 Qk4 QIa QaR QN Qa2 Qih Qae Qs7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Definition pop_origin(u t:S)parent(hp:word 64):Prop:= (forall b len,YeY t parent b len ->YeY u parent b len \/w2n hp<=w2n b) /\ exists l,Yl u parent 88=panSem.Word l/\Yl t parent 88=panSem.Word l/\ forall top,Yn t top ->YgDA u t l(w2n hp)top.
  Definition YiID(s t:S)ev bs tx msg fence first:=forall owns,Y7 s bs tx msg fence first owns ->YPU s owns ->exists more,Y7 t bs tx msg fence first more/\ (forall b len,owns b len ->more b len) /\ (forall b len,YcF t ev b len ->~YcF s ev b len ->more b len).
Lemma YiIE(s t:S)child top ev rec tail root stack bs tx msg fence first hp stop:YaC s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->YvQ s child top((ev,rec)::tail) ->YtB s msg ->Ytn s bs tx msg fence first ->Yu7 s ->Yn s hp ->Yn t stop ->Ya9 t ev rec ->Yeu s t ev rec ->pop_origin s t ev hp ->YiID s t ev bs tx msg fence first ->YtB t msg/\Ytn t bs tx msg fence first/\Yu7 t.
Proof.
intros Current Nested(_&All&_)Floor(owns&Reg&Seg)Old Ptr Stop(Et&Ct&_)Obs Origin Move.
destruct(Move owns Reg Seg)as(more&New&Sub&Add).
destruct Reg as(h&_&_&_&H&_&_&_&_&_&Room&Limit&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Advance:forall b len,YcF t ev b len ->YcF s ev b len \/w2n hp<=w2n b).
{ destruct Origin as(Del&v&Pre&Post&Vec).
intros b len[I|(l&cap&Slot&Data&Size&Small&Low&Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Stop b cap Data Size Small)as[(D&C)|(Above&_)];[|now right].
left;right;exists v,cap;auto 8. }
destruct Origin as(_&l&Slot&End&Vec).
destruct(Old child top _ Current)as(_& (Big&Prior&Before) &_).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest&Eq);injection Eq as<- <- <-;exact Rest. }
assert(Full:YzI s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YqU s t ev rec _ _ C(proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(High:Yp3 s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Only:forall e q rest,YaC t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YF in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcF t p b len ->YcF s p b len).
{ intros p r I;destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y54 s t ev p r High Fr Above(Full p r I)). }
split.
- intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
+injection Pair as<- <-;destruct(Advance b len Item)as[A|Fresh];[|lia].
exact(Floor child top _ Current ev rec(or_intror(or_introl eq_refl))b len A).
+exact(Floor child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item)).
- split.
+exists more;split;[exact New|].
intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
*injection Pair as<- <-;destruct(classic(YcF s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec(or_intror(or_introl eq_refl))b len A)).
-- exact(Add b len Item Fresh).
*exact(Sub b len(Seg child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item))).
+intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
*intros v d V D Cap;rewrite End in V;injection V as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d Slot D0 C0)|lia].
*split.
-- refine(Yi28 s t tail Prior _ Back).
intros p r I;destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi29 s t ev p r High Fr Above(Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r(or_intror(or_intror I))a n Back));lia.
Qed.
End Cleanup.
End QcQG.
Module QcQH.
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
Import Qbxv QbZ Qbxu Qbxl QbOt QZ QU Qmt Qaa Qap QfB QrX QUO QQ QY5 QcQG Qey Qmi QN QbAX Qae QwM Qmj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiIF {F}(x y:state 64 F)ev:=Yl y ev 136=Yl x ev 136/\Yl y ev 88=Yl x ev 88/\ (forall tab,Yl y ev 136=panSem.Word tab ->forall i,i<=80 ->Yl y tab i=Yl x tab i) /\ (forall l,Yl y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yl y l i=Yl x l i).
Lemma YiIG {F}(x y:state 64 F)ev rec:YcG x ev rec -> (forall q,YeP x ev q ->memory y q=memory x q) ->YiIF x y ev.
Proof.
intros(tab&k&n&o&c&z&w&Pub&_& (_&_&_&_&Top) &_)Keep.
assert(D:Yl y ev 136=Yl x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:Yl y ev 88=Yl x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as<-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.
Lemma YiIH {F}(x y:state 64 F)ev:YiIF x y ev ->forall b len,YeY y ev b len ->YeY x ev b len.
Proof.
intros(Pub&_&Copy&_)b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite(Copy d S0)in K,N,O,C by lia.
exists d,k,n,o,c;rewrite<-Pub;auto 8.
Qed.
Lemma YiII {F}(x y:state 64 F)ev:YiIF x y ev -> (forall b len,YcF y ev b len ->YcF x ev b len) /\ forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_&Slot&_&Copy).
assert(Log:forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite<-Slot,<-(Copy v S0 0),<-(Copy v S0 16)by auto;auto. }
split;[|exact Log].
intros b len[I|(v&c&S0&D&Size&More)].
- left;exact(YiIH x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
Lemma YiIJ(s u z t:T)ev rec(hp h endhp:word 64)bs tx msg fence first:YH ev ->YcG u ev rec ->YcG t ev rec ->YiIF s u ev ->YiIF z t ev ->Yn z endhp ->w2n hp<=w2n h -> (forall top,Yn t top ->w2n endhp<=w2n top) ->YhHR u z ev h ->YhHi u z bs tx msg fence first ev ->Ycb z t bs tx msg fence first ->pop_origin s t ev hp/\YhHi s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow(Del&v&Open&Close&Vec)Add Pass.
destruct(YiII s u ev Prefix)as(Past&Pre).
destruct(YiII z t ev Suffix)as(Back&Post).
split.
- split.
+intros b len D.
destruct(Del b len(YiIH z t ev Suffix b len D))as[Old|New].
*left;exact(YiIH s u ev Prefix b len Old).
*right;lia.
+destruct Before as(_&_&_&_&_&_&_&_&_&_& (p&d&n&c&P& (D&_&C) &_) &_).
destruct After as(_&_&_&_&_&_&_&_&_&_& (q&e&m&k&Q& (E&_&K) &_) &_).
rewrite Open in P;injection P as<-.
pose proof(proj1(Post q e k Q E K))as H;rewrite Close in H;injection H as<-.
exists v;split;[exact(proj1(Pre v d c Open D C))|split;[exact Q|]].
intros top Ptr b cap Data Size Small.
destruct(Post v b cap Q Data Size)as(_&B&L).
destruct(Vec endhp Stop b cap B L Small)as[(D0&C0)|(A&Z&Min&Extra)].
*left;exact(proj2(Pre v b cap Open D0 C0)).
*right;specialize(Grow top Ptr);split;[lia|split;[lia|split;[exact Min|]]].
destruct Extra as[Big|One];[now left|right;exact(proj2(proj2(Pre v d 1 Open D One)))].
- intros b len A Min.
destruct(YhHj u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+left;exact(Past b len Old).
+now right.
Qed.
Lemma YiIK(s t:T)ev rec hp bs tx msg fence first:YH ev ->YcG t ev rec ->YiIF s t ev ->pop_origin s t ev hp/\YhHi s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(YiII s t ev Same)as(Back&Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(YiIH s t ev Same b len A)|].
destruct Packet as(_&_&_&_&_&_&_&_&_&_& (q&d&n&c&P& (D&_&C) &_) &_).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.
Theorem YiIL(s u z t:T)child parent previous bs pl rows n bo arr tx log builder msg fence first frames(hp:word 64):Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcG u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(Ydt,u)=(None,z) ->YcG t parent previous ->YiIF s u parent ->YiIF z t parent -> (forall h,Yn u h ->w2n hp<=w2n h) -> (forall endhp top,Yn z endhp ->Yn t top ->w2n endhp<=w2n top) ->Ycb z t bs tx msg fence first ->pop_origin s t parent hp/\YhHi s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf74 u z h M Ptr Al Limit Run)as(top&P&A&Span).
exact(YiIJ s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix P(Low h Ptr) (fun last=>Grow top last P) (YhHh u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run) (YhHk u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor Run)Pass).
Qed.
End QcQH.
Module QcQI.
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
Import Qlu Qbxv QbZ QI8 QbjJ QZ QU Qmt Qmj Qap QfB QbJ QrX QUO QQ Qk4 QcQG QcQH QIa Qey QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiIM(s u:T)child top parent prev rest bs tx msg fence first:YaC s child top((parent,prev)::rest) ->YtB s msg ->Ytn s bs tx msg fence first ->YH parent ->YcG u parent prev ->YiIF s u parent ->Yfz s u bs tx msg fence first ->Ycx u bs tx msg fence first[(parent,prev)] /\ Ykl u bs tx msg fence first parent.
Proof.
intros C Floor(owns&R&Seg)Fr Full Same Pass.
destruct(Pass owns R)as(more&Ru&Sub).
destruct(YiII s u parent Same)as(Back&_).
assert(Both:forall b len,YcF u parent b len ->more b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:YcF u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists more;auto].
Qed.
Theorem YiIN(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaC s child top((parent,prev)::rest) ->YtB s msg ->Ytn s bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->YcG u parent prev ->YcG t parent prev ->mapped u ->Ya u(strlit "child")child ->YeN u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydt,u)=(None,z) ->YiIF s u parent ->YiIF z t parent -> (forall hp h,Yn s hp ->Yn u h ->w2n hp<=w2n h) -> (forall endhp stop,Yn z endhp ->Yn t stop ->w2n endhp<=w2n stop) ->Yfz s u bs tx msg fence first ->Ycb z t bs tx msg fence first ->Yfz s t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl z msg i=Yl u msg i) /\ (forall hp,Yn s hp ->pop_origin s t parent hp) /\ YhHi s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(YiIM s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&LogSpace).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(YfzT u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)as(Logs&Base).
destruct(Ygq4 u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Logs Base Run)as(Move&Words).
split.
- intros owns R;destruct(Pass owns R)as(more&U&Sub).
exists more;exact(conj(End more(Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,Yn s hp ->pop_origin s t parent hp/\YhHi s t bs tx msg fence first parent).
{ intros hp P;exact(YiIL s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]hp Chain(or_introl eq_refl)Full M Fr Gap Ch(proj1(proj1 I))I Logs Base Run Next Prefix Suffix(fun p=>Low hp p P)Grow End). }
destruct Own as(_& (hp&_&_&_&P&_) &_).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End QcQI.
Module QcQJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qlu Qbkg Qbwc Qmj QfB Qm4 QcQG QaR QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YiIO {F}(s t:state 64 F)ev rec bs tx msg fence first hp stop:YcG s ev rec ->YcG t ev rec ->Yn t stop ->Yi25 s ev ->pop_origin s t ev hp ->Yfz s t bs tx msg fence first -> (forall b len,YcF t ev b len ->24<=len ->YcF s ev b len \/ (w2n msg+176<=w2n b/\exists owns,Y7 t bs tx msg fence first owns/\owns b len)) ->YiID s t ev bs tx msg fence first.
Proof.
intros(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_) (tab&k&n&o&c&z&w&Pub&Ready&_)Ptr Big(_&l&Pre&Post&Vec)Pass Growth owns R Seg.
destruct(Pass owns R)as(more&T&Sub).
exists(fun b len=>more b len \/(YcF t ev b len/\~YcF s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(Ygs6 t bs tx msg fence first more _ T _).
intros b len[I|(A&New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v&cap&Slot&Data&Size&Small&Low& ->)].
- exact(proj1(YhFL t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D&C)|(_&_&_& [Min|One])].
+exfalso;apply New;right;exists l,cap;auto 8.
+lia.
+rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_&Back)];[contradiction|exact Back].
Qed.
End QcQJ.
Module QcQK.
Import Qia QcPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QZV QuE Qlu Qbxv QbwB Qc02 Qbwd Qc04 QcE QZ Qaw Qgp Qhh Qaa Qcm FrameIterationWork Qa3 Qap QfB QbJ Qah Qcj Qbp QaP QQ QaH Qbu Qac QCW Qai Qct QJ Qm4 Qk4 QcQJ QcQG QIa Qmi Qme QY QN QG Qih Qae Qs7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiIP(y:T)frames:packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec]tail IH];[exact(fun h=>h)|].
intros(_&Old&High);exact(conj(IH Old)High).
Qed.
Definition YiIQ(x y:T)bs tx msg fence first parent prev(rest:list(word 64*word 64)):=YcG y parent prev/\ (forall p r,List.In(p,r)rest ->YhL4 x y p) /\ Yfz x y bs tx msg fence first/\ (forall hp,Yn x hp ->pop_origin x y parent hp) /\ YhHi x y bs tx msg fence first parent.
Lemma YiIR input ctxt s0 k cut head bs tx msg fence first(x y:T)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x -> (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya9 y parent prev ->Yeu x y parent prev ->Yl y msg 32=Yl x msg 32/\YiIQ x y bs tx msg fence first parent prev rest) ->Yl y msg 32=Yl x msg 32/\Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiFT input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaC x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaK _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya9 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(Target&Parent&Keep&Pass&Origin&New).
split;[exact Target|].
pose proof Own as(_& (hp&_&_&_&Hp&_) &_).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old&_&Packet&_) & (l&Place&Slot) &_).
assert(Placed:YEY y parent prev l/\Yl y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+rewrite<-B;unfold Yl;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+rewrite<-Size;unfold Yl;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_&v&Open&Close&_);rewrite Slot in Open;injection Open as<-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Ct:YaC y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(YqU x y parent prev _ _ More(proj1(Yra _ _ _ _ _ Sub))Obs). }
pose proof Own as(owns&R&_).
destruct(Pass owns R)as(_& (stop&_&_&_&Stop&_) &_).
destruct(Order child rec _ C)as(_& (Big&_) &_).
pose proof(YiIO x y parent prev bs tx msg fence first hp stop(proj1(proj2 Packet)parent prev(or_introl eq_refl))Parent Stop Big Origin Pass New)as Move.
pose proof(YiIE x y child rec parent prev rest root _ bs tx msg fence first hp stop C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Yck head x Pre))).
assert(Tail:YzI y rest).
{ refine(Yf97 x y root stack0 parent prev rest hp Sub(fun p r I=>proj1(proj2 Packet)p r(or_intror I))Hp(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YGM YR(dec_clock x)y low _(proj1 Mx)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite Yq in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(YiIP y _(proj2(proj2 Post)parent prev rest Ct))as Ord.
pose proof(YhFM y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(YhL2 start x y(cut+1)child rec parent prev rest M(Yaa _ _ _ D)U P ltac:(lia)ltac:(lia)Full C Obs St R9(conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End QcQK.
Module QcQL.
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
Import Qlu QcQH QI8 Qc0J Qbbt QU Qmt Qap QfB QbJ QrX QUO QQ Qm4 Qk4 QcQI QIa Qmi QN Qau Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiIS(s u z:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaC s child top((parent,prev)::rest) ->YtB s msg ->Ytn s bs tx msg fence first ->Yu7 s ->YH parent ->w2n child+280<=w2n parent ->YcG u parent prev ->mapped u ->Ya u(strlit "child")child ->YeN u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydt,u)=(None,z) ->YiIF s u parent ->Yfz s u bs tx msg fence first ->YcG z parent prev/\ (forall p r,List.In(p,r)rest ->forall b len,YeY s p b len ->forall q,YD b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(YiIM s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&Logs).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
split;[exact(YhLZ u z parent prev h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(YfzT u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)Logs)as(Log&Base).
destruct(Order child top _ C)as(_& (_&_&Earlier) &_).
destruct(Own)as(owns&R&Seg).
destruct(Pass owns R)as(more&Ru&Sub).
destruct Ru as(h' &_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
intros p r Old b len Part q Cell.
refine(YgWf u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run q(or_intror _)).
pose proof(Seg child top _ C p r(or_intror(or_intror Old))b len(or_introl Part))as A.
destruct(Fit b len(Sub b len A))as(_&_&Roof).
unfold YD in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(YiII s u parent Prefix)a size Item)as Back.
pose proof(Earlier a size Back p r Old b len(or_introl Part));lia.
Qed.
End QcQL.
Module QcQM.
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
Import Qlu QbZ QU Qmt Qap QfB QbJ QrX QUO QQ QwM Qm4 Qk4 QcQI QcQK QcQL QcQH QIa QaS Qmi QN Qau QbAX Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YUI {F}(s u z:state 64 F)parent(rest:list(word 64*word 64)):=memaddrs z=memaddrs u/\ (forall low,YaJ low(globals u) ->YaJ low(globals z)) /\ (forall p,YeP u parent p ->memory z p=memory u p) /\ (forall p r,List.In(p,r)rest ->forall b len,YeY s p b len ->forall q,YD b len q ->memory z q=memory u q).
Definition YiIT {F}(s t:state 64 F)child parent prev rest bs tx msg fence first:= (YUI s s t parent rest/\Yfz s t bs tx msg fence first) \/exists u z pl rows n bo arr log builder,mapped u/\Ya u(strlit "child")child/\ YeN u parent prev bs pl rows n bo arr tx log builder msg fence first/\ evaluate(Ydt,u)=(None,z) /\ YUI s s u parent rest/\YUI s z t parent rest/\ Yfz s u bs tx msg fence first/\Ycb z t bs tx msg fence first.
Lemma YiIU(s u z:T)parent rest:YUI s u z parent rest ->forall h k,Yn u h ->w2n h<=w2n Yy ->Yn z k ->w2n h<=w2n k.
Proof.
intros(_&Grow&_)h k H Lim K.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Lim))))as(t&P&L&_).
unfold Yn in K;rewrite K in P;injection P as<-;exact L.
Qed.
Lemma YiIV(s t:T)parent prev rest bs tx msg fence first:YH parent ->YcG s parent prev ->YUI s s t parent rest ->Yfz s t bs tx msg fence first ->YiIQ s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before(D&Grow&Words&Park)Pass.
pose proof(YiIG s t parent prev Before Words)as Band.
pose proof(YoF s t parent prev Before D Grow Words)as After.
refine(conj After(conj(fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(YiIK s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(YiIK s t parent prev(n2w 0)bs tx msg fence first Fr After Band)).
Qed.
Lemma YiIW(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaC s child top((parent,prev)::rest) ->YtB s msg ->Ytn s bs tx msg fence first ->Yu7 s ->YH parent ->w2n child+280<=w2n parent ->YcG s parent prev ->mapped u ->Ya u(strlit "child")child ->YeN u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydt,u)=(None,z) ->YUI s s u parent rest ->YUI s z t parent rest ->Yfz s u bs tx msg fence first ->Ycb z t bs tx msg fence first ->YiIQ s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D&G&Keep&Park).
pose proof Last as(D' &G' &Keep' &Park').
pose proof(YiIG s u parent prev Before Keep)as Prefix.
pose proof(YoF s u parent prev Before D G Keep)as Full.
destruct(YiIS s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged&Protected).
pose proof(YiIG z t parent prev Merged Keep')as Suffix.
pose proof(YoF z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,Yn s hp ->Yn u h ->w2n hp<=w2n h).
{ destruct Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
intros x h H K;unfold Yn in H;rewrite Ptr in H;injection H as<-.
exact(YiIU s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,Yn z h ->Yn t stop ->w2n h<=w2n stop).
{ destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf74 u z hp M Ptr Al Limit Run)as(h&P&_&_&Hi).
intros k stop H T0;unfold Yn in H;rewrite P in H;injection H as<-.
exact(YiIU s z t parent rest Last h stop P Hi T0). }
destruct(YiIN s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move&_&Origin&Add).
refine(conj After(conj _(conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
End QcQM.
Module QcQN.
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
Import QPQ Qlu Qb55 QbZ Qup Qc04 QZ Qaa Qap QfB QbJ QCW Qgb QbCI Qk4 QcQM Qey Qmi QN Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiIX(s u z:T)parent prev rest:YcG s parent prev ->YUI s s u parent rest -> (forall p r,List.In(p,r)rest ->forall b len,YeY s p b len ->YeY u p b len) ->YUI u u z parent rest ->YUI s s z parent rest.
Proof.
intros P(D&Grow&Keep&Park)Lift(Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(YfHB u s parent prev q(YoF s u parent prev P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(YfHB s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len(Lift p r Old b len Part)q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition pop_transfer {F}(en mid:state 64 F)parent prev rest bs tx msg fence first:=YcG en parent prev/\YUI en en mid parent rest/\ Yfz en mid bs tx msg fence first/\ forall p q,List.In(p,q)rest ->forall b len,YeY en p b len ->YeY mid p b len.
Lemma YiIY(en mid t:T)child parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first ->YiIT mid t child parent prev rest bs tx msg fence first ->YiIT en t child parent prev rest bs tx msg fence first.
Proof.
intros(F&First&Pass&Lift)[(Span&Rest)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Span& (D&G&W&Park) &R&End)].
- left;exact(conj(YiIX en mid t parent prev rest F First Lift Span) (Yrd en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(YiIX en mid u parent prev rest F First Lift Span) (conj _(conj(Yrd en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.
Lemma YiIZ(s u:T)parent prev rest bs tx msg fence first:YH parent ->scratchStart<=w2n prev ->YcG s parent prev ->YzI s rest -> (forall p r,List.In(p,r)rest ->YH p) ->Yk4 s u ->Ycb s u bs tx msg fence first -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YhL4 s u p) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames(High&_&D&Grow)Pass Park.
change(w2n Yy)with scratchStart in High.
assert(Span:YUI s s u parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(YfC s parent prev Full)as Pair.
destruct(Yf8p s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YLi s parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,YeY s p b len ->YeY u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P&Roof&_).
destruct(Older p r I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yl u p 136=Yl s p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YDb u s p tab b len(eq_trans Slot Pub) (eq_sym Slot)_ A).
intros i[<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:Yfz s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.
Lemma YiIa(start s u:T)child rec parent prev rest bs tx msg fence first log:YaC s child rec((parent,prev)::rest) ->Yv2 start s ->Ytn s bs tx msg fence first ->YH parent ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)rest ->YH p) ->Yk4 s u ->Ycb s u bs tx msg fence first ->YLa s u log -> (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY s p b len ->YesC s log b len) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head(owns&R&Seg)Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiIZ s u parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)))as(Base&Size&Roof).
assert(Bound:forall hp,Yn s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yn in H;rewrite Ptr in H;injection H as<-;exact Roof. }
exact(proj2(Journal b len(fun _=>False)Base Size Bound(Clear p r Old b len Part))).
Qed.
End QcQN.
Module QcQO.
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
Import QbZ Qb5 Qgl Qag QgH QdX Qh6 QbQ Qap QaG QQ Qct Qab QaS QtD Qnc QN QfP QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiIb {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaJ low(globals s) ->YaJ low(globals t)) /\ (forall a,w2n a<scratchStart ->memory t a=memory s a) /\ (forall a,Yfq ev rec a ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Lemma YiIc {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 t ev rec ->evaluate(Yyh,s)=(None,t) ->YiIb s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Ypr en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(Yvn en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low(hp&Ptr&Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(Yji s(set_locals(locals s)u)_ _ _ _ _ _ Rt D Byte Keys(fun a B=>Words a ltac:(lia))).
Qed.
Lemma YiId {F}(x y:state 64 F)ev rec:Yj y=Yj x ->YiIb x y ev rec.
Proof.
intros Eq;refine(conj(f_equal(@memaddrs 64 F)Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal(@globals 64 F)Eq:globals y=globals x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- intros;apply Ya0;exact Eq.
Qed.
Lemma YiIe {F}(x y z:state 64 F)ev rec:YiIb x y ev rec ->YiIb y z ev rec ->YiIb x z ev rec.
Proof.
intros(D&G&W&H&R)(D' &G' &W' &H' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))(conj(fun a B=>eq_trans(H' a B)(H a B))_)))).
intros bs tx msg fence first;apply(Yfr x y z);auto.
Qed.
Lemma YiIf {F}(z y:state 64 F)ev rec:mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 y ev rec -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->YiIb z y ev rec.
Proof.
intros M Fr Low Gap St[Eq|(h&u&H&Run&Y)].
- exact(YiId z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(Su:Ya9 u ev rec)by(change(Ya9(Yj u)ev rec);now rewrite<-Y).
exact(YiIe z h y ev rec(YiId z h ev rec H) (YiIe h u y ev rec(YiIc h u ev rec Mh Fr Low Gap Su Run) (YiId u y ev rec Y))).
Qed.
End QcQO.
Module QcQP.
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
Import QbZ QbDe Qap QcQO QaS QpW Qnc QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition pop_word(ev rec a:word 64):=w2n a+8<=scratchStart \/ (w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Definition pop_tail {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaJ low(globals s) ->YaJ low(globals t)) /\ (forall a,pop_word ev rec a ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Lemma YiIg {F}(s t:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YiIb s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap(D&G&Heap&Keep&R).
refine(conj D(conj G(conj _ R))).
intros a[B|H];[apply Heap;lia|exact(Keep a(proj1(proj2(YfM9 ev rec a Fr Low Gap H))))].
Qed.
Lemma YiIh {F}(x y z:state 64 F)ev rec:pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D&G&W&R)(D' &G' &W' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))_))).
intros bs tx msg fence first;apply(Yfr x y z);auto.
Qed.
Lemma YiIi {F}(s t:state 64 F)ev rec:memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low(hp&Ptr&Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(Yji s t _ _ _ _ _ _ Rt D B K(fun a A=>W a(or_introl A))).
Qed.
End QcQP.
Module QcQQ.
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
Import QbZ QVS QZ QCd QUR QDD Qaa Qap Qaks Qakt QfB QaG QQ QU4 Qzh QSY QcQM QcQP QaS Qmi QN Qau Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition YiIj {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\ (forall low,YaJ low(globals s) ->YaJ low(globals t)) /\ (forall a,pop_word ev rec a -> (YaJ(w2n a+8)(globals s) \/scratchStart<=w2n a) ->memory t a=memory s a) /\ forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Lemma YiIk {F}(s t:state 64 F)ev rec:pop_tail s t ev rec ->YiIj s t ev rec.
Proof. intros(D&G&W&P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.
Lemma YiIl ev rec a i:YH ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros(Lo&Hi&_)Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_&Small&_)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YiIm {F}(s t:state 64 F)ev rec r:code s=Yi ->YF s ev ->YH ev ->evaluate(Yo9,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiIi s t ev rec D B(fun k _=>Y7A s t r k C Run)_).
intros a A;apply(YNQ s t ev r C Ev Run).
intros i I;apply(YiIl ev rec a i Fr A);cbn in I;lia.
Qed.
Lemma YiIn {F}(s t:state 64 F)ev rec hp empty:mapped s ->YH ev ->YF s ev ->Yn s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s ev 216=panSem.Word(n2w 0) ->evaluate(Yqd,s)=(None,t) ->YiIj s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(YiIl ev rec a j Fr A);cbn in J;lia. }
destruct(YdfP s t M Run)as(len&N&Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)N Ev Emp Run)as(Gl&Keep).
apply YiIk;apply(YiIi s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(YWg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydeg s t ev hp len(n2w 0)(proj1 M)Ev Ptr Hi Lo ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit Run)as(Keys&Span&_&_&_&Keep).
change(w2n Yy)with scratchStart in Span.
assert(Stop:Yn t(Ydeb hp len))by(unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+intros l(h&Ph&Lim);unfold Yn in Ptr;rewrite Ptr in Ph;injection Ph as<-.
exists(Ydeb hp len);split;[exact Stop|change(w2n Yy)with scratchStart;lia].
+intros a A H;refine(Keep a _(Away a A)).
destruct H as[(h&Ph&Lim)|High];[left|right;lia].
unfold Yn in Ptr;rewrite Ptr in Ph;injection Ph as<-;lia.
+intros bs tx msg fence first owns Rt.
refine(YHm s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
*unfold Ydeb,Yac;apply aligned_align.
*change(w2n Yy)with scratchStart;lia.
*now rewrite Keys,FLOOKUP_UPDATE.
*now rewrite Keys,FLOOKUP_UPDATE.
*intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.
Lemma YiIo {F}(x s t:state 64 F)parent prev rest hp:YH parent ->YcG s parent prev ->Yn s hp ->w2n hp<=scratchStart -> (forall p r,List.In(p,r)rest ->forall b len,YeY x p b len ->forall a,YD b len a ->YaJ(w2n a+8)(globals s)) ->YiIj s t parent prev ->YUI x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older(D&Grow&Keep&_).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(YAd s parent prev hp a(YfC s parent prev Full)Fr Ptr A)as[H|H].
+apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
+refine(Keep a(or_intror H)(or_intror _)).
pose proof Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct H as[(_&_&S)|[->| ->]];[exact S| |];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h&_&L&B);change(w2n h<=scratchStart)in B;lia.
Qed.
End QcQQ.
Module QcQR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QkZ QPQ Qfa QbZ Qc01 Qc0E QZ Qap QfB QaY QQ QdT QwM QBh Qay QbCI QbB0 Qct QJ QcQQ QcQM QCG Qmi Qgz Qnw Qnc QN Qau Qao Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Lemma YiIp(s t:S)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->Yjb s ev ->YGe s ev rec ->YcG s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->globals t=globals s/\ (forall a,YeP s ev a ->memory t a=memory s a) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit(l&Slot&Place)Full Run Flow.
destruct(YhL1 s t args ev rec r M Fr St Fit Run Flow)as(-> &G&_).
split;[exact G|].
destruct St as(Ev&Cur&Empty&base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest).
unfold Yjb,Ybw in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(Yaz YA(discard "stack_push" args)s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&j&A&L&Body&_& -> &_).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)by(exists vs;exact(conj A(conj L(Yerq _ _ _ _ _ Run)))).
destruct(YFr s args body ls sh(proj1 M)Enter)as(-> &Width).
pose proof(Y2j(set_locals ls(dec_clock s))z ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit)(proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Body)as Keep.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(YfC s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+assert(Apart:(forall q,Yl s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YVg s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold Ymy;lia.
+destruct(Yf9R s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
apply(YiIl ev rec a 16 Fr(or_introl Below));lia.
- intros a A0;apply Keep;[unfold Ymy;lia|apply(YiIl ev rec a 16 Fr(or_introl A0));lia].
Qed.
Lemma YiIq(x s u t:S)args ev rec rest r:mapped u ->YH ev ->Ya9 u ev rec ->Yjb u ev ->YGe u ev rec ->YcG s ev rec -> (forall p q,List.In(p,q)rest ->forall b len,YeY x p b len ->w2n b+len<=scratchStart) ->YUI x s u ev rest ->evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\ YUI x s t ev rest/\forall bs tx msg fence first,Ycb u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old(D&Grow&W&Park)Run Flow.
pose proof(YoF s u ev rec P D Grow W)as Pu.
destruct(YiIp u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G&Words&Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+now rewrite G.
+intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(YfHB u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b(YfHB s u ev rec b P W B)).
+intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold YD in A;lia.
- intros bs tx msg fence first owns Rt.
refine(Yji u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcQR.
Module QcQS.
Import Qad.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbZ Qc0E Qc0F QZ QCd QDD QzB Qap QfB Qwj QaY Qv5 QQ QXw QAJ QvD Qtl Qct QcQQ QcQR QcQM QaS QCG Qmi QN Qau Qa2 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Definition YiIr(x s:S) (rest:list(word 64*word 64)):=forall p r,List.In(p,r)rest ->forall b len,YeY x p b len ->forall a,YD b len a ->YaJ(w2n a+8)(globals s).
Theorem YiIs(x s t:S)p ev rec rest r hp: (p=YAM \/p=YuE) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->Yn s hp ->w2n hp<=scratchStart ->Yl s ev 216=panSem.Word(n2w 0) ->Yjb s ev ->YGe s ev rec ->YcG s ev rec ->YiIr x s rest -> (forall p0 q,List.In(p0,q)rest ->forall b len,YeY x p0 b len ->w2n b+len<=scratchStart) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUI x s t ev rest/\forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&Data&Push).
pose proof St as(Ev&Cur& (empty&Emp) &Pl).
pose proof(YiIn s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(YiIo x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(YfSM s u ev rec hp empty M Ev Fr(or_introl Zero)Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys Yqd s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
pose proof(YfSa s u ev rec St W K)as Su.
assert(Fu:Yjb u ev).
{ unfold Yjb,Ybw,Yl in*;rewrite !W by(unfold hcell,YdIR;tauto);exact Fit. }
assert(Lu:YGe u ev rec).
{ refine(YhLQ s u ev rec _ Log);intros i[->|[->| ->]];unfold Yl.
- apply W;unfold hcell,YdIR;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,YdIR;tauto. }
assert(Args:exists args,YBg p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists[Y1K 0]|exists[Y1K 1]];reflexivity. }
destruct Args as(args&Eq);rewrite Eq in Push.
destruct(YiIq x s u t args ev rec rest r(YI _ _ _ _ Data M)Fr Su Fu Lu Full Bound Span Push Flow)as(Heap&End&Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(Yfr s u t);[exact(proj2(proj2(proj2 Alloc))_ _ _ _ _)|apply Pass]].
Qed.
End QcQS.
Module QcQT.
Import Qaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qlu Qc0E Qc0F QZ QCd QDD Qap QfB QQ QvD Qtl QbCI Qct QcQQ QcQS QcQM QCG Qmi QN Qau Qa2 Q74 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
  Lemma YiIt(x s u v:S)ev rec rest:YcG s ev rec ->YUI x s u ev rest ->YUI x u v ev rest ->YUI x s v ev rest.
Proof.
intros P(D&Grow&Keep&Park) (Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(YfHB u s ev rec q(YoF s u ev rec P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(YfHB s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition YV9(s:S)ev rec:=Ya9 s ev rec/\Yjb s ev/\YGe s ev rec/\ Yl s ev 216=panSem.Word(n2w 0).
Lemma YiIu(s t:S)ev rec:YV9 s ev rec ->YPM s t ->parent_fields s t ev ->Yl t ev 88=Yl s ev 88 ->YV9 t ev rec.
Proof.
intros(St&Fit&Log&Zero)Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->Yl t ev i=Yl s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold YB3;cbn;lia]. }
refine(conj(YfSa s t ev rec St(YfSD _ _ _ F)Keys)(conj _(conj _ _))).
- unfold Yjb,Ybw in*;rewrite !K by tauto;exact Fit.
- refine(YhLQ s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.
Theorem YiIv(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->YV9 s ev rec ->YcG s ev rec -> (forall p q,List.In(p,q)rest ->forall b len,YeY s p b len ->w2n b+len<=w2n hp) ->w2n msg+176<=w2n hp -> (forall a,evaluate(YiJ,s)=(None,a) ->Yl a msg 32=Yl s msg 32/\ (forall p,scratchStart<=w2n p ->memory a p=memory s p) /\ YUI s s a ev rest/\Yfz s a bs tx msg fence first) ->evaluate(YjW,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t msg 32=Yl s msg 32/\YiIT s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target&High&Span&Pass).
assert(H:forall i,i<=232 ->Yl a ev i=Yl s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:YV9 a ev rec).
{ refine(YiIu s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold YB3 in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:YV9 c ev rec).
{ refine(YiIu a c ev rec Ra(fun k _=>Y7A a c None k(proj1 Ma)Account) (YfSH a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YNQ a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfSA;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yn a hp)by(unfold Yn;rewrite(YfST YiJ s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yn c hp)by(unfold Yn;rewrite(Y7A a c None _(proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,Yn u hp ->YiIr s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold YD in Cell;change(w2n Yy)with scratchStart;lia. }
pose proof Span as(D&G&W&_).
pose proof(YoF s a ev rec Full D G W)as Fa.
pose proof(YiIm a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiIo s a c ev rec rest hp Fr Fa Pa Hi(Old a Pa)(YiIk a c ev rec Tail))as Ac.
pose proof(YiIt s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc&Gc&Wc&_).
pose proof(YoF s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St&Fit&Log&Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,YeY s p d len ->w2n d+len<=scratchStart)by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(YiIs s c t YAM ev rec rest r hp(or_introl eq_refl) (YI _ _ _ _ Account Ma)Fr Low Gap St Pc Hi Zero Fit Log Fc(Old c Pc)Bound End Flow)as(Heap&Ct&Last).
split.
{ rewrite<-Target;unfold Yl.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(YiIt s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more&Ra0&Sub).
exists more;exact(conj(Last bs tx msg fence first more(proj2(proj2(proj2 Tail))bs tx msg fence first more Ra0))Sub).
Qed.
End QcQT.
Module QcQU.
Import QZ Qaa.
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
Import QbZ QVS QEo QazG QhD Qb2 QJn QT QU Qx5 Qap QfB QQ QvD QbEB Qay Qtl QcQT QcQM Qmi Qnc QaR QN Qau Qao Qae QCR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import ListNotations.
  Lemma YiIw {F}(s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop):mapped s ->Ya s(strlit "child")child ->YH child ->YqF s child ->Ybi s child msg ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(YiJ,s)=(None,t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A&B)|(bound&account&storage&Access&_)].
- destruct(Yaz YA YiJ s)as(k&Debit).
destruct(YeX5 s t child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
exact(conj(Yji s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a)) (conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp&old&fresh&warm&_&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_).
destruct(YWl s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_&AR&SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfRA en last bs tx msg fence first owns child bound account storage ret k M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links(Yji s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))Bs Tx Msg Body Debit)as(_&Post&Keep&Write&_).
split.
+refine(Yji last(set_locals(locals s)last)_ _ _ _ _ _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+split;[exact Keep|].
intros a High;apply Write;intros[A|A];change(w2n hp<=scratchStart)in Hi.
*pose proof(YeX8 _ _ _ AR a A);lia.
*pose proof(YeX8 _ _ _ SR a A);lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiIx(s:S)ev rec(rest:list(word 64*word 64))bs tx msg fence first:=exists owns,Y7 s bs tx msg fence first owns/\ owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,YeY s p b len ->owns b len.
Theorem YiIy(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->YV9 s ev rec ->YcG s ev rec ->Ya s(strlit "child")child ->YH child ->YqF s child ->Ybi s child msg ->YiIx s ev rec rest bs tx msg fence first ->evaluate(YjW,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t msg 32=Yl s msg 32/\YiIT s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links(owns&Rt&Bs&Tx&Msg&Older)Run Flow.
pose proof Rt as(h0&_&_&_&H0&_&_&_&_&FM&MF&FH&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
refine(YiIv s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia)_ Run Flow).
- intros p q I b len L.
pose proof Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(proj2(proj2(Bounds b len(Older p q(or_intror I)b len L)))).
- intros a Call.
destruct(YiIw s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)as(_&Keep&High).
split.
{ unfold Yl;apply(Keep fence(w2n first-w2n fence)_ Msg).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
*intros l(h&H&B);exists h;rewrite(YfST YiJ s a None(proj1 M)(or_introl eq_refl)Call);auto.
*intros w W;pose proof(YfC s ev rec Full)as Pair.
destruct(YAd s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(YLi s ev rec hp w Pair Fr Ptr W Old)as(b&len&Seg&Cell).
exact(Keep b len w(Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
*intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+intros X RX;pose proof(Yi6 s bs tx msg fence first owns X Rt RX)as Both.
destruct(YiIw s a child bs tx msg fence first _ M Ch Fc Rdy Links Both(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post&_).
exact(ex_intro _ _(conj Post(fun b len(I:X b len)=>or_intror I))).
Qed.
End QcQU.
Module QcQV.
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
Import QbZ QI8 Qup Qbgx QZ Qaa Qap QfB QbJ QPW Qab Qk4 QcQI QcQN QcQU QcQH QIa Qey Qmi QaR QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Y3Z {F}(s:state 64 F)parent prev rest bs tx msg fence first:=Ycx s bs tx msg fence first((parent,prev)::rest) /\ Ykl s bs tx msg fence first parent.
Definition YiIz {F}(s:state 64 F)bs tx msg fence first:=exists owns,Y7 s bs tx msg fence first owns/\ owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence).
Lemma YiJ0(s u:T)child rec parent prev rest bs tx msg fence first:YaC s child rec((parent,prev)::rest) ->YtB s msg ->Ytn s bs tx msg fence first -> (forall p q,List.In(p,q)((parent,prev)::rest) ->YH p) ->YzI s((parent,prev)::rest) ->Yk4 s u ->pop_transfer s u parent prev rest bs tx msg fence first ->Y3Z u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack(High&_) (Full& (D&Grow&W&_) &Pass&_).
pose proof(YoF s u parent prev Full D Grow W)as Next.
destruct(YiIM s u child rec parent prev rest bs tx msg fence first C Floor Own(Frames parent prev(or_introl eq_refl))Next(YiIG s u parent prev Full W)Pass)as(_&Logs).
split;[|exact Logs].
destruct Own as(owns&Rt&Seg);destruct(Pass owns Rt)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:YeY s p b len).
{ refine(YDb s u p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q(or_intror I)b len(or_introl Back))) (Floor child rec _ C p q(or_intror I)b len(or_introl Back))).
Qed.
Lemma YiJ1(en x:T)parent prev rest bs tx msg fence first:Yj x=Yj(YfY en parent prev) ->Y3Z en parent prev rest bs tx msg fence first ->Y3Z x parent prev rest bs tx msg fence first/\ (YiIz en bs tx msg fence first ->YiIx x parent prev rest bs tx msg fence first).
Proof.
intros Eq((owns&R&Seg) &Log).
assert(Pass:Ycb en x bs tx msg fence first).
{ apply(Yfr en(YfY en parent prev)x).
- exact(proj1(YgkL en parent prev bs tx msg fence first)).
- exact(Ya0 _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:Ycx x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold YeY,Yl;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold Ykl,Yl;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above&Q&Rq&A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X&Rx&Bs&Tx&Msg).
destruct Chain as(Q&Rq&A).
exists(fun b n=>X b n \/Q b n).
refine(conj(Yi6 x bs tx msg fence first X Q(Pass X Rx)Rq) (conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End QcQV.
Module QcQW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters SourceSemantics.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 Qaf Qac QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qa9 Qaj4 Qul.
Import QUw Q8X.
Import QdB Qgo QK0 QLG Qw5 Qxc QeH QdO Qe2 Qrq Qh9 QhW Qc1 Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbV Qbi QbE Qa0 QaT Qbm QdY Qat Qaz Qas Qcx Qaa QZ Qab QU Qac Qc7 QaQ.
Import QKy QfL Qcp.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma YiJ2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya6 s bs pl rows n bo arr tx log builder ->Ya6 t bs pl rows n bo arr tx log builder ->forall hp stop,Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->Yav s ->Yav t.
Proof.
intros Group(_&_&_&_&_&_&_&_&G1&G2&_)hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite G1 in B;injection B as<-;rewrite G2 in U;injection U as<-.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(Yic s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybv s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(Yemu s t bs pl rows n bo arr tx log builder hp stop false spec r Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Yemu s t bs pl rows n bo arr tx log builder hp stop true _ q Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem YiJ3 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcQ bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ (Yav en ->Yav last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeDK input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Ywb en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd6P input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y3N en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
apply(YiJ2 en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte).
intros h0 x Ph;unfold Yn in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Import Qag QT Qjp.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YiJ4 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yav s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yav t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(Yen1 bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yefl Here));exact Nib. }
destruct(YiJ3 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QcQW.
Module QcQX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ Qae QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QKy QxE Qu2 Qfv Qby Qaw QT Qic QaB QbC.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcQW QfL Qcp.
Theorem YiJ5 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yav s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yav t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcQ bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YxI in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiJ4 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycc s en eq_refl Links)Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Ycc z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\ Yav mid).
{ destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(Y3N b mid bs pl rows n bo arr tx log buf extra hp top Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
refine(YiJ2 b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
exact(conj Lt(conj Ct(Ycc mid t Result W))).
Qed.
End QcQX.
Module QcQY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QVw Qaj.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p Q15 Qfv QS3 Qbt Qji QaU.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match YelI with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example Ye8k:YelI=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yell:prefix_target(YfK "acct")[strlit "sender"]check=Some YelI/\ arithmetic_prefix(YfK "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb38 Qb3B QcFe.
Import Qbb QcQX QfL Qcp Qaj Qkg QdB QcU.
Lemma YJH {F}(s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yav s ->Yav t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(Yic s t tx Fl);intros;unfold Yl;now rewrite Mem|split].
- intros spec I;exact(YBQ s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|exact(conj(Yh6 s t hp r Mem Dom Byte R)W)].
Qed.
Theorem YiJ6 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yelg s tx h ->query_owned regions key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yav s ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya next(strlit "sender")key/\YFn next tx key/\ YcQ bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yav next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yell as(Prefix&Pure).
destruct(Yhh _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykq _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(YdNa _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YelJ input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye8k in Sub,Seen.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbk.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yelg en tx h).
{ apply(Yelh s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhkx input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yav en).
{ apply(Ycc seen en eq_refl).
exact(YJH s seen Data(YbH _ _ _ _ Seen) (Qbk.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiJ5 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(Ycc mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcQY.
Module QcQZ.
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
Import QaD QcH QI5 Qbjl QbjU Qup Qbgh QT QU Qmv Qwr QcB QQ Qac QJ Qab QAq QbNR Qw2 QaJ QN Qau QJl Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiJ7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:let Tables:=fun u:state 64 F=>Yak u bs pl rows n bo arr tx log builder msg fence first in mapped s ->Tables s ->Yav s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s YiK en/\ mapped en/\Tables en/\Yav en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcI hp 32 a ->YD hp 32 a) /\ YgqG s en bs tx msg fence first hp/\Ygc s en tx msg/\Yr0 s en bs tx msg/\ Yk4 s en/\YFR s en bs tx msg fence first/\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygqi s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(YmB _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(Yfv7 s en bs pl rows n bo arr tx log builder msg fence first hp next R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YN7 s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _) (or_intror(Ylb bs pl rows n bo arr tx log builder fence first)) (fun a L U _=>Above a L U)Links)as Le.
destruct(YgqH s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(YgjT s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YD.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydo s hp p H Ptr)in Bound;lia].
Qed.
End QcQZ.
Module QcQa.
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
Import QaD QfL QcH QI5 QbjU QbjV QbZ Qup Qbgg Qbjn Qbgh QZ QT QU Qwr QcB QQ Qac QJ QaU Qab QFo QcQZ QkM QY QaJ QN Qau QJl Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition Y0y(s t:state 64 F):Prop:=Yav t/\YgjP s t/\Ycb s t bs tx msg fence first/\ YFR s t bs tx msg fence first/\Ygc s t tx msg.
Definition YiJ8(s t:state 64 F)hash:Prop:=Y0y s t/\YgqG s t bs tx msg fence first hash.
Lemma Y0z(s x y:state 64 F)hash:YiJ8 s x hash ->Y0y x y ->YiJ8 s y hash.
Proof.
intros((_&H&P&W&C) &Hash)(L&H' &P' &W' &C').
split;[|intros owns T;exact(P' _(Hash owns T))].
exact(conj L(conj(YgjQ s x y H H') (conj(Yfr s x y _ _ _ _ _ P P') (conj(YgjS s x y bs tx msg fence first P W W') (YhC s x y _ _ C C'))))).
Qed.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YiJ9 pl rows n bo arr log builder(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->YiJ8 s x hash ->(forall a,YcI hash 32 a ->YD hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y0y x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->YiJ8 s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y0y x y) ->Y0y s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YiJ7 s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret M R Links Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiJ8 s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YHs s en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yen en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiK en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiJ8 s x hp).
assert(Current:forall x,I x ->Yak x bs pl rows n bo arr tx log builder msg fence first).
{ intros x((_&_&P&_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L&_) &_).
apply(Y0z s x y hp Px).
refine(conj(Ycc x y E L)(conj(YHs x y(Ynq x y E)) (conj(Ya0 x y _ _ _ _ _ E)(conj _(YgX x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygqk en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(Y0z s x y hp Px).
destruct(YgqI x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(YtH x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YHs.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Ydo x p q H Q)in Bound;lia].
+apply(YgjT x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Y0z s x y hp Px(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Y0z s x y hp Px(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty)). }
exact(proj1(Move fin t(YI _ _ _ _ Run M)Back Pfin)).
Qed.
End Publish.
End QcQa.
Module QcQb.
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
Import QaD QcQY QI5 QbXa QbZ Qbgg Qbgh QZ QT QJX QJs QU QQ Qac QJ Qab Qaj QcQa QbMs QaJ Qnc QN Qcp.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y0y F bs tx msg fence first.
Lemma YiJA(x y:state 64 F):Yav x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(YJH x y E D B L)(conj _(conj _(conj _(conj _(YgNJ x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(Yji x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl)ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold Yl;now rewrite Mem.
Qed.
Lemma YiJB(s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_&H&P&W&C)(L&Hy&Py&Wy&Cy).
exact(conj L(conj(YgjQ s x y H Hy) (conj(Yfr s x y bs tx msg fence first P Py) (conj(YgjS s x y bs tx msg fence first P W Wy)(YhC s x y tx msg C Cy))))).
Qed.
Theorem YiJC(s t:state 64 F)key ret pl rows n bo arr log builder:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(YiJB s x y Sx(YiJA x y(proj1 Sx)E D B)). }
assert(Pt:P t).
{ refine(Y0H s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(Yj y)).
{ intros Sy;exact(Lift y(YiJB s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(_&_&Pass&_);destruct(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yzb s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(YiJA s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End QcQb.
Module QcQc.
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
Import QZ QT QQ QZ9 Qac QJ QaU Qaj QcQb QcQa QN Qcp.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y0y F bs tx msg fence first.
Definition clear_effect(s t:state 64 F):Prop:=Step s t/\Yl t tx 32=Yl s tx 32.
Lemma YiJD(s x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->clear_effect s x ->clear_effect s y.
Proof.
intros D M B(X&Cell).
split;[exact(YiJB bs tx msg fence first s x y X(YiJA bs tx msg fence first x y(proj1 X)D M B))|].
rewrite<-Cell;unfold Yl;now rewrite(f_equal fst D:memory y=memory x).
Qed.
Theorem YiJE(s t:state 64 F)ret:mapped s ->Yav s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) -> (forall b u v value, (b=Yh guestFn_htab_set \/b=Yh guestFn_sk_make \/b=Yh guestFn_jdel) ->reached clear_storage s b u ->mapped u ->clear_effect s u ->evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->clear_effect s t.
Proof.
intros M L Run Writer.
refine(Yhom s t(clear_effect s)ret M Run _ _ _ _).
- intros x y E;exact(YiJD s x y(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros x y _;exact(YiJD s x y).
- intros b u v value Kind At Eval Prev.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At(path_mapped _ _ _ _ M At)Prev Eval Time)as(Post&Cell).
exact(conj(YiJB bs tx msg fence first s u v(proj1 Prev)Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(YiJA bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QcQc.
Module QcQd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QfL QI5 Qbbd QbZ Qbgg Qb92 QZ QT Q9Y Qa4 QU Qdv Qaa QaE QQ Qac QJ Qab QcF Qb9H QAq QcQc QcQb QkM Qb3h Qm5 Qks Qb0k QqV QaJ QaR QN Qau Qat QaT Qae QbE Qa0 QcU Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiJF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->YbC s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(J&Cap)Before After Slot T K Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YebR(Yh guestFn_jdel)s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)as[Early|(en&fin&rv&At&Ev&Ft&Pen&Te&_&Fields&_&hp&next&H&Hen&Aln&Span&BG&TG&_&_&De&Be&Jf)].
{ exact(conj(YiJA bs tx msg fence first s t Links Early Dom Byte) (f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0&_&_&_&_&_&Lim&_&TF&FM&Top&Fit&Bs&Ts&_).
assert(Se:Yl en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first hp next base log YP 0 R H Hen(proj1 Span)(or_intror(conj Before After))(or_introl Own)BG TG De Be(N.le_0_l _)(or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h&outer&Ptr&Val&Rs).
change(Yl en tx 32=Word(Yo outer))in Val.
assert(A:tab=Yo outer)by congruence;subst tab.
unfold Yn in Ptr;rewrite Hen in Ptr;injection Ptr as<-.
assert(Target:exists h q,Yn en h/\Yo q=Yo outer/\YaT en h q)by(exists next,outer;auto).
assert(Pres:Ycb s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(YrV s bs tx msg fence first extra base Rt R)as Both.
apply(Yen en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YZm s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(Yf1U en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(Ywu en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,Y7 s bs tx msg fence first X ->forall b len a,X b len ->w2n tx<=w2n b ->YD b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybv en tx _ _ spec Tx Member)as(pre&item&post&Fresh& ((_&Sl) &_)).
change(Yl en tx 32=Word(Yo item))in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=outer)by(apply(Yba en h2 next item outer Rd(proj1 Rs));congruence).
subst item;change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Clear b len c k O Hit);unfold YD,YU in*;lia.
- destruct Rx as(h3&_&_&_&P3&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in P3;rewrite H in P3;injection P3 as<-.
destruct(Bounds b len O)as(_&_&End);apply Jf;unfold YD in C;lia. }
assert(P:Yn t next).
{ change(Yn(Yj t)next);rewrite Ft;change(Yn fin next).
unfold Yn;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold Yl;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold YD;rewrite Yq by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(Ycc fin t Ft).
exact(Yf24 en fin bs tx msg fence first base spec _ rv Pen ltac:(left;left;left;auto)ltac:(left;right;auto)L Member Se Me Te Ev).
- split;[|split;[|split]].
+apply YHs;split.
*intros a Hi;change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c&len&Seg&C0);pose proof(Yjz en next outer c len Rs Seg);unfold YD in C0;lia.
*split.
-- intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_jdel)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run).
-- split;[exact Dom|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists next;split;[exact P|lia].
+exact(Yfr s fin t bs tx msg fence first(Yfr s en fin bs tx msg fence first Pres Del) (Ya0 fin t bs tx msg fence first Ft)).
+intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia)C).
+refine(YhC s en t tx msg(YgWB s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(YhC en fin t tx msg _(YgX fin t tx msg Ft)).
exact(YgWA en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
Qed.
End QcQd.
Module QcQe.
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
Import QaD QbaB QbZ Qbgg QZ QT Qeu Qaa QeR QQ Qba QAq QcQc QaJ QN Qau Qaz Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiJG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->Yaj bs tx ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(Lo&Hi)Key Run.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjU s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YD in C;try lia.
assert(O:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YU in Away;lia. }
split.
2:{ unfold Yl;apply W;rewrite Yq by lia;lia. }
split.
- refine(YN7 s t bs tx msg fence first hp hp _(YE bs)64 0 R H T(N.le_refl _) (or_intror(conj Lo Hi))ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+apply YHs;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+exact(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
+intros owns Rt b len O Lb a C;apply W;unfold YD in C;lia.
+exact(YgU2 s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QcQe.
Module QcQf.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qb9N Qbgg QZ QT Q9Y QU Qaa QQ QcF Qb9P QcQc QkM QDU QaJ QayF QaR QN Qau Qat Qbjv QsA Qaz QaT Qae Qa0 Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiJH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:let key:=YE bs in mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->w2n key+59<=w2n tx ->Yl s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&Bs&Ts&_&Tx&_&Group&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(Rows spec Member)as(h&r&Ptr&Val&Tr).
change(Yl s tx 24=Word(Yo r))in Val.
assert(A:Yo r=tab)by congruence.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YFv _ _ _ 2%nat spec Tx eq_refl)as(q&AtQ& (_&Eq) &Width&_).
change(Yl s tx 24=Word(Yo q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(Yba s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(Yaw r=52)in Width.
assert(Q:Yf2P s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(Ygqv s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:Yav t).
{ exact(Yf2W s t bs tx msg fence first base false spec tab key(n2w 1)ret R ltac:(left;left;left;auto)ltac:(left;right;auto)Links ltac:(discriminate 1)Member Slot M T K V(or_introl Q)Run). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 t bs tx msg fence first extra/\ (forall b len a,extra b len ->YD b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(Yf2R s t bs tx msg fence first spec tab key(n2w 1)ret both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)M(YrV s bs tx msg fence first extra base Rt R)Member Q Slot T K V Run)as(Fin&Keep&_).
split;[exact(Yen t bs tx msg fence first both extra(fun b len I=>or_introl I)Fin)|].
intros b len a O;exact(Keep b len a(or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold Yl;apply(proj2(Post base R)tx 72);[left;right;auto|unfold YD;rewrite Yq by lia;lia]. }
refine(conj L(conj _(conj(fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(YqA s t hp ret M H Al Lim Run)as(Keys&top&P&_&Grow).
apply YHs;split.
+rewrite<-A in T;exact(YOh s t hp r key(n2w 1)ret(proj1 Tr)H Lim M T K V Run).
+split;[intros k I;apply Keys;cbn[Yx7 map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+unfold Yl;apply(proj2(Post base R)fence(w2n first-w2n fence));[right;auto|].
unfold YD;rewrite Yq by lia;lia.
+intros _;destruct(proj1(Post base R))as(_&_&_&_&_&_&_&_&_&_&_&_&B&D&_).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End QcQf.
Module QrY.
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
Import QaD Qbjy QfK QT QUm Qb0t Qdv QaE QQ QJ QcQc QcQd QcQe QcQf QcQa QZ2 QaJ QN QG Qaz QFq Qcp.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Definition YiJI {F}(start:state 64 F):Prop:=forall en t bs pl rows n bo arr tx log builder msg fence first ret,reached QG.entry_call start clear_storage en ->mapped en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yav en ->YbC en log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->Y0y bs tx msg fence first en t.
Theorem YiJJ input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YiJI(set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links(J&Cap)Before After Run.
pose proof R as(h&_&_&_&_&_&Lim&BL&TL&MF&Ff&Fh&Bs&Ts&_).
set(key:=YE bs).
destruct(Ygqy input ctxt s0 k en clear_storage en bs tx log D Root(reached_root _ _)Bs Ts J BL)as(Buf&Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
refine(proj1(YiJE bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu((Lu&_&Pu&_) &Cell)Eval _.
pose proof(Pu(YS bs pl rows n bo arr tx log builder fence first)R)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tu&_).
pose proof(proj1 M)as Code.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(Y2V en u tx Code At Tu)as(tab&arg&_&Field&T&K&V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia)At)as Key.
exact(YiJH u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia)Field T Key V Eval).
- refine(YiJG u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu(conj Low(N.le_trans _ _(w2n tx)Gap ltac:(lia)))_ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(YZP en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
refine(YiJF u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After(eq_trans Cell Slot)Tab Arg Eval).
split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End QrY.
Module QTe.
Import Base Classical.
Import words.
Import panSem.
Import QaJ QbE QcF Qf8 Qcp Qa0 QaT Qaz QaL QcU Qat.
Open Scope N_scope.
Import ListNotations.
  Lemma Yu6 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->w2n(YE bs)+59<=w2n tx ->Yd5 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&B&T&_&Bind&_&Group&_).
destruct(Links bs tx B T)as(Order&Fields&Block).
assert(Row:forall spec,List.In spec tx_rows ->exists item,Yan s tx(record_offset spec)(Yo item) /\ YaT s hp item/\Yaw item=record_key_size spec).
{ intros spec I.
destruct(Ybv s tx tx_rows fresh spec Bind I)as(pre&actual&post&Ord&Slot&Width&_).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top&r&H&V&Tr).
assert(E:actual=r)by(apply(Yba s hp top actual r Ready(proj1 Tr));pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
subst r;exists actual;refine(conj Slot(conj(conj Ready(proj2 Tr))Width)). }
split.
- assert(I:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Row _ I)as(item&Slot&Tr&Width).
exists hp,item;refine(conj Ptr(conj Slot(conj Tr(conj Width _)))).
pose proof(Order _ _ I(proj2 Slot));lia.
- split;[|exact Block].
destruct(Row(Build_record_table 8 20 24 32) (or_introl eq_refl))as(item&Slot&Tr&Width).
exists hp,item;exact(conj Ptr(conj Slot(conj Tr Width))).
Qed.
End QTe.
Module QcQg.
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
Import Qbt QbiP QfZ QbYX QD8 Qbch Qbgg QT QU Qan QP6 Qah Qf8 QQ Qda Qac Qai QRS QJ QaU QTe Qfv Qnu QY QaJ QN Qu2 QG Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YiJK input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let opt:=Yh guestFn_get_account in reached QG.entry_call start opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yav en ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yav t/\YgjP en t/\Ytq en t bs tx msg fence first/\YgQ1 en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yu6 en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(YgoI input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv D Root U P(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))Key New Floor Run Time)as(((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt) &Pass&Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto. }
split;[|exact(conj Pass Rec)].
destruct(YlJ en bs tx msg fence first target New(proj2(proj2 Ix)))as(TK&_).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd8B input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite YxI in Site,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qda.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(YoZ en e tx 8 20 target eq_refl TK)as Tk.
pose proof(reached_trans _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(YaP _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(YiX en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(YgZD input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite P0;exact(YK9 en t p rv Me P0 Whole).
*apply(Yua en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(YfYp en t low rv(proj1 Me)A Whole).
Qed.
End QcQg.
Module QcQh.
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
Import Qjr QI5 QfZ Qbvw QEb Qdl QD8 Qbgg QT QU Qan Qah Qtt QmG Qf8 QQ QbF Qac Qai QJ Qaj QcOu QTe QcQg QY QaJ QN Qc5 QG Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiJL input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let opt:=Yh guestFn_get_account in reached QG.entry_call start opt en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yav en ->Ya en(strlit "addr")target ->Ycp bs tx msg fence first en target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yav t/\YgjP en t/\Ytq en t bs tx msg fence first/\Ygc en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yu6 en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
assert(Q:YiEP en bs tx target).
{ destruct New as[S|N];[now left|right;exact(YlJ en bs tx msg fence first target N(proj2(proj2 Ix)))]. }
pose proof(proj2(YiEQ input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(YiJK input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Floor Gap R Links Key Made Run Time)as(L&H&Pass&_).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
assert(Mode:Yet en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2 Ix))Mode)as(Tx&Bl).
split.
2:{ exact(conj(YgjR input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target D Root(path_mapped _ _ _ _ Map Root)R Tx Key U P Run Time) (conj(YhE6 input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv D Root U P Ix Key(or_introl Sep)Floor Run Time)Records)). }
assert(Post:Ybu t bs pl rows n bo arr tx log builder msg fence first).
{ refine(YMw input ctxt s0 k opt en en t rv(fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first)D Root(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))_ _ _ _ Run).
- intros u w Frame L.
exact(Yd0 u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&L)Heap.
exact(Yq1 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(Yfu1 input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Root At)U P ltac:(lia)L Floor(Ad target Key)Sep Body). }
destruct Post as((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto.
Qed.
End QcQh.
Module QrW.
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
Import QfZ QT QU Qan QmG Qai QJ QcQh QcQa QaJ QN QG Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiJM {F}(start:state 64 F)lower:=forall en t target rv bs pl rows n bo arr tx log builder msg fence first,reached QG.entry_call start(Yh guestFn_get_account)en ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yav en ->Ya en(strlit "addr")target -> (Ycv bs target \/Yci en bs tx msg fence first target) ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y0y bs tx msg fence first en t.
Lemma YiJN input ctxt s0 k lower bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=bound ->YiJM start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QcQh.YiJL input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first D Root U P Floor Gap R Links Key New Run(N.le_trans _ _ _ Le Time))as(L&H&Pass&C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End QrW.
Module QcQi.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QfL QcH QI5 Qbjc QbFf Qbbd QbZ Qbgh Qbbe QZn QZ QT Q9Y QU Qdv Qaa QaE QQ Qac QJ QAq Qb9P QcKJ QcHN QkM Qb3h QlH QaJ QaR QN Qau Qat QaT Qae Qa0 Qcp Qbjw QfZ Qb9N QmG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition journal_row(codeWrite:bool):=if codeWrite then Y9E else Build_record_table 16 20 24 32.
Definition YiJO {F}(s:state 64 F)bs tx msg fence first key(codeWrite:bool):Prop:=if codeWrite then(exists owns,Y7 s bs tx msg fence first owns/\owns key 32) /\ (forall a,YcI key 32 a ->YD key 32 a)else Ycv bs key \/Yci s bs tx msg fence first key.
Lemma YiJP {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->YiJO s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC s log ->Yl s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yav t/\Ycb s t bs tx msg fence first/\Ygc s t tx msg/\ YFR s t bs tx msg fence first/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After(J&Cap)Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEM(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yn en next)by(unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,Y7 s bs tx msg fence first X ->X log YP ->Y7 en bs tx msg fence first X).
{ intros X Xs O;refine(YZm s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0&os&fs&ws&Ptr&_&_&Bl&Tx&Fm&Mf&Fh&Bs&Ts&_&_&_&_&_&Bounds).
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first hp next base log YP 0 R H Hen(proj1 Span) (or_intror(conj Before After)) (or_introl Own)BG TG De Be(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In(journal_row codeWrite)tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:Yl en tx(record_offset(journal_row codeWrite))=Word tab).
{ pose proof R as(h1&_&_&_&H1&_&_&_&T1&F1&F2&F3&_).
unfold Yn in H1;rewrite H in H1;injection H1 as<-.
rewrite<-Slot;unfold Yl;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row Y9E];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite)Member)as(hr&r&Pr&Sr&Tr).
change(Yl en tx(record_offset(journal_row codeWrite))=Word(Yo r))in Sr.
assert(A:Yo r=tab)by congruence.
unfold Yn in Pr;rewrite Hen in Pr;injection Pr as<-.
assert(Entries:Ycb s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both(YrV s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(Yen en bs tx msg fence first both extra(fun b len I=>or_introl I)P). }
assert(Undo:Yf2P en tab key).
{ destruct codeWrite.
- destruct Input as((X&Rx&O) &Q).
exact(Yf2V en tab key(Yf1R en tab key(YgqX en bs tx msg fence first X tab next r key(Entries X Rx)O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen(proj1(L bs tx Bs Ts))_ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(Yca s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(Ycc fin t Ft).
refine(Yf2W en fin bs tx msg fence first base false(journal_row codeWrite)tab key value rv Pen ltac:(left;left;left;auto)ltac:(left;right;auto)L ltac:(discriminate 1)Member Se Me Te Ke Ve(or_introl Undo)Ev). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(YrV s bs tx msg fence first extra base Rt R))as P.
destruct(Yf2R en fin bs tx msg fence first(journal_row codeWrite)tab key value rv both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P Member Undo Se Te Ke Ve Ev)as(Fin&_).
exact(Yen fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YVh fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+pose proof Pen as Re.
refine(YhC s en t tx msg(YgWB s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(YhC en fin t tx msg _(YgX fin t tx msg Ft)).
refine(YgWA en fin bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab rv Re(Post base R)Member ltac:(intros spec[->| ->];destruct codeWrite;cbn;lia)Se Me Te _).
left;exists key,value;auto.
+split.
*intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value a M R Before After J Cap Member Slot T K V(reached_root _ _)Run(ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj(or_introl Low)C))))))).
*exact(YfZ2 _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value M R Before After J Cap Member Slot T K V(reached_root _ _)Run).
Qed.
End QcQi.
Module QcQj.
Import QaT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QcH QbjU Qbgg QZ QT QU Qdv QaE QQ Qac QJ QcQi QcQa QkM QlH QaJ QN Qau QsA Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiJQ {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->YiJO s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC s log ->Yl s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y0y bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(YiJP s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret M R Links Input Before After Names Slot T K V Run)as(Lt&Pass&Records&W&High).
refine(conj Lt(conj(YHs s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal&Cap).
destruct R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEM(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit Journal Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YqA en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split;[exact High|].
split.
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[Yx7 map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[unfold Yn;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.
Lemma YiJR {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yak origin bs pl rows n bo arr tx log builder msg fence first ->Yav s ->YgqG origin s bs tx msg fence first key -> (forall a,YcI key 32 a ->YD key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC s log ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y0y bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key/\len=32)).
pose proof(Hash base Orig)as Both.
refine(YiJQ s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M(Yen s bs tx msg fence first both base(fun b len I=>or_introl I)Both)Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End QcQj.
Module QcQk.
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
Import QPQ Qlu Q2k Q5D Qup Qc04 QZ Qaa Qap QfB Qbu Qgb QcQN QcQM QaS Qey Qmi QN Qs7 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiJS {F}(en mid:state 64 F) (child:word 64):= (forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\ (forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k).
Lemma YiJT {F}(en mid:state 64 F)child(rec:word 64):YH child ->w2n rec<=w2n child -> (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory en a) -> (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->YiJS en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply YOe;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.
Lemma YiJU(en mid:T)child parent prev rest bs tx msg fence first: (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcG en p r) ->YiJS en mid child ->memaddrs mid=memaddrs en -> (forall low,YaJ low(globals en) ->YaJ low(globals mid)) ->Yfz en mid bs tx msg fence first -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YhL4 en mid p) ->pop_transfer en mid parent prev rest bs tx msg fence first/\ forall p r,List.In(p,r)rest ->forall b len,YeY mid p b len ->YeY en p b len.
Proof.
intros Pack(High&_)D Grow Pass Park.
destruct(Pack parent prev(or_introl eq_refl))as(Fr&Low&Full).
assert(Span:YUI en en mid parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(YfC en parent prev Full)as Pair.
destruct(Yf8p en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YLi en parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,YeY en p b len<->YeY mid p b len).
{ intros p r I b len.
destruct(Pack p r(or_intror I))as((_&Roof&_) &Base& (tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_&Order&_)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yl mid p 136=Yl en p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i[32;40;48;80] ->Yl mid tab i=Yl en tab i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
split;[exact(YDb mid en p tab b len(eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|exact(YDb en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.
Lemma YiJV(x en:T)root stack child rec parent prev rest bs tx msg fence first:nested_frames root stack((child,rec)::(parent,prev)::rest) ->YzI x((parent,prev)::rest) ->Yk4 x en ->pop_transfer x en parent prev rest bs tx msg fence first ->forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcG en p r.
Proof.
intros N Pack(High&_) (Full& (D&Grow&W&Park) &_)p r I.
destruct(Ymh _ _ _ _ _ N p r I)as(L&Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as<- <-;exact(YoF x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yf97 x en root stack0 parent prev rest hp NP(fun a b J=>Pack a b(or_intror J))H D Grow _(fun a b c len J=>Park a b J c len)p r I).
intros a A;apply High;change(w2n Yy)with scratchStart.
destruct(YaK _ _ _ NP)as(((P&_) &_) &_);lia.
Qed.
End QcQk.
Module QcQl.
Import Qae.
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
Import QcQY Qlu Qbh4 QbjV Q5D QbZ QbjY Qc04 QZ QT QU Qcs Qaa Qap QbAw QaG QQ QJ Qaj QFo QcQk Qey Qmi Qnc QN Qau Qby Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition publication_frame {F}(en mid:state 64 F)child message bs tx msg fence first(frames:list(word 64*word 64)):=forall x y rv hp len key,reached Qcs.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yac hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yl x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yl x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycb en x bs tx msg fence first ->Yav x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y ->Yl y msg 32=Yl x msg 32/\YiJS x y child/\Yfz x y bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->forall b len,YeY en p b len ->forall a,YD b len a ->memory y a=memory x a) /\ Yl y child 160=panSem.Word(n2w 0) /\Yav y.
Lemma YiJW(en mid:T)child message bs tx msg fence first frames:mapped en ->YF en child ->YH child ->Ycx en bs tx msg fence first frames ->Yav en ->returned_deposit en en mid child message ->publication_frame en mid child message bs tx msg fence first frames ->Yl mid msg 32=Yl en msg 32/\YiJS en mid child/\Yfz en mid bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->YhL4 en mid p) /\ Yl mid child 160=panSem.Word(n2w 0) /\Yav mid.
Proof.
intros M A Fr(owns&R&Seg)Links Ret Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgqN en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YW6 en c x child _ _ Fr Fee Heap)as Step.
destruct(YgqJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Pass:Ycb en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y4d en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(YtH en x bs tx msg fence first owns _ _ R Step Links)Body MG D B)as(Target& (Wy&Ky) &Reg&Park&Flag&L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold Yl in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Room&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply YOe;auto].
+intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(Yji y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
+split.
*intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
*split;[unfold Yl;now rewrite Mem|exact(YJH y mid MG D B L)].
Qed.
End QcQl.
Module QcQm.
Import QrY QcQb QrW QfZ QmG Qaz QcQj Qdv Qac.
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
Import QaD QZ QT Qcs Qan Qaa Qap QQ QJ QaU Q2c QcQl QcQa Qey QY QaJ QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Lemma YiJX {F}(start en mid z:state 64 F)result child message bs pl rows n bo arr tx log builder msg fence first frames:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(result,z) ->YiJM start(clock z) ->YiJI start ->w2n(YE bs)+59<=w2n tx ->YbC en log ->(exists floor,YbW bs tx log bo arr floor) ->YH child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Ycx en bs tx msg fence first frames -> (exists key,Yl en message 32=panSem.Word key/\ w2n child+280<=w2n(message+n2w 32)%w/\Yci en bs tx msg fence first key) ->publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names(floor&Before&Bo&Arr&Tx&_)Fr(sp&Sp&Bound)R(owns&Rt&Seg) (addr&Target&Above&Held)x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(YaP _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as Rx.
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:Ycv bs key \/Yci x bs tx msg fence first key)by(right;exact(Yca en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:Y0y bs tx msg fence first x y).
{ refine(YiJ9 bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv(clock z)Mx Rx Links Code Len Addr(Y6j start x M Base(reached_trans _ _ _ _ _ _ Reach At))Low Run Time _ _).
2:{ intros b u v w hash[->| ->]Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu&_&Pu&_) &_).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ At Hit))Low Gap(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx)Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(Yca x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu&_&Pu&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
refine(YiJC bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiJQ i j false bs pl rows n bo arr tx log builder msg fence first tab key value r Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*destruct Readable as[S|N];[now left|right].
exact(Yca u i bs tx msg fence first key Pi(Yca x u bs tx msg fence first key Pu N)).
*exact(Yl8 Qcs.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r(reached_trans _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(Yl8 Qcs.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _.
refine(YiJR x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w Mu Rx Lu Hash Q Before ltac:(lia)_ Slot T K V Body).
exact(Yl8 Qcs.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At Hit)Names). }
destruct E as(L&H&P&W&Records).
split;[exact(proj1 Records)|].
destruct(H sp(eq_trans Eq Sp))as(Mem&Keys&_).
destruct Fr as(Floor&Roof&_).
split.
- split;[intros q B;apply Mem;lia|intros k I;apply Keys;cbn in I|-*;tauto].
- split.
+intros Q T;exists Q;split;[exact(P Q T)|auto].
+split.
*intros p r I b size B q C;destruct(Seg p r I b size B)as(O&Lo).
exact(W owns(Pass owns Rt)b size O Lo q C).
*split;[|exact L].
rewrite<-Zero;unfold Yl;apply Mem;assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia.
Qed.
End QcQm.
Module Q9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjO QQ Qab QaS Qme QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiJY {F}(en sn mid:state 64 F):mapped en ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->memaddrs mid=memaddrs en/\ forall low,YaJ low(globals en) ->YaJ low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite<-(f_equal globals Eq:globals sn=globals en)in A.
refine(YGM YcH sn mid low _(proj1 Ms)_ _ _ A Run Logic.I);vm_compute;reflexivity.
Qed.
End Q9b.
Module QcQn.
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
Import QcQV QcQN QcQH Qey Qmi QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJZ(en mid:T)parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first -> (forall p r,List.In(p,r)rest ->forall b len,YeY mid p b len ->YeY en p b len) ->Y3Z en parent prev rest bs tx msg fence first ->YiIz en bs tx msg fence first ->Y3Z mid parent prev rest bs tx msg fence first/\ YiIz mid bs tx msg fence first.
Proof.
intros(Full& (_&_&Keep&_) &Pass&_)Back((owns&R&Seg) &Log) (X&RX&Bs&Tx&Msg).
destruct(YiIG en mid parent prev Full Keep)as(H&Slot&Tab&Vec).
split.
2:{ destruct(Pass X RX)as(Y&RY&Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:YeY en p b len).
{ destruct I as[E|I];[injection E as<- <-|exact(Back p r I b len Part)].
destruct Full as(tab&k&n&o&cap&z&w&Pub&_).
refine(YDb en mid parent tab b len Pub H _ Part).
intros i J;apply Tab;[now rewrite H|cbn in J;lia]. }
destruct(Seg p r I b len Old)as(O&Low);exact(conj(Sub _ _ O)Low).
- intros l data cap L D C Small Low.
rewrite(Vec l L 0(or_introl eq_refl))in D.
rewrite(Vec l L 16(or_intror eq_refl))in C.
rewrite Slot in L.
destruct(Log l data cap L D C Small Low)as(Above&Q&Rq&A).
destruct(Pass Q Rq)as(Y&RY&Sub).
split;[exact Above|exists Y;exact(conj RY(Sub _ _ A))].
Qed.
End QcQn.
Module QcQo.
Import QTR.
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
Import QN QT QJ Qav SiteTracker.
Import Qcu Qadp Qcs QtL.
Local Opaque evaluate Yi.
Local Example finish_lexical_closure:forallb(YaD YdDR YnL)(functions guestAst)=true/\ forallb(YaD(fun _=>false)YnL)(functions guestAst)=true/\ excludes_site(fun _=>false)YnL Qcs.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiJa {F}(en s:state 64 F):code en=Yi ->reached Qcs.finish_body en YeJ s ->lreach Qcs.finish_body en YeJ s.
Proof.
intros C At;destruct finish_lexical_closure as(M&G&R).
exact(YMt _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcQo.
Module QcQp.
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
Import Q1A Qup QcE QhD QZ QU Qcs QtL Qmt Qaa Qap QbJ QaG QaQ QQ QPW QAJ Qes QvD Qtl Qct QJ Qab QcQo QN SiteTracker Qa2 QdU QKP Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJb {F}(en:state 64 F)child parent:=YqF en child/\ (forall ds a,lreach Qcs.finish_body en YeJ ds ->memory ds=memory en ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp,Yn a hp/\w2n hp<=scratchStart).
Definition YiJc {F}(en:state 64 F)parent:=Yhs en parent/\Yl en parent 216=panSem.Word(n2w 0) /\ exists hp,Yn en hp/\w2n hp<=scratchStart.
Lemma YiJd {F}(start x en:state 64 F)child rec parent prev rest hp:Yb4 start x ->YaC x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->YH parent ->w2n child<=w2n parent ->Yn x hp ->w2n hp<=scratchStart ->Yk4 x en ->YiJc en parent.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&Park&_) (A&B&Ch) (Zero&_)Fr Above Ptr Limit(High&Keys&_&Grow).
pose proof(proj1 Ex)as(E&R&_&Pl).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->Yl en parent i=Yl x parent i).
{ intros i I;apply High;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(YfSl x en child parent prev rest Pl Above Pk _ _)).
+intros i I;apply Copy;cbn in I;lia.
+intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow(w2n hp) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit))))as(h&H&_&L).
exists h;exact(conj H L).
Qed.
Lemma YiJe {F}(en s v:state 64 F)child parent prev p empty:mapped en ->mapped s ->reached Qcs.finish_body en YeJ s ->YH child ->YH parent ->w2n child<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s=Yj(YfY en parent prev) ->YiJc en parent ->YiJb en child parent -> (p=YjW \/p=YlG) ->evaluate(p,s)=(None,v) ->forall i,Yn8 i ->Yl v parent i=Yl s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame(Pl&Zero&hp&Ptr&Lim) (Ready&Merge)Which Run.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal(@memaddrs _ _)Frame).
assert(Byte:be s=be en)by exact(f_equal(@be _ _)Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal(@globals _ _)Frame:globals s=globals(YfY en parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:Ya9 s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b&h&cap&fp&top&P).
exists b,h,cap,fp,top;unfold Yl;rewrite Mem,!K by discriminate;exact P. }
assert(Room:Yss s parent prev)by(left;unfold Yl;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:Yn s hp)by(unfold Yn;rewrite K by discriminate;exact Ptr).
refine(YfSe s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(Yfsn s a child parent Ms Ch Fc Fr Above(Yfso en s child Mem Dom Byte Ready)Call).
- refine(YfSf s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a(YiJa en s(proj1 M)At)Mem Call).
Qed.
End QcQp.
Module QcQq.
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
Import QcQk Qc0E Qc0F QZ Qap QfB QPW Qes Qtl Qab QcQn QcQp QcQV QcQN QcQU QCG Qmi QN Qa2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition deposit_effect {F}(en mid:state 64 F)child parent prev rest bs tx msg fence first:=YiJS en mid child/\ pop_transfer en mid parent prev rest bs tx msg fence first/\ forall p r,List.In(p,r)rest ->forall b len,YeY mid p b len ->YeY en p b len.
Lemma YiJf(en mid x:S)child parent prev rest bs tx msg fence first:YH child ->YH parent ->w2n child+280<=w2n parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->Yj x=Yj(YfY mid parent prev) ->YiJc en parent ->Yjb en parent ->YGe en parent prev ->Y3Z en parent prev rest bs tx msg fence first ->YiIz en bs tx msg fence first ->Yjb x parent/\YGe x parent prev/\YcG x parent prev/\ Yhs x parent/\Yl x parent 216=panSem.Word(n2w 0) /\ Y3Z x parent prev rest bs tx msg fence first/\YiIx x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap((High&Keys) &Transfer&Back)Eq((b&sp&cap&fp&top&W) &Z&_)Fit Log Res Roots.
destruct(YiJZ en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm&Root).
destruct(YiJ1 mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx&Own).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->Yl x parent i=Yl en parent i).
{ intros i I;unfold Yl;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold Yjb,Ybw;rewrite !Keep by lia;exact Fit|split].
- refine(YhLQ en x parent prev _ Log);intros;apply Keep;lia.
- split.
+refine(YoF en x parent prev Full(eq_trans(f_equal memaddrs Eq)D)_ _).
*intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Eq:globals x=globals(YfY mid parent prev)).
cbn[YfY set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;rewrite Mem;now apply Cells.
+refine(conj _(conj(eq_trans(Keep 216 ltac:(lia))Z)(conj Rx(Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(YfY mid parent prev)).
cbn[YfY set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
Qed.
End QcQq.
Module QcQr.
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
Import QaD QfL QbZ Qbgx QPW QeU QhV Qab QTe QaJ QN Qaz QaT Qae QcU Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJg {F}(en:state 64 F)bs tx msg fence first:=exists pl rows n bo arr log builder,Yff en bs pl rows n bo arr tx log builder msg fence first.
Lemma YiJh(en x:S)parent prev bs pl rows n bo arr tx log builder msg fence first:Yak en bs pl rows n bo arr tx log builder msg fence first ->Yav en ->w2n(YE bs)+59<=w2n tx ->Yj x=Yj(YfY en parent prev) ->YiJg x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=YfY en parent prev).
assert(U:Yav u).
{ intros b t B T;unfold u,YfY in B,T;cbn[set_global set_globals globals]in B,T;rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yn en h ->Yn u h).
{ intros h H;unfold Yn,u,YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(Yh6 en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(Yh6 en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya0 u x bs tx msg fence first Eq O(proj1(YgkL en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(Yu6 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc u x Eq U)Gap).
- split.
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End QcQr.
Module QcQs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbcW QbZ Qc0E Qc0F QZ Qap QfB QaG QQ Qtl Qct QcQQ QcQR QcQS QcQM QcQP QCG Qmi QN Qa2 QbcV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Lemma YiJi(x s t:S)ev rec rest r hp:mapped s ->YH ev ->Ya9 s ev rec ->Yn s hp ->w2n hp<=scratchStart ->Yjb s ev ->YGe s ev rec ->YcG s ev rec ->YiIr x s rest -> (forall p q,List.In(p,q)rest ->forall b len,YeY x p b len ->w2n b+len<=scratchStart) ->evaluate(YJJ,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUI x s t ev rest/\forall bs tx msg fence first,Ycb s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act&Cur& (empty&Emp) &Stack).
destruct(YgYc s t r ev empty(proj1 M)Act Emp Run Flow M)as(u&z&Mu&G&Du&Bu&Clear&Push&End).
assert(Slots:forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yl u ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J;apply YfSA;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:Ya9 u ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:Yjb u ev)by(unfold Yjb,Ybw in*;rewrite !Slots by tauto;exact Fit).
assert(Lu:YGe u ev rec)by(refine(YhLQ s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(YiIi s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(YiIl ev rec a i Fr A);cbn in I;lia. }
pose proof(YiIo x s u ev rec rest hp Fr Full Ptr Hi Old(YiIk s u ev rec Pre))as Span.
destruct(YiIq x s u z[Var Local(strlit "av")]ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)as(Heap& (D&Grow&W&Park) &Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold YUI;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z), (f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(Yfr s z t);[apply(Yfr s u z)|].
+exact(proj2(proj2(proj2 Pre))_ _ _ _ _).
+apply Pass.
+exact(Ya0 z t _ _ _ _ _ End).
Qed.
End QcQs.
Module QcQt.
Import Qaa QZ.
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
Import QbZ QI8 Qc0J Qbbt QCd QU QDD QXI QzB Qmt Qap QfB QrX QUO QQ QAJ Qtl QcQs QcQT QcQS QcQM Qey Qmi QN Qau QbAX QbcV Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJj(s c:T)child ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YV9 s ev rec ->YcG s ev rec ->Ycx s bs tx msg fence first[(ev,rec)] ->Ykl s bs tx msg fence first ev ->evaluate(Ydt,s)=(None,c) ->Yl c msg 32=Yl s msg 32/\YV9 c ev rec/\YcG c ev rec/\ exists hp stop,Yn s hp/\Yn c stop/\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
destruct(Yf74 s c h M Ptr Al Limit Run)as(stop&H&_&Span).
change(w2n h<=scratchStart)in Limit.
destruct(YfzT s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia)Space)as(Log&Base).
pose proof(YgWf s c child ev rec bs pl rows n bo arr tx log builder msg fence first[(ev,rec)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold Yl;apply W;left;left;left;left;right;right;left.
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(YhLZ s c ev rec h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(YiIu s c ev rec Ready(pre_keys Ydt s c None(proj1 M)ltac:(cbn;tauto)Run)_ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.
Lemma YiJk(s t:T)p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YV9 s ev rec ->YcG s ev rec ->Ycx s bs tx msg fence first((ev,rec)::rest) ->Ykl s bs tx msg fence first ev -> (p=YlG \/p=YxR) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t msg 32=Yl s msg 32/\YiIT s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full(owns&R&Seg)Space Which Run Flow.
assert(Arms:exists tail,p=Seq Ydt tail/\(tail=YuE \/tail=YJJ)).
{ destruct Which as[->| ->];[exists YuE|exists YJJ];split;auto;reflexivity. }
destruct Arms as(tail& -> &Cases).
destruct(Yqn Ydt tail _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
assert(Chain:Ycx s bs tx msg fence first[(ev,rec)]).
{ exists owns;split;[exact R|];intros p q[Eq|[]];apply(Seg p q);now left. }
destruct(YiJj s c child ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch I Ready Full Chain Space Merge)as(Target& (St&Fit&Log&Zero) &Fc&hp&top&Ptr&H&Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,YeY s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h&_&_&_&Hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:YiIr s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold YD in A.
exists top;split;[exact H|change(w2n Yy)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,YeY s p b len ->w2n b+len<=scratchStart)by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(YI _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\YUI s c t ev rest/\forall bs tx msg fence first,Ycb c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(YiIs s c t YuE ev rec rest r top(or_intror eq_refl)Mc Fr Low Room St H(proj2 Span)Zero Fit Log Fc Old Roof Tail Flow).
- exact(YiJi s c t ev rec rest r top Mc Fr St H(proj2 Span)Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap&End&Pass).
split.
{ pose proof R as(h&_&_&_&P&_&_&_&_&_&MF&FH&_).
unfold Yn in P;rewrite Ptr in P;injection P as<-.
rewrite<-Target;unfold Yl;apply Heap;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _(conj End(conj _(Pass _ _ _ _ _)))))))).
- unfold YUI;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End QcQt.
Module QcQu.
Import SiteTracker.
Import Qcu.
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
Import asm.
Import panLang.
Import QZ QU QPO QjO Qcs QtL Qco Qc8 Qtb QPW QJ Qab Qbv QN.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Local Opaque Yi.
Lemma YiJl {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->exists x u,eval s e=Some x/\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yj t=Yj u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
  Theorem YiJm {F} (s t:state 64 F)child rec parent previous msg result:code s=Yi -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous(n2w 2)msg ->evaluate(finish_body,s)=(Some result,t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->exists en mid,lreach finish_body s YcH en/\ Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")msg/\ evaluate(YcH,en)=(None,mid) /\ Yl mid rec 8=panSem.Word previous/\ exists u last,reached finish_body s YeJ u/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg/\ Yj u=Yj(YfY mid parent previous) /\ evaluate(YeJ,u)=(Some result,last) /\ Yj last=Yj t/\ Ya u(strlit "child_mark")(load_table(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(load_table(memory s)rec 56).
Proof.
intros Code Flow Rec Child(Parent&Prev&Kind&Msg)E Out.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
pose proof(SiteTracker.lr0 finish_body s)as Path.
destruct(YiJl _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YiJl _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YiJl _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YiJl _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybx s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybx s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybx s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybx s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YiJl _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Site:lreach finish_body s YcH entry)by(exact(lrs _ _ _ _ _ _ Path(l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with YcH in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(YcH,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v& ->)|(v& ->)].
- exact(YbMk _ creation_prefix_returns _ _ _ Pre).
- exact(Yf28 entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).
pose proof(reached_child _ _ _ _ _ _(Y8 _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Yl4(strlit "rec")YcH eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Yl4(strlit "parent")YcH eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbO7 _ _ _ rest mid _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbO7 _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>pose proof(proj2(Yb6j ds last _(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Code)Dispatch))as G;assert(DoneFrame:Yj t=Yj last)by congruence;pose proof(f_equal(@globals 64 _)DoneFrame:globals t=globals last)as DoneG;rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>exact(YlY _ _ _ _(QU.Ybj ps _ _(n2w 8)Rm)Read)end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Yl4 key YcH eq_refl _ _ _ Pre I)end;unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcQu.
Module QcQv.
Import SiteTracker.
Import Qbv QbS4.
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
Import QcQu QZ QU QTf QjO Qcs QtL Qc8 QaG QQ QPW Qac QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJn {F}(en s:state 64 F)child rec parent prev(kind:word 64)message:= (kind<>n2w 2/\Yj s=Yj(YfY en parent prev) /\ Ya s(strlit "out_start")(load_table(memory en)rec 72) /\ Ya s(strlit "out_size")(load_table(memory en)rec 80)) \/ (kind=n2w 2/\exists sn mid,lreach Qcs.finish_body en YcH sn/\Yj sn=Yj en/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcH,sn)=(None,mid) /\Yl mid rec 8=panSem.Word prev/\ Yj s=Yj(YfY mid parent prev)).
Lemma YiJo(x s:S)parent prev empty:Yj s=Yj(YfY x parent prev) ->FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(YfY x parent prev)).
cbn[YfY set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.
Lemma YiJp(en z:S)child rec parent prev kind message result empty:mapped en ->YF en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yju en rec parent prev kind message -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->exists s last,reached Qcs.finish_body en YeJ s/\ YF s parent/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\ Ya s(strlit "child")child/\Ya s(strlit "kind")kind/\Ya s(strlit "msg")message/\ FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\ YiJn en s child rec parent prev kind message/\ evaluate(YeJ,s)=(Some result,last) /\Yj last=Yj z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YiJm en z child rec parent prev message result(proj1 M)Flow R A Link Run Keep)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Slot&s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+apply(YiJo mid s parent prev empty Frame).
rewrite(YdzB sn mid None(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path)))Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z en z child rec parent prev kind message result OK R A Link NC Run)as(s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_&_&_&_&Off&Size&_).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj(YiJo en s parent prev empty Frame Empty)(conj(or_introl(conj NC(conj Frame(conj Off Size))))(conj Call End))))))))).
Qed.
End QcQv.
Module QcQw.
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
Import Qlu QbZ Qbgx QKh QZ QIv QPW QwM Qab QcQM QaS Qmi QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiJq(en x v:T)child parent prev rest bs tx msg fence first:Yj x=Yj(YfY en parent prev) ->YiIT x v child parent prev rest bs tx msg fence first ->YiIT en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,YaJ low(globals en) ->YaJ low(globals x)).
{ intros low(h&Ptr&Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(YfY en parent prev)).
cbn[YfY set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,Yfz x t bs tx msg fence first ->Yfz en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(Ya0 _ _ bs tx msg fence first Frame).
exact(proj1(YgkL en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,YeY en p b len ->YeY x p b len).
{ unfold YeY,Yl;now rewrite Mem. }
assert(Span:forall u,YUI x x u parent rest ->YUI en en u parent rest).
{ intros u(D&Grow&Words&Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite<-Mem;apply Words.
unfold YeP,Yzu,YTO,Yl;now rewrite Mem.
- intros p r I b len L q Q;rewrite<-Mem;exact(Park p r I b len(Rel p b len L)q Q). }
destruct Paths as[(H&R)|(u&z&pl&rows&n&bo&arr&log&builder&M&C&Idx&Run&H& (D&G&W&P) &R&Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _(conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len(Rel p b len L))))).
Qed.
End QcQw.
Module QcQx.
Import QcQq QcQr QcQV Qa2 Qc0E Qc0F.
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
Import QhD Qb2 QZ QU QXI Qap QfB QaG QQ QPW QAJ QvD Qab QcQT QcQp QcQN QcQt QcQU QcQM QcQv QcQw QCG QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJr {F}(en x:state 64 F) (kind:word 64) (p:prog 64)child parent prev(rest:list(word 64*word 64))bs tx msg fence first:=kind=n2w 2 ->exists mid,Yj x=Yj(YfY mid parent prev) /\ Yl mid msg 32=Yl en msg 32/\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=YjW/\YqF mid child/\Ybi mid child msg) \/ ((p=YlG \/p=YxR) /\YiJg x bs tx msg fence first)).
Lemma YiJs(en s x v:S)child rec parent prev rest bs tx msg fence first kind message empty p o:mapped x ->YH child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->YiJn en s child rec parent prev kind message ->Yj x=Yj s ->Ya x(strlit "child")child ->YiJc en parent ->YiJb en child parent -> (p=YjW \/p=YlG \/p=YxR) ->evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Yjb en parent ->YGe en parent prev ->YcG en parent prev ->Y3Z en parent prev rest bs tx msg fence first ->YiIz en bs tx msg fence first ->Ybi en child msg -> (forall u:S,Yj u=Yj(YfY en parent prev) ->YiJg u bs tx msg fence first) ->YiJr en x kind p child parent prev rest bs tx msg fence first ->Yl v msg 32=Yl en msg 32/\YiIT en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,Yj x=Yj(YfY mid parent prev) /\ Yl mid msg 32=Yl en msg 32/\ deposit_effect en mid child parent prev rest bs tx msg fence first/\ ((p=YjW/\YqF mid child/\Ybi mid child msg) \/ ((p=YlG \/p=YxR) /\YiJg x bs tx msg fence first))).
{ destruct Switch as[(_&A&_)|(K&_)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x(eq_trans Eq A)))]. }
destruct Middle as(mid&Sw&Target&Effect&Arms).
destruct(YiJf en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero& (Chain&Space) &Owned).
assert(Ready:YV9 x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YF in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YF;now rewrite G. }
assert(Body:Yl v msg 32=Yl x msg 32/\YiIT x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad&R&L)|(Good&Success)].
- pose proof(YoC mid x child msg(f_equal memory Sw)L)as Links.
pose proof(Yfso mid x child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_& (hp&_&_&_&Ptr&_&Hi&_) &_).
subst p;exact(YiIy x v child parent prev rest o hp bs tx msg fence first M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl&rows&n&bo&arr&log&builder&H).
exact(YiJk x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first M Fr Gap Ch(conj(proj1 Ready)H)Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final&Body).
split;[rewrite Final,<-Target;unfold Yl;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(YiIY en mid v child parent prev rest bs tx msg fence first(proj1(proj2 Effect)) (YiJq mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End QcQx.
Module QcQy.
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
Import Qa4 QzB Qaa Qap Qcf QbI QaG QQ QJ QcQP QpW QN QSh QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiJt(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->evaluate(Yj3,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
refine(YiIi s t ev rec Dom Be _ _).
- intros k I;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ I)s t _(proj1 M)Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.
Lemma YiJu(s t:S)ev rec:mapped s ->w2n rec+104<=w2n ev ->Yyr s scratchStart(w2n rec) ->evaluate(YtP,s)=(None,t) ->YH ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YiIi s t ev rec Dom Be _ _).
- intros k I;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)s t _(proj1 M)Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(YdeT s t scratchStart(w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcQy.
Module QcQz.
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
Import QbxT QZ QCd Qag QU QXI Qcu Qcs QtL QzB Qmt Qap QaG QL2 QQ QAJ QvD QJ Qab QcQO QcQy QcQP QN QCo QSh QcL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiJv(en s last:S)result parent prev kind child empty:mapped s ->YF s parent ->Ya s(strlit "kind")kind ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcs.finish_body en YeJ s ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) -> (kind<>n2w 2 ->forall p v,(p=YjW \/p=YlG) ->evaluate(p,s)=(None,v) ->Yyr v scratchStart(w2n prev)) ->exists p x v o,Yj x=Yj s/\Ya x(strlit "child")child/\ ((kind=n2w 2/\((Yl s child 160<>panSem.Word(n2w 0) /\p=YjW) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YxR))) \/ (kind<>n2w 2/\x=s/\(p=YjW \/p=YlG))) /\ reached Qcs.finish_body en p x/\evaluate(p,x)=(o,v) /\ (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(Yj4,s)=(r,t) /\ ((r=None/\evaluate(Yj3,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yj4 Yj3,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(YnA Yj3 ltac:(unfold Ynh;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> &Release&_)|(_& -> &_)].
- assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YiJt t last parent prev _(YI _ _ _ _ Prefix M)Fr Ev Release).
- exact(YiIg last last parent prev Fr Low Gap(YiId last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YhGu Qcs.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(YiIh v t last parent prev(YiIg v t parent prev Fr Low Gap(YiId v t parent prev Frame))Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjW \/p=YlG) /\reached Qcs.finish_body en p s/\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjW;split;[now left|];split;assumption.
- exists YlG;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Site&Arm).
exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Site&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj(or_introl eq_refl)_)))))).
exact(YiIh u t last parent prev(YiJu u t parent prev(YI _ _ _ _ Pick M)Gap(Range p u Which Arm)Run Fr)Tail).
Qed.
End QcQz.
Module QcR0.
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
Import Qup QcE QZ Qag QU Qcu Qaa Qap QbJ QaG Qtb QaQ QQ QPW QAJ QvD Qab Qbv Q4H QN QSh Qa2 QdU QKP Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example arms_keep_ev:keeps_key(strlit "ev")YnL YjW=true/\keeps_key(strlit "ev")YnL YlG=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YiJw {F}(en:state 64 F)parent prev rec:=buffer_below_rec en parent prev/\ (load_table(memory en)rec 80=n2w 0 \/w2n(load_table(memory en)rec 72)+w2n(load_table(memory en)rec 80)<=w2n(load_table(memory en)parent 32)).
Lemma YiJx {F}(start x en:state 64 F)child rec parent prev rest:Yb4 start x ->YaC x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->YH parent ->Yk4 x en ->YiJw en parent prev rec.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&_&_&upper&Ptr&Buffers) (A&B&Ch) (_&_&Window)Low Fr(High&_).
pose proof(proj1 Ex)as(E&R&_).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(Yfzd _ _ _ _ _ _ _ Buffers)as(Lo&Size&Fit&Top&_).
destruct Ex as((_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&_&P&_&Le&End) &_).
rewrite P in Ptr;injection Ptr as<-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_&ChildEnd&_);change scratchEnd with 2965299200 in ChildEnd.
change(w2n Yy)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->load_table(memory en)p i=load_table(memory x)p i).
{ intros p i H I;unfold load_table;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YiJw,buffer_below_rec;rewrite !Keep by(auto||lia);split;[lia|exact Window].
Qed.
Lemma YiJy {F}(en s v:state 64 F)parent prev rec p:mapped s ->YH parent ->YF s parent ->YiJw en parent prev rec ->Yj s=Yj(YfY en parent prev) ->Ya s(strlit "out_start")(load_table(memory en)rec 72) ->Ya s(strlit "out_size")(load_table(memory en)rec 80) -> (p=YjW \/p=YlG) ->evaluate(p,s)=(None,v) -> (forall i,Yn8 i ->Yl v parent i=Yl s parent i) ->Yyr v scratchStart(w2n prev).
Proof.
intros M Fr Act(Below&Window)Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Eq).
assert(Fields:forall i,Yn8 i ->Yl v parent i=Yl en parent i)by(intros i I;rewrite(Bv i I);unfold Yl;now rewrite Mem).
pose proof(YI _ _ _ _ Arm M)as Mv.
assert(Ev:YF v parent).
{ unfold YF in*;rewrite<-Act.
destruct Which as[->| ->];[exact(Yao _ _(proj1 active_writer_table)(YjW,s)(proj1 M)(proj1 arms_keep_ev)None v Arm) |exact(Yao _ _(proj1 active_writer_table)(YlG,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(Yl4 key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(YfSj v parent prev(load_table(memory en)rec 80) (load_table(memory en)rec 72)Mv Fr Ev(YfSh en v parent prev Fields Below)).
+unfold Ya;rewrite Words by auto;exact Size.
+unfold Ya;rewrite Words by auto;exact Off.
+destruct Window as[Z|Fit];[now left|right;right].
unfold load_table;unfold Yl in Fields;rewrite Fields by(unfold Yn8;auto);exact Fit.
Qed.
End QcR0.
Module QcR1.
Import SiteTracker.
Import QcQk Q9b Qmi Qau Qlu Qcp QcQq QhD QjO QcQr Qb2 QPW QcQV QCG Qc0E QfB QcQx.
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
Import QuE QZ QU QXI Qcs QtL Qc8 Qap QbJ QQ QAJ QvD Qac QJ Qab QcQO QcQz QcQp QcR0 QcQM QcQv QcQP QN QSh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJz {F}(en z:state 64 F)child rec parent prev rest bs tx msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->YaC en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yju en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcH,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev ->Yl mid msg 32=Yl en msg 32/\ (YiJS en mid child/\ Yfz en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY en p b len ->forall a,YD b len a ->memory mid a=memory en a)) /\ (Yl mid child 160<>panSem.Word(n2w 0) ->Ybi mid child msg) /\ (Yl mid child 160=panSem.Word(n2w 0) ->Yav mid).
Lemma YiK0(en z:S)child rec parent prev rest bs tx msg fence first result empty:mapped en ->YaC en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->YH child ->w2n child+280<=w2n parent ->YiJc en parent ->YiJb en child parent ->Yjb en parent ->YGe en parent prev ->YcG en parent prev ->Y3Z en parent prev rest bs tx msg fence first ->YiIz en bs tx msg fence first ->Ybi en child msg -> (forall u:S,Yj u=Yj(YfY en parent prev) ->YiJg u bs tx msg fence first) -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\YcG en p r) -> (forall mid:S,Yfz en mid bs tx msg fence first ->Yav mid ->forall u:S,Yj u=Yj(YfY mid parent prev) ->YiJg u bs tx msg fence first) -> (forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->YqF mid child) ->YiJw en parent prev rec ->YiJz en z child rec parent prev rest bs tx msg fence first ->exists v,(Yl v msg 32=Yl en msg 32/\YiIT en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,Yju en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiJp en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=YjW \/p=YlG) ->evaluate(p,s)=(None,v) ->Yyr v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJy en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size Which Done(YiJe en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJv en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=YjW \/p=YlG \/p=YxR)by tauto.
exists v;split.
{ exact(YiJs en s x v child rec parent prev rest bs tx msg fence first kind message empty p o(path_mapped _ _ _ _ M Path)Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0 ltac:(intro Two;subst kind;destruct Switch as[(Ne&_)|(_&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)]; [exact(False_rect _(Ne eq_refl))|];destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)as(Target& (High&Pass&Park) &Fail&Success);destruct(YiJY en sn mid M F Pre)as(Dom&Grow);pose proof(conj High(YiJU en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];assert(E160:Yl s child 160=Yl mid child 160)by(unfold Yl;now rewrite(f_equal memory Sw:memory s=memory mid));destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)]; [left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]] |right;split;[now right|apply(Lookup mid Pass);[apply Success;now rewrite<-E160|exact(eq_trans Eq Sw)]] |exact(False_rect _(Ne eq_refl))])). }
exact(YiIh v last z parent prev Tail(YiIg last z parent prev Fr Low Gap(YiId last z parent prev(eq_sym End)))).
Qed.
End QcR1.
Module QcR2.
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
Import Qbh3 Q3q Q5D Qb2 QZ Qaa Qap QFo Qnc QaR QN Qau Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiK1(s t:T)child bs tx msg fence first owns:YH child ->YNo s t child ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\ (forall b len,owns b len ->forall a,YD b len a ->memory t a=memory s a) /\ (Yav s ->Yav t) /\ (Ybi s child msg ->Ybi t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G&D&B&Outside).
pose proof(Ygkq _ _ _ Fc Change)as W.
pose proof R as(h&_&_&_&H&Al&Max&_&_&_&Msg&Top&_&_&_&_&_&_&_&Fit).
split;[exact(Yji s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a(_&End);destruct(Fit _ _ O)as(_&_&Bound);apply W;lia.
- split.
+refine(YtH s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+assert(Safe:Ygkw s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(Ygl6 s t child child Safe Fc(or_introl eq_refl)msg _).
intros i I;unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcR2.
Module QcR3.
Import Qb9U Qb2 Qam QZ QcKa QaG.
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
Import QfL Qb55 Qb9S QbZ Qup Qas Qdz QU Qdv QUD QazL QBm Qap QbJ QnT QQ QCW Qab Qb9T Qk4 QcQN QcQM Qmi QjJ QN Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiK2(e last:T):witer journal_guard journal_body e last ->last=e \/exists snap count,Ya e(strlit "snap")snap/\ FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(Yapn e v Guard Nonzero)|exact Done].
Qed.
Theorem YiK3(start x mid ep en:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaC x child rec((parent,prev)::rest) ->Yv2 start x ->Ytn x bs tx msg fence first ->YH parent ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)rest ->YH p) ->Yav x ->YbW bs tx log bo arr floor ->Yj mid=Yj x ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep -> (forall snap count,Yl x child 160<>panSem.Word(n2w 0) ->Yl x rec 24=panSem.Word snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY x p b len ->YGC x tx log b len)) ->Yl en msg 32=Yl x msg 32/\Yav en/\ Ycb x en bs tx msg fence first/\ (YH child ->Ybi x child msg ->Ybi en child msg) /\ Yk4 x en/\ pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:Yj en=Yj x ->Yl en msg 32=Yl x msg 32/\Yav en/\ Ycb x en bs tx msg fence first/\ (YH child ->Ybi x child msg ->Ybi en child msg) /\ Yk4 x en/\ pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold Yl;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(Ycc x en Eq Links)|].
split;[exact(Ya0 x en _ _ _ _ _ Eq)|].
split;[intros _;exact(YoC x en child msg(f_equal memory Eq))|].
split;[exact(Ynq x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiIZ x en parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older(Ynq x en Eq)(Ya0 x en _ _ _ _ _ Eq)_).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
destruct(classical_dec(Yl x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:YF mid child)by(unfold YF;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:Yl mid child 160=panSem.Word(n2w 0))by(unfold Yl;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(Yi0s mid ep child(proj1 Mm)Act Flag Call);exact Mid. }
destruct(Y9Y mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:Yj e=Yj x)by(now rewrite Fe,Mid).
assert(Ye:Yj en=Yj last)by(now rewrite End,Fl).
destruct(YiK2 e last W)as[Eq|(snap&count&S&N&Lt)].
+apply Frame;now rewrite Ye,Eq,Xe.
+unfold Ya in Snap,S;rewrite Snap in S;injection S as<-.
change(eval mid YeYR=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(YlY _ _ _ _(YdQ mid _ rec 24 Cur)Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
destruct(YNj e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Xe Links)Bounds(Y8G x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)W)as(_&LastLinks&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yl a msg 32)Xe:Yl e msg 32=Yl x msg 32).
rewrite(f_equal(fun a=>Yl a msg 32)Ye:Yl en msg 32=Yl last msg 32).
exact(Yf2g e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(Y8G x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)Groups 32 ltac:(lia)). }
split;[exact(Ycc last en Ye LastLinks)|].
split;[exact(Yfr x e en _ _ _ _ _(Ya0 x e _ _ _ _ _ Xe) (Yfr e last en _ _ _ _ _ Move(Ya0 last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(YoC last en child msg(f_equal memory Ye)).
exact(Yf2h e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child(Y8G x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)High Groups Fc(YoC x e child msg(f_equal memory Xe)L)). }
split;[exact(YpL x e en(Ynq x e Xe)(YpL e last en High(Ynq last en Ye)))|].
refine(YiIa start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older(YpL x e en(Ynq x e Xe)(YpL e last en High(Ynq last en Ye))) (Yfr x e en _ _ _ _ _(Ya0 x e _ _ _ _ _ Xe) (Yfr e last en _ _ _ _ _ Move(Ya0 last en _ _ _ _ _ Ye)))_ _).
*apply(YesH x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,Yn e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold Yn in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound(Qb55.YesE x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
*intros p r Old b len Part.
destruct Live as(rn&prior&L&R).
destruct Own as(owns&Rt&Seg).
exact(Yf2b x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ L R))Rt(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)) (Sep p r Old b len Part) (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QcR3.
Module QcR4.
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
Import QfL QbXh Qb55 Qb9S QbZ Qup Qc04 Qas Qb2 QZ QU Qdv QjO QBm QzU Qap QnT QQ Qab Qb9T QcR3 Qb9U Qey Qmi QjJ QN Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QaR Qau.
Lemma YiK4(origin x e last y:T)bs pl rows n bo arr tx log buf address msg fence first(frames:list(word 64*word 64)):Yj e=Yj x ->Yj y=Yj last ->Ysf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first -> (exists owns,Y7 x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeY origin p b len ->owns b len) ->YLa e last log -> (forall p r,List.In(p,r)frames ->forall b len,YeY origin p b len ->YGC x tx log b len) ->forall p r,List.In(p,r)frames ->forall b len,YeY origin p b len ->forall q,YD b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live(owns&R&Seg)Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(Yerz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof(Yf2b x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)L R O(Sep p r I b len Part) (fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len O)as(Base&Size&Roof).
assert(Bound:forall hp,Yn e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yn in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as<-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound(Qb55.YesE x e _ _ _ _ Xe G))q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.
Lemma YiK5(origin x y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yav x ->YbW bs tx log bo arr floor ->Ybi x child msg -> (exists owns,Y7 x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeY origin p b len ->owns b len) -> (exists e last,Yj e=Yj x/\witer journal_guard journal_body e last/\Yj y=Yj last) -> (forall e last snap count,Yj e=Yj x ->witer journal_guard journal_body e last ->Yj y=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeY origin p b len ->YGC x tx log b len) ->Yl y msg 32=Yl x msg 32/\Yk4 x y/\Ycb x y bs tx msg fence first/\ Ybi y child msg/\(forall p r,List.In(p,r)frames ->forall b len,YeY origin p b len ->forall q,YD b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res(e&last&Xe&W&Ye)Seed.
destruct(YiK2 e last W)as[Same|(snap&count&S&N&Lt)].
- assert(F:Yj y=Yj x)by(now rewrite Ye,Same,Xe).
split;[unfold Yl;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(Ynq x y F)(conj(Ya0 x y _ _ _ _ _ F) (conj(YoC x y child msg(f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
pose proof(Y8G x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YNj e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yl a msg 32)Xe:Yl e msg 32=Yl x msg 32).
rewrite(f_equal(fun a=>Yl a msg 32)Ye:Yl y msg 32=Yl last msg 32).
exact(Yf2g e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(YpL x e y(Ynq x e Xe)(YpL e last y High(Ynq last y Ye)))|].
split;[exact(Yfr x e y _ _ _ _ _(Ya0 x e _ _ _ _ _ Xe) (Yfr e last y _ _ _ _ _ Move(Ya0 last y _ _ _ _ _ Ye)))|].
split.
+apply(YoC last y child msg(f_equal memory Ye)).
exact(Yf2h e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child Le High Groups Fc(YoC x e child msg(f_equal memory Xe)Ch)).
+exact(YiK4 origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.
Lemma YiK6(x sn y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yav x ->YbW bs tx log bo arr floor ->Ybi x child msg ->Ycx x bs tx msg fence first frames ->Yj sn=Yj x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yl x child 160<>panSem.Word(n2w 0) ->evaluate(YcH,sn)=(None,y) -> (forall e last snap count,Yj e=Yj x ->witer journal_guard journal_body e last ->Yj y=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeY x p b len ->YGC x tx log b len) ->Yl y msg 32=Yl x msg 32/\Yk4 x y/\Ycb x y bs tx msg fence first/\ Ybi y child msg/\(forall p r,List.In(p,r)frames ->YhL4 x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
assert(Err:Yl sn child 160<>panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgNY sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns&R&Seg).
exact(YiK5 x x y child bs pl rows n bo arr tx log buf msg fence first floor frames M Fc Links Bounds Ch(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye))))Seed).
Qed.
End QcR4.
Module QcR5.
Import Qad Qaa Qbh3.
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
Import Qbh3 Q2k Qb9S Q3q Q5D QbZ Qc04 Qas Qb2 QZ QT QU QPO Qdv Q5Z QD7 QWF QBm Qap QaG Qtb QnT QQ Qab QcQk QcR2 QcR4 Qey Qmi QjJ QN Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiK7(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yav s ->YbW bs tx log bo arr floor ->Ybi s child msg ->Ycx s bs tx msg fence first frames ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last -> (forall u,evaluate(Y1u,h)=(None,u) ->evaluate(Ygko,u)=(None,last) ->forall e w snap count,Yj e=Yj h ->witer journal_guard journal_body e w ->Yj u=Yj w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)frames ->forall b len,YeY s p b len ->YGC h tx log b len) ->Yl t msg 32=Yl s msg 32/\YiJS s t child/\Ycb s t bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->YhL4 s t p) /\ Yl t child 160<>panSem.Word(n2w 0) /\Ybi t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch(owns&R&Seg)Pre Run Caught Err Handler End Seed.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiK1 s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YiK5 s h u child bs pl rows n bo arr tx log buf msg fence first floor frames Mh Fr(Lh Links)Bounds(Chh Ch) (ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (Ygks h u Mh Restore)(Seed u Restore Tail))as(Target&High&Move&Child&Park).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct(YiK1 u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
split.
{ pose proof R as(hp&_&_&_&_&_&Lim&_&_&_&Room&Top&_).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by(rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Lim;lia).
unfold Yl in Target|-*;now rewrite(Ygkq _ _ _ Fr Change _ Below),Target,(Ygkq _ _ _ Fr Fee _ Below). }
split.
- destruct(Ygky s h u t child Fee High Change)as(H&K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply YOe;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+intros O Q;exact(proj1(YiK1 u t child bs tx msg fence first O Fr Change(Move O(proj1(YiK1 s h child bs tx msg fence first O Fr Fee Q))))).
+split.
*intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
*split;[|exact(Ct Child)].
unfold Yl;rewrite(f_equal memory End:memory t=memory last);unfold Yl in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End QcR5.
Module QcR6.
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
Import Qbh3 Qb9S QZ Qdv QBm Qaa Qap Qpl Qnc QN Qat Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiK8(x y:T)child bs pl rows n bo arr tx log address builder msg fence first floor:YH child ->YNo x y child ->YbW bs tx log bo arr floor ->Ysf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->Ysf y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first/\ forall b len,YGC x tx log b len ->YGC y tx log b len.
Proof.
intros Fr C(Before&After&Bo&Arr&_)Live.
pose proof C as(G&D&B&_).
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(Ygkq _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YeYY x y h h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Live _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)Before ltac:(lia)).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yn in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeYW x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Seg(Lo&Hi);symmetry;apply Keep;pose proof(YSc y h r c k Ready Seg);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yl in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcR6.
Module QcR7.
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
Import Qlu Qb9S Qas Qb2 QZ QU Qdv QjO Qcs QBm Qc8 Qap QbJ QnT QQ Qtl Qab QcR1 QcQk QcR4 Qey Qmi QjJ QN Qau SiteTracker Qcp Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiK9 {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->YaC en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yju en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcH,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev -> (Yl en child 160=panSem.Word(n2w 0) ->Yl mid msg 32=Yl en msg 32/\ (YiJS en mid child/\ Yfz en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY en p b len ->forall a,YD b len a ->memory mid a=memory en a)) /\ (Yl mid child 160<>panSem.Word(n2w 0) ->Ybi mid child msg) /\ (Yl mid child 160=panSem.Word(n2w 0) ->Yav mid)) /\ (Yl en child 160<>panSem.Word(n2w 0) -> (forall e last snap count,Yj e=Yj en ->witer journal_guard journal_body e last ->Yj mid=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY en p b len ->YGC en tx log b len)).
Lemma YiKA(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped en ->YH child ->Yav en ->YbW bs tx log bo arr floor ->Ybi en child msg ->Ycx en bs tx msg fence first((parent,prev)::rest) ->YiK9 en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJz en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
destruct(classical_dec(Yl en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(YiK6 en sn mid child bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc Links Bounds Ch Res Eq K C NZ Pre(Fail NZ))as(Target& (High&Keys&_) &Move&Child&Park).
split;[exact Target|].
split.
- split.
+split.
*intros a A;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia.
*intros k I;apply Keys;cbn in I|-*;tauto.
+split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite<-Z;unfold Yl;symmetry;apply High.
change(w2n Yy)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End QcR7.
Module QcR8.
Import QiV QrY QrW Qaz.
Import SourceSemantics Parameters.
Import QcQm QG Qan QaJ.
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
Import Qbh3 Q8L Qbh4 Q2k Qb9S Qas Qb2 QZ QT QU QPO Qdv QD7 QjO Qcs QBm Qc8 Qap QbJ QnT QQ QJ Qab QcR1 QcR5 QcQl QcR6 QcR7 Qey Qmi QjJ QN SiteTracker Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiKB {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty, ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->YaC en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yju en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcH,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev -> (Yl en child 160=panSem.Word(n2w 0) -> (forall d done err h last,reached Qcs.finish_body en(Yh guestFn_create_finish)d ->Ya d(strlit "child")child ->Ya d(strlit "msg")message ->Yj d=Yj en ->evaluate(Yh guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->reached Qcs.finish_body en Yf27 h ->Yj h=Yj done ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj mid=Yj last ->forall u,evaluate(Y1u,h)=(None,u) ->evaluate(Ygko,u)=(None,last) ->forall e w snap count,Yj e=Yj h ->witer journal_guard journal_body e w ->Yj u=Yj w ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY en p b len ->YGC en tx log b len)) /\ (Yl en child 160<>panSem.Word(n2w 0) -> (forall e last snap count,Yj e=Yj en ->witer journal_guard journal_body e last ->Yj mid=Yj last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY en p b len ->YGC en tx log b len)).
Lemma YiKC(start en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcs.finish_body en -> (exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yak en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiJM start(clock z) ->YiJI start ->w2n(YE bs)+59<=w2n tx ->YbC en log ->mapped en ->YH child ->Yav en ->YbW bs tx log bo arr floor ->Ybi en child msg ->Ycx en bs tx msg fence first((parent,prev)::rest) ->Yi13 bs tx msg fence first en child rec ->YiKB en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJz en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(YiKA en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:Yl sn child 160=panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(Ygl0 Qcs.finish_body en sn mid child message(Y8 _ _ _ _ Path) (proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(YiJW en mid child message bs tx msg fence first((parent,prev)::rest)M(proj1 Chain)Fc Res Links Ret(YiJX start en mid z _ child message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Ms Base Low HitEn Run Get Clear Gap Names(ex_intro _ floor Bounds)Fc Cursor Rt Res(Keys(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))))as(Target&H&Pass&Park&Flag&L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _(NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(Ygkr en d done h child err M(proj1 Chain)F Body Caught)as(_&Fee).
assert(Keep:forall u,evaluate(Y1u,h)=(None,u) ->evaluate(Ygko,u)=(None,last) ->forall e w snap count,Yj e=Yj h ->witer journal_guard journal_body e w ->Yj u=Yj w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count -> (exists address,Ysf h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\ forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,YeY en p b len ->YGC h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address&Live) &Sep).
destruct(YiK8 en h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fc Fee Bounds Live)as(L&Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(YiK7 en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc(proj1 Chain)Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)as(Target&H&Pass&Park&NZ&Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _(NZ E))).
Qed.
End QcR8.
Module QcR9.
Import Qua QcPK Qia QcE.
Import SiteTracker QjO QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QcE QZ Qdz Qgp Qcs QfH QcO Qcm FrameIterationWork Qa3 Qap QaG QaQ Qcj QaV QaX Qbp QaP QaH Qb7 Qai QJ Qab QcQp QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiKD {F}(start x y:state 64 F):=forall child rec parent prev,YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yl x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached YR(dec_clock x)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->clock y<=clock z ->YF en child ->reached QG.entry_call start Qcs.finish_body en/\YiJb en child parent/\ forall sn post,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,post) ->YqF post child.
Lemma YiKE input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->YiKD start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Hit.
assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(Y2A input ctxt s0 k(cut+1)head x ep en D Layout Late H Pre On Iter Route Edge)as(_&Keys).
destruct Bx as(kid&rec&tail&root&stack&Ex&Rest).
destruct Ex as(_&_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as<-.
unfold YF in Act1,Act;rewrite Act in Act1;injection Act1 as<-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(YiFR input ctxt s0 k(cut+1)en z result c D r Layout CurEn Rlo ltac:(lia)U P Hit Body(N.le_trans _ _ _ Low Time)Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(YiFJ input ctxt s0 k(cut+1)en c D Layout ltac:(lia)Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow(N.le_trans _ _ _ Low Time))). }
Qed.
End QcR9.
Module Q6F.
Import Qia QcR9 QrY QrW.
Import SiteTracker QjO QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QcE QZ Qdz Qgp Qcs QfH QcO Qcm FrameIterationWork Qa3 Qap QfB QbJ QaG QaQ QaV QaX Qbp QaP QaH QCW Qai Qct QJ Qab Qm4 Qk4 QcQp QcQK QcQM QIa QN QG QKP Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiKF {F}(start x y:state 64 F)bs tx msg fence first:=forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya9 y parent prev ->Yeu x y parent prev ->YcG x parent prev ->Yl y msg 32=Yl x msg 32/\YiIT x y child parent prev rest bs tx msg fence first.
Definition YiKG {F}(x:state 64 F):=forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).
Definition YiKH {F}(start x y:state 64 F):=forall child rec parent prev,YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yl x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached YR(dec_clock x)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->clock y<=clock z ->YF en child ->reached QG.entry_call start Qcs.finish_body en/\YiJb en child parent/\ forall sn post,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,post) ->YqF post child.
Definition YiKI(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x -> (YiJM start(clock y) ->YiJI start ->YiKG x ->YiKH start x y ->YiKF start x y bs tx msg fence first) ->Yl y msg 32=Yl x msg 32/\Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Lemma YiKJ input ctxt s0 k cut head bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head -> (forall x,Qbp.driver_prefix head x ->cut+1<=clock x ->YZ x) ->YiKI start head(cut+1)bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(YiIR input ctxt s0 k cut head bs tx msg fence first x y j D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiKE input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiJN input ctxt s0 k(cut+1) (clock y)D U P Low) (YiJJ input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)| (u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiIV x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiIW x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Q6F.
Module QcRA.
Import QcQP.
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
Import QbZ Qc0J QVS Qap QfB QbJ QUO Qk4 QcQM Qmi QN Qau QbAX Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiKK(x u z y:T)parent prev rest hp:YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcG u parent prev ->Yn u hp ->w2n hp<=scratchStart -> (forall p r,List.In(p,r)rest ->forall b len,YeY x p b len ->w2n b+len<=scratchStart) ->YUI x u z parent rest ->pop_tail z y parent prev ->YUI x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit(D&G&W&Park)(E&Grow&Heap&_).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _(W q Q)).
destruct(YAd u parent prev hp q(YfC u parent prev Full)Fr Ptr Q)as[H|H].
+apply Heap;left;lia.
+apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _(Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold YD in Cell;lia.
Qed.
Theorem YiKL(x z y:T)child rec parent prev rest bs tx msg fence first:YaC x child rec((parent,prev)::rest) ->Ytn x bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcG x parent prev ->pop_tail z y parent prev ->YiIT x z child parent prev rest bs tx msg fence first ->YiIT x y child parent prev rest bs tx msg fence first.
Proof.
intros C(owns&R&Seg)Fr Gap Low Room Before Effect Paths.
destruct R as(hp&_&_&_&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,YeY x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len(Seg child rec _ C p r(or_intror(or_intror Old))b len(or_introl Part)))as(_&_&Roof);lia. }
pose proof Effect as(_&_&_&Pass).
destruct Paths as[(Span&Move)|(u&v&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&First&Last&Move&End)].
- left;split;[exact(YiKK x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more&Ru&Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru)Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move(Yfr v z y _ _ _ _ _ End(Pass bs tx msg fence first))))))))).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Lim&_).
destruct(Yf74 u v h M H Al Lim Call)as(k&P&_&_&Hi).
destruct First as(D&G&W&_).
pose proof(YoF x u parent prev Before D G W)as Full.
pose proof(YhLZ u v parent prev h child M Fr Gap(proj1(proj1 I))Ch H Lim Al Full Call)as Returned.
exact(YiKK x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End QcRA.
Module QcRB.
Import Q2W QUD QiV QfZ Qaa QrY QrW Qan QcR8 QcQk QeK QcQr QgA Qaz QaD QcQV QIa QkN QuB QcQN QCG Qc0E Qc0F Qad Qtl Qa2 Qup.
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
Import QuE Qbsc Qbxk QcE Qas QZ Qgl Qgx Qdv Qgp QeY Qcs Qiu Qcm FrameIterationWork Qa3 Qap QfB QbJ QaG QaV QnT QaX QaP QQ Qbu Qb7 Qac QCW Qct QJ Qab Qk4 QcR1 QcQO QcR3 QcQp QcR0 Q6F QcRA QcQP QN Qa2 Qs7 Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiKM {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya9 y parent prev ->Yeu x y parent prev ->YcG x parent prev ->forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->YNh x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first.
Theorem YiKN(start x y:T)j bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YbC x log ->mapped x ->Yb4 start x ->Yv2 start x ->Ytn x bs tx msg fence first ->YtB x msg ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YE bs)+59<=w2n tx ->Yav x ->YbW bs tx log bo arr floor ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->Yo4 bs tx msg fence first x ->YiKM x y bs pl rows n bo arr tx log buf msg fence first ->YiJM start(clock y) ->YiJI start ->YiKG x ->YiKH start x y ->YiKF start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:Ym1 y)by(destruct(Yfo y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg8Z(dec_clock x)y j(proj1 M)Run Act Step)as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcs.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\ (Yj y=Yj z \/exists h u,Yj h=Yj z/\evaluate(Yyh,h)=(None,u) /\Yj y=Yj u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaK _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaK _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymh _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiK3 start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YF in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y3Z en parent prev rest bs tx msg fence first).
{ refine(YiJ0 x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiIz en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(YoF x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfEi start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcOH x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yl en parent i=Yl x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:Yjb en parent).
{ unfold Yjb,Ybw in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YGe en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhLQ x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh7I start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(YI _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(Su:Ya9 u parent prev)by(change(Ya9(Yj u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhHQ h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent/\Yl x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaK _ _ _ N)))as Fc.
assert(Finish:Yah(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiJM start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiJd start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJx start x en child rec parent prev rest Bank Chain(Saved parent rec B Parent)(YcS _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi13 bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcS _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaK _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yl en rec i=Yl x rec i).
{ intros i Small;unfold Yl;apply(proj1 High);change(w2n Yy)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yq by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Yca x en bs tx msg fence first key Move Held))].
unfold Yl;rewrite(proj1 High);[exact Cell|change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YNh en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi2P x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
destruct(Y9Y mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiK2 e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yj en=Yj x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiKB en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(YiK0 en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0) (fun u=>YiJh en u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RtEn LinksEn Addr) (YiJV x en root stack child rec parent prev rest bs tx msg fence first N ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)ltac:(intros post Pass L u Sw;destruct(Pass(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RtEn)as(more&Ru&Sub);exact(YiJh post u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA post bs tx msg fence first _ more Ru Sub)L Addr Sw))Restore Output(YiKC start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Ms Base Low HitEn Cursor RtEn GetZ Clear Addr(Yl8 YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths))as(v& (TargetV&Short) &Tail).
assert(Total:pop_tail v y parent prev).
{ refine(YiIh v z y parent prev Tail _).
refine(YiIg z y parent prev Fr ltac:(lia)Room _).
exact(YiIf z y parent prev Mz Fr ltac:(lia)Room St Exit). }
split.
{ rewrite<-TargetEn,<-TargetV;unfold Yl;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h&_&_&_&_&_&Lim&_&_&_&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
refine(YiKL x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia)Room Before Total(YiIY x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End QcRB.
Module QcRC.
Import Qc1M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QZV Qlu Qc29 Qc2A QbWz QbwB QbZ Qbwd QcE QZ Qgp Qhh QaF FrameIterationWork QbS QfB QbJ QaG QbFO Qj7 Qpd QQ Qbu QkJ QwM QCW Qm4 Q6B Qmi QN Qau Qa2 Qih Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiKO {F}(s t:state 64 F)ev rec tail:= (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x) /\ (exists l,YEY t ev rec l/\Yl t ev 88=panSem.Word l).
Lemma YiKP(s:S)frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r]rest IH];[exact(fun _=>Logic.I)|].
intros(_&O&Sep);exact(conj(IH O)Sep).
Qed.
Theorem YiKQ(start x u:S)lower root stack ev rec tail pc bs tx msg fence first:let a:=Ybp(YaZ(dec_clock x))pc in let y:=Yku(dec_clock x)u pc in mapped x ->YZ x ->evaluate(Yz,a)=(None,u) ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yw9 start x bs tx msg fence first ->Yfz a u bs tx msg fence first -> (qbb a ev rec u \/YYz start a a u ev rec tail lower) ->Yb4 start y ->Yu7 y -> (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p) -> (~YF u ev ->~YJ3 u) ->YiKO x y ev rec tail ->Yv2 start y.
Proof.
intros a y M(hp&fp&sp& (Hp&_) &_)Call C N((Bank&X) &Res)Pass Route Next Ord Hot Empty(Heap&Parent).
destruct(X ev rec tail C)as((l&Inv) &Park).
assert(Obs:Yeu x y ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
pose proof(YqU x y ev rec _ _(proj2(proj2 C)) (proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(Move:Yfz x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns(Ya0 x a bs tx msg fence first eq_refl owns R))as(more&T&Sub).
exists more;exact(conj(Ya0 u y bs tx msg fence first eq_refl more T)Sub). }
destruct(YhOk x y root stack ev rec tail l bs tx msg fence first hp(proj1(evaluate_invariants _ _ _ _ Call)) (YhOj a u M Call)N Hp Inv(Res ev rec tail C)Move Heap Park Obs Hot)as((Fp&Tl&Sep) &Away&Held).
pose proof(Yfze _ _ Next)as B.
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&Capture&child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(lp&Place&Slot).
exact(proj1(YfXU start y ev rec tail lp bs tx msg fence first B(conj Et(conj Ct Sp))Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~YF u ev).
{ unfold YF in Et|-*;intro E;rewrite Et in E;injection E as<-.
destruct(YaK _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Capture Diff fresh Ct)as(_&_&Ready).
destruct(YhNM y child fresh(YI _ _ _ _ Call M) (YhNN u y child fresh eq_refl(Ready child Et)))as(Full&lc&Place&Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaC y child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(Yf96 y ev rec tail Fp Tl)as All.
refine(proj1(YfXU start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All(YhFM y child fresh _(YiKP y _(Ord _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Away)))).
destruct Held as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
+injection Pair as<- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+exact(Kept p r I b len Rel).
Qed.
Lemma YiKR(start a u:S)ev rec tail lower:mapped u ->(qbb a ev rec u \/YYz start a a u ev rec tail lower) -> ~YF u ev ->~YJ3 u.
Proof.
intros M[(((Act&_) &_) &_)|(_&_&Capture&child&fresh&kind&msg&Act&Cur&_)]Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_&_&Ready).
destruct(Ready child Act)as(_&_&Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End QcRC.
Module QcRD.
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
Import QbsE Qbwe QZ QT QU QgH QeY QdM QaF Qaa QbQ Qap QfB QbJ QaG Qft QQ Qbc QwM QBh Qay QbB0 QJ Qab QcRC Qk4 Qa9C Qmi Qgz QN QJ8 Qao QfP Qae Qad Qa7.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y3w {F}(a z:state 64 F)ev rec tail:=YiKO a z ev rec tail/\ (forall p,YeP a ev p ->scratchStart<=w2n p ->memory z p=memory a p).
Definition YiKS {F} op main(start a:state 64 F)ev rec tail:= (forall h y r,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Y3w a y ev rec tail) /\ (forall h y exn,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word y/\Y3w a y ev rec tail).
Theorem YiKT op main(start a out:S)ev rec tail hp:YvQ a ev rec tail ->Yn a hp ->scratchStart<=w2n rec -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY a p b len ->w2n b+len<=scratchStart) ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiKS op main start a ev rec tail ->evaluate(Yz,a)=(None,out) ->Y3w a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap(Success&Failed)Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN7 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNy op Valid))as Fn.
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YBO main start en z op _ _ rv(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Y3w a(Yj z)ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YBN main start en z op _ _ exn(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YF(Yj z)ev/\ FLOOKUP(globals(Yj z))(strlit "cur_cont")=Some(ValWord rec) /\ empty_word(Yj z) /\Y3w a(Yj z)ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez&Cz&Bz& (Heap&l&Pl&Slot) &Keep).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Y3w a(Yj out)ev rec tail).
rewrite End;split.
+split.
*intros p r I b len D q Inside.
change(memory u q=memory a q);rewrite<-(Heap p r I b len D q Inside).
apply Words;destruct Inside as(_&Inside);specialize(Bounds p r I b len D).
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
split.
-- intros i OffsetIn Alias;subst q;cbn[List.In]in OffsetIn;rewrite Yq in Inside by(change(dimword 64)with 18446744073709551616;intuition lia);lia.
-- intro Alias;subst q;rewrite Yq in Inside by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(YhFN u ev rec).
assert(Same:forall i,List.In i[8;88;232] ->Yl u ev i=Yl z ev i).
{ intros i I;unfold Yl;apply Words;split.
- intros off Off SameAddr;apply YdI in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(Yf9S a ev rec hp p(YfC a ev rec(proj1 Pack))Fe Hp Low Own).
Qed.
Lemma YiKU op main(start a u:S)ev rec tail l bs tx msg fence first:YaC a ev rec tail ->xinv ev rec tail l a ->Ytn a bs tx msg fence first ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiKS op main start a ev rec tail ->evaluate(Yz,a)=(None,u) ->Y3w a u ev rec tail.
Proof.
intros C(Exec&Pack&_) (owns&R&Seg)Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp&_&_&_&H&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
refine(YiKT op main start a u ev rec tail hp Pack H(YcS a ev rec Exec)_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n Yy)with scratchStart in Limit.
exact(N.le_trans _ _ _(proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D)))))Limit).
Qed.
End QcRD.
Module QcRE.
Import QcOD QcO9 QCG QcLr QcOC Qbwu Qli.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb2 QT Q0n Qb1 QaF Qap Qcf Qft QbD Qah QcMS QQX Qpf Qql QQ QjM Qac Qai Qaq QJ QbK Qab Qaj QcRD QlI QY QaJ QN QG QdU QAu Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YiKV {F} op(a:state 64 F)ev rec tail:=forall h y result,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(result,y) -> ( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->Y3w a y ev rec tail.
Lemma YiKW tail input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 -> ((forall e pre,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->evaluate(Ydu(Yh(Yax op)),e)=(None,pre) ->Yjb pre ev) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall site name args,Ydz Yh4 name=true ->name<>strlit "extend_memory" ->YJ site name args ->YcR(Ydu(Yh(Yax op)))h(rjbL h ev rec)site name args) ->YiKV op a ev rec tail) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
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
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(Ya2 a(n2w op)) ->forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Ygd op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(Ya2 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7T input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiCV input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiCX _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi7C a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:YiKV op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At(reached_trans _ _ _ _ _ _ Site At)Eq). }
intros e pre Rl Feq Pre.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Feq);split;[exact(conj(YeG a e ev rec MG Ex)(fun q _=>eq_refl))|];split;[exact(Yem a e ev MG Pb)|];unfold YZ,YaH in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(YiCQ e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter InnerBody Fl.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YHO start x z e site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(YhFu start x z site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:YZ h).
{ unfold YZ,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(Yfxn start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(WWcb h _ Kind At Root Eq)(YeG a h ev rec MG Ex) (Yem a h ev MG Pb)Ah Run)as((((V&C&E&_) &_) &_) &_).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcRE.
Module Q4P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QCm Qbwq QbZA QT QdX QdM QaF Qap Qft Qfp Qbo QbF Qbu Qbc Qai QJ Qab QcRE QlI QCG Qmi QY QN Qau QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YOc {F}(s pre:state 64 F)ev:=forall rec a,YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->Yfq ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).
  Lemma YiKX(s pre:S)ev:YOc s pre ev ->YFi s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
Proof.
intros Keep.
assert(Diff:~(w2n ev+80<=w2n ev))by lia.
split.
- intros rec a Fr Gap Cl Hand Cell;split;[|exact(Keep rec a Fr Gap Cl Hand Cell)].
intros owns(_&_&_&_&_&_&_&Bad&_);contradiction.
- split.
+intros L(_& (_&_&_&_&_& (_&_&_&_&_&_&_&Bad&_) &_) &_);contradiction.
+intros ws item kb(_&_&_&_&_&_&_& (_&_&_&Bad&_) &_);contradiction.
Qed.
Definition YiKY {F} op(a:state 64 F)ev(rec:word 64)tail:=let body:=Yh(Yax op)in(forall h,reached Yz a body h ->Yj h=Yj a ->forall pre rr,evaluate(Ydu body,h)=(rr,pre) ->YaX rr ->YOc a pre ev) /\ (forall h y r,reached Yz a body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeY a p b len ->forall x,YD b len x ->memory y x=memory a x).
Lemma YiKZ input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a -> (forall e pre,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->evaluate(Ydu(Yh(Yax op)),e)=(None,pre) ->Yjb pre ev) ->YiKY op a ev rec tail ->YiKV op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room(Prefix&Heap)h y r At Eq Eval Flow.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(YhFm input ctxt s0 k lower a h y(Yax op)r ev rec root stack tail l hp ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le)Kind Nest X Hp Hi(fun pre rr E L=>YiKX a pre ev(Prefix h At Eq pre rr E L)) (fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End Q4P.
Module QcRF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbwo QGR QbZ7 Qbwp QdM Qbu Qbc QcRD Q4P Qey QN Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKa(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YZ s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YOc s t ev ->Ymb s t bs tx msg fence first(fun _ _=>True) ->Y3w s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
pose proof(YiKX s t ev Cells)as Pre.
destruct(YhFh s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp Nest X Hp Hi Pre(Y2e t ev))as(Keep&_).
pose proof(YhFk s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp Nest X Hp Hi Pre(Y2e t ev))as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End QcRF.
Module QcRG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTg QGR QbZ Qwr Qan Qlb QeR QaJ QN Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiKb sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yak x bs pl rows n bo arr tx log builder msg fence first ->Ymb x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
pose proof(Y3x x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Ydo x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YD in Cell;lia.
Qed.
End QcRG.
Module QcRH.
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
Import Qlu Qbdc QCm QTg QbdJ QGR QbdI QbdE QEF QcMM Qwr Qan Qap QbD Qf8 QcB Qakx Qlb QeR QQ Qac QcRG QN Qae Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKc sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ Ymb x z bs tx msg fence first sel.
Proof.
intros Floor Out(RM&Cache&Idx).
split;[|exact(YiKb sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydo x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(Ydes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
Qed.
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiKd builder(x:S):= (((Ylt e x ev ev ev ev ev ev rec watch/\ (Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ Ymb e x bs tx msg fence first sel)) /\ Yad x ev/\YZ x) /\record_words e x rec).
Lemma YiKe builder second early:w2n rec<=w2n watch ->mapped e ->Yb5 e YcZ YcY YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_cut early second)e(YiKd builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as((((_&Cell) &Ix&Pack) &Buf&Ga) &Words).
destruct(YgZh x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
destruct(YiKc sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz&Step).
assert(Empty:Qlu.Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(YiS e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW e en second _ M Layout(YgaX early second e en f args Visit))as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygaj x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End QcRH.
Module QcRI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QbYx QrV QZ QT Qli QdX Qi9 Qaa Qap Qcf QbD QAb QaV Qfp Qbo QQ QjM Qhq Qac Qaq QJ QbK Qab Qaj Q4P QlI QN QG QdU Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YSg(o:S)ev rec q(x:S):=cellP x ev rec q(memory o q) /\Yad x ev/\YZ x.
Lemma YiKf(start x z o:S)site ev rec args p ls rt r q:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec q ->YSg o ev rec q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YSg o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap(_&_&Rx&N32&N40)((Sx&Bank&Cell) &Bf&Ba)Enter Body Fl.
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
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
Lemma YiKg(start o e pre:S)f ev r: (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yh f)e ->Yj e=Yj o ->Yad o ev ->YZ o -> (forall rec q,YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec q ->Yfq ev rec q ->cellP o ev rec q(memory o q) ->forall site name args,Ydz Yh4 name=true ->name<>strlit "extend_memory" ->YJ site name args ->YcR(Ydu(Yh f))e(YSg o ev rec q)site name args) ->evaluate(Ydu(Yh f),e)=(r,pre) ->YaX r ->YOc o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:Yx e=Yx o)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ae:YZ e).
{ unfold YZ,YaH in*;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,Qlu.Yfz o y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgRH o ev ev ev ev ev ev rec q Fr Gap Clear Hand(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Cell) &_) &B&A)Enter Eval Good.
assert(Keep:YSg o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(Yg4 YgI _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
exact(YiKf start x z o site' ev rec args p ls rt out q(proj1 M)Root H(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I) (conj(Yem o e ev MG Buf)Ae)).
Qed.
End QcRI.
Module QcRJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm Qc2J QGR QEF QrV QZ QcMF Qi9 Qaa Qap QAb QaV Qql QQ Qhq QWL Qaq QJ QcRH QcRI QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKh(start x z:S)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap((Sx&_) &Bf&Ba)Enter Body Fl.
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
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
intros i Le;unfold Yl;apply Hz;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;try(intro Alias;apply(f_equal(@w2n 64))in Alias);first[rewrite !Yq in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.
Lemma YiKi sel(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec q ->YiKd e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiKd e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear((((_&Cell) &Ix&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiKf start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiKh start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(Yi6J start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D&B&Keys&Writes) &_).
assert(Empty:Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first x z(conj Ex Ix)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))).
- exact(YiS e x z _ _ _ _ _ sel Pack(YhP0 sel start x z ev rec site args p ls rt r bs tx msg fence first Cs Root Here Mx Fr Gap(proj1 Cell)Buf Ga Enter Body Fl)).
Qed.
End QcRJ.
Module QcRK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QBv QGR Qdl QZ QT QcMG QcMJ QcML QcMP QoG Qan QaF Qaa Qap Qf8 Q6b Qql Qsl QQ Qba Qac QQH Qai Qaq QJ QbK QcRH QcPe QY QN Qkc QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKj sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YJ site(strlit "get_account")args ->YcR(creation_prefix false)e(YiKd e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Index&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi4Q input ctxt s0 k lower a u e x ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi6P start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6p start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiX x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yi6k input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YKL input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(YiS e x z _ _ _ _ _ sel Pack _).
refine(YiS x c z _ _ _ _ _ sel(Ypf x c _ _ _ _ _ sel eq_refl)_).
exact(YiGO sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(YwL bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QcRK.
Module QcRL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QBv QbZN Qc2G QbcG QGR QbdE QEF QHf QL7 QcMP Qli QdX Qan QaF Qap Qf8 Qfp QcB Q6b Qbo QQ Qba Qac Qai QJ QcRJ QcRK QcRH Q4P QY QN QG QpF Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKk sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->forall q,Ye0 ev rec q ->Yfq ev rec q ->cellP e ev rec q(memory e q) ->YiKd e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ Ymb e x bs tx msg fence first sel).
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix&Lx);split.
- exact(YgSZ x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(YiS e x z _ _ _ _ _ sel Lx(YhOv x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(YgaY e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiKe e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YiKi sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiKj sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfz e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(Ypf e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YiKl sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->YOc e pre ev/\record_words e pre rec/\ Yd5 pre bs pl rows n bo arr tx log builder msg fence first/\ Ymb e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(YiKk sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(YkK e ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.YdI in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Watch _ Cls Hand Cell)as(((_&Result) &_) &Words).
exact(conj Words Result).
Qed.
End QcRL.
Module QcRM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QGR Qdl QEF QcMP Qaw QdM Qan QaF QbD Qah Qf8 QbFL QcB Qbo QrE Qpf Qql QQ Qbu Qac Qai QJ Qab Qaj QcRF Qfp Q4P QcRL QcRD Qey QY QN QG QpF Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKm root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Y3w a pre ev rec tail/\YOc a pre ev/\record_words e pre rec/\ Yd5 pre bs pl rows n bo arr tx log builder msg fence first/\ Ymb a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Chain pre r Run Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YiKl(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells&Words&Index&Pack).
assert(Q:YOc a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite<-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yx HostMemory.HostMemory)Ea)Cell). }
pose proof(YiS a e pre _ _ _ _ _ _(Ypf a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YiKa a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass) (conj Q(conj Words(conj Index Pass)))).
Qed.
End QcRM.
Module QcRN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q4P QBv QXZ QGR Qdl QEF QT Qkq Qb1 QdM QaF Qft QbD Qah Qf8 QaV Q6b Qpf QaM QQ Qbu Qac Qai QJ Qab Qaj QcRM QcOi Qru QcRD Qey QY QN QG QpF Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition YiKn(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=forall pre caller ls rt mid,evaluate(creation_prefix d,e)=(None,pre) ->Yx pre=Yx caller ->caller_path YjM(YEp d)caller(YfB d)e ->QJ.entry_call caller(strlit "generic_create")(creation_args d)Yby ls rt ->reached(YfB d)e Yby(set_locals ls(dec_clock caller)) ->Y47 caller(set_locals ls(dec_clock caller))mid t r ->Y3w a pre ev rec tail ->YOc a pre ev ->record_words e pre rec ->Yd5 pre bs pl rows n bo arr tx log builder msg fence first ->Ymb a pre bs tx msg fence first(fun _ _=>True) ->Y3w a t ev rec tail.
Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first builder d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YKs d e ev rec ->evaluate(YfB d,e)=(r,t) ->Yah r ->YiKn a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->Y3w a t ev rec tail/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YaE t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiDz input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[exact St|discriminate Bad]. }
pose proof(YiKm root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Index&Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.
Lemma YiKo root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) -> (forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec ->evaluate(YfB d,e)=(r,t) ->Yah r ->YiKn a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfB d)by(rewrite Kind;destruct d;reflexivity).
unfold YiKS;rewrite Decl.
assert(Exit:forall e t r,reached Yz a(YfB d)e ->Yj e=Yj a ->evaluate(YfB d,e)=(r,t) ->Yah r ->Y3w a t ev rec tail/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YaE t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
exact(creation_packet_exit root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first builder d r D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain ContextE Run Flow(After d e t r Kind At Eq ContextE Run Flow)). }
split.
- intros h y v At Eq Run;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run.
destruct(Exit h y _ At Eq Run eq_refl)as(Fields&Stack).
destruct(Stack ex eq_refl)as((V&C&E&_) &_).
exact(conj V(conj C(conj E Fields))).
Qed.
End QcRN.
Module Q1j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbt Q7y QCm QWa QGR Qbgd Qdl QEF QZ QT Qkq QcLl QcMJ QcMr QcMu QoG QdX Qan QaF Qaa QbQ Qap Qbl QaG Q7k Qf8 Qfp Qj7 Qsl QQ Qba Qac Qw7 QSU QQH Qai Qaq QJ QcPe Qfz QY QN Qkc SiteTracker QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition creation_cells(a x:S)ev:=forall rec q,YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec q ->Yfq ev rec q ->(forall i,List.In i Ykg ->q<>(ev+n2w i)%w) ->cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).
Definition YsK(a e o:S)ev rec bs pl rows n bo arr tx log builder msg fence first(x:S):=qbb o ev rec x/\creation_cells a x ev/\record_words e x rec/\ Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ Ymb a x bs tx msg fence first(fun _ _=>True).
Lemma YiKp(a e o x z:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z -> (forall q,w2n rec<=w2n q ->memory z q=memory x q) ->creation_cells a x ev ->record_words e x rec ->creation_cells a z ev/\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _(eq_trans(High q(proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YiKq input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->YJ site(strlit "get_account")args ->Yhc(before_mark gc_m1 Yby)h(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Yi4h input ctxt s0 k lower a u h o ev rec gc_m1 Yby site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yi90 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysk a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Index))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiX x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymd bs tx msg fence first h c addr(YvD h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi6k input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(Yft x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YKL input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz). }
destruct(YiKp a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiS a x z _ _ _ _ _ _ Pack _).
refine(YiS x c z _ _ _ _ _ _(Ypf x c _ _ _ _ _ _ eq_refl)_).
exact(YiGO(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(YwL bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End Q1j.
Module QcRO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q8V QrE QZV QCm QBv QXZ Qc2G QbcG QGR QEF QHf QZ QU Qkq QVx QdM QGj Qf8 QaV Qfp QRF Qbo QaM QQ Qbu Qac QJ Qab Qaj QcRN QcRD QcRC QcRF Q4P Qey QN QpF Qar Qa7 Q1j Qbwg QbZ1 QbYz Qbwp Q7k.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKr(a mid t:S)ev rec tail:Yj t=Yj mid ->Y3w a mid ev rec tail ->Y3w a t ev rec tail.
Proof.
intros E;unfold Y3w,YiKO,YEY,Yl.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.
Lemma YiKs(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YZ s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->creation_cells s t ev ->Ymb s t bs tx msg fence first(fun _ _=>True) ->Y3w s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:Y5s s t ev).
{ intros x Own High.
destruct(YgRR s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YGF s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_&Hand&_).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(YhFj s t ev rec tail l Fr Gap X(fun x=>Cells rec x Fr Gap)Keep)as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
Lemma YiKt root stack tail l(a mid post w:S)ev rec bs tx msg fence first r:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->creation_cells a mid ev ->Ymb a mid bs tx msg fence first(fun _ _=>True) ->Yj post=Yj mid ->mapped post ->evaluate(QGj.after_started,post)=(r,w) ->YaX r ->Y3w a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _(f_equal(@Yx HostMemory.HostMemory)E)(Quiet z q F G Cl H Away C)). }
apply(YiKs a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(Y56 _ post w ev z 1 _ q _ started_tail_checked M F G(proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(YkK a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.YdI in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qa7.YdI in E0;change(dimword 64)with 18446744073709551616 in*;cbn[Ykg List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(YiS a mid w _ _ _ _ _ _ Pass _).
refine(YiS mid post w _ _ _ _ _ _(Ypf mid post _ _ _ _ _ _ E)_).
exact(YhOv post w _ _ _ _ _ _(refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.
Definition YiKu(a mid:S)ev rec tail bs tx msg fence first(rr:option(result 64)):Prop:= (creation_cells a mid ev/\Ymb a mid bs tx msg fence first(fun _ _=>True)) \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\ Y3w a mid ev rec tail).
Definition YiKv(a e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=forall en mid rr,reached(YfB d)e Yby en ->evaluate(Yby,en)=(rr,mid) ->Yah rr ->YOc a en ev ->record_words e en rec ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ymb a en bs tx msg fence first(fun _ _=>True) ->YiKu a mid ev rec tail bs tx msg fence first rr.
Lemma YiKw root stack l(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->mapped e ->Yah r ->YiKv a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->YiKn a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YVN d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YOc a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfg pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiS a pre en _ _ _ _ _ _ Pass(Ypf pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- apply(YiKr a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q&P)|(_&Result)];[|exact Result].
exact(YiKs a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVx.frame_set_var mid _ val _).
apply(YiKr a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q&P)|([Eq|(ex&Eq)] &Result)].
+assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiKt root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x post w _ Hs Tail)as(ret& ->).
refine(YiKr a mid w ev rec tail _ Result). rewrite(QGj.started_skip post w ret Hs Tail). exact F.
+discriminate Eq.
Qed.
End QcRO.
Module QGL.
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
Import QfZ Qdl QZ QU Qan Qf8 Qzi QN Qc5 Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YRP(w:S)bs pl rows n bo arr tx log builder msg fence first:Yu0 w msg ->Yd5 w bs pl rows n bo arr tx log builder msg fence first ->Ybu w bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\ exists m ca sender sp fp,Ya w(strlit "cm")m/\ Yl w m 32=panSem.Word ca/\Yci w bs tx msg fence first ca/\ Yl w m 16=panSem.Word sender/\Ycp bs tx msg fence first w sender/\ Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&m&ca&sender&sp&fp& (R0&_&Fields&Links) &_&Floor&Cm&Addr&K&Snd&Key&Rest) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,Yci w bs tx msg f i k ->Yci w bs tx msg fence first k).
{ intros k(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own).
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End QGL.
Module QcRP.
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
Import ListNotations.
Import QbZl QfZ QbiR QQ0 Qvv Qbg4 QbfU QGR Qdl QD8 QbZ QeA QT QDz QU QcLe Qan QaF Qah Qtt Qf8 QQ QbF Qba Qac Qai QJ Qab Qaj QcF QcPe QY QN Qau Qc5 QG QaT QbE Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Ybu s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Yd5 s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&Read&Floor&Links) (_&Gap).
refine(conj R(conj _ Read)).
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh _ Tx Member)as(pre&item&post&ListEq& (Slot&Size&_)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h&row&H&Cell&Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(Yba s hp h item row(proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj(proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.
Theorem YiKy input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycp bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ytq en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YM0 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Ynu tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(YgTP en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(YgoL en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiKz input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ymb s t bs tx msg fence first(fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(YM0 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J))as Order.
pose proof(YiKx s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ymb s z bs tx msg fence first(fun _ _=>True)).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YP6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- refine(YiS s g z _ _ _ _ _ _(Ypf s g _ _ _ _ _ _ E)_).
exact(YiGO(fun _ _=>True)input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor ca(YwL bs tx msg fence first g ca Kg(proj1(proj2 L)))Arg(YiX s g _ _ _ _ _ _ _ _ _ _ _ _ IxS(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(YiKy input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as Move.
refine(YiS s z t _ _ _ _ _ _ Rz _).
pose proof(YrE z u t _ _ _ _ _(Yv4 z u _ _ _ _ _ hp top Frame) (YrE u last t _ _ _ _ _ Move(Ywr last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt&Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End QcRP.
Module QcRQ.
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
Import QfZ Qvv Qc2j QGR QD8 Qbfw QeA Qma QZ QU QcLf QC1 QcLn Qan QaF QQ QbF Qac Qai QJ QcRP QY QN Qc5 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiL0 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Yf5,s)=(None,z) ->Ymb s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4r s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ym7 s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi4K input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(Ym7 b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ym7 v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhPc c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiKz input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(YiS s e z _ _ _ _ _ _ _(YiS e f z _ _ _ _ _ _ Nonce(Ypf f z _ _ _ _ _ _ F))).
assert(Move:Ytq s e bs tx msg fence first).
{ refine(YrE s a e _ _ _ _ _(Ywr s a _ _ _ _ _ A)_).
refine(YrE a b e _ _ _ _ _(proj2 Step)_).
refine(YrE b c e _ _ _ _ _(Ywr b c _ _ _ _ _ B)_).
exact(YrE c v e _ _ _ _ _ Marked(Ywr v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QcRQ.
Module QcRR.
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
Import Qbf QfZ Qc2M Qc2G Qc8u QGR QHf QbZ QT QU Qan Qah Qf8 QQ Qac QQH Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiL1 sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ymb en z bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Time Sponge Ix Addr Created Sp Low Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof(Yca en x bs tx msg fence first target(Ya0 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlJ x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx&Bl).
pose proof(YhZF sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D At U P B(N.le_trans _ _ _ Time Ck)Sponge target Tx Bl eq_refl(proj1 I))as Keep.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(Yi4M input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first D At(proj1 I)(or_intror Tx)eq_refl Sp G(N.le_trans _ _ _ Low G)U P B(N.le_trans _ _ _ Time Ck)). }
refine(Y8j en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiS en y last _ _ _ _ _ sel(YiS en x y _ _ _ _ _ sel(Ypf en x _ _ _ _ _ sel eq_refl)Keep) (YhOv y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QcRR.
Module QcRS.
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
Import QaD QOS QSI QfZ QGR QbZ QeK QZ QU Q7n QcM3 Qko Qap Qf8 QrE QQ QYW Qbr Qab QN Qat Qae QcU Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_warm_packet sel {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YsG,s)=(None,t) ->Ymb s t bs tx msg fence first sel/\ (forall q,w2n Yy<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
destruct(Y9O s t ev(Yo r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yo r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yh6 s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi5V en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yi6 en bs tx msg fence first O X Rm(Ya0 s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yi5W en fin bs tx msg fence first r hp ca(n2w 1)rv Both Bs Tx Msg Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)as(Post&Keep&_).
split.
+exact(YeA t bs tx msg fence first X Both(YhE fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+intros b len q Part _ _ Cell.
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin), (Keep b len q(or_intror Part)Cell).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(YeXG en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
Qed.
End QcRS.
Module QcRT.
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
Import Qbt QaB QSI QfZ QGR QZ QT QU Qkq Q7n Q4t Qko Qap Qbl QrE Qsl QQ Qkm Qaq QJ Qab Q1j QcRS Qfz QjJ QN Qkc SiteTracker Q3n Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiL2(s z:S)p ls rt rv:mapped s ->QJ.entry_call s(strlit "warm_address")QSI.YnJ p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->exists t,evaluate(YsG,s)=(None,t) /\Yj t=Yj z.
Proof.
intros M(vs&Args&Look&Tick)Run.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
assert(Value:rv=ValWord(n2w 0)).
{ set(en:=set_locals ls(dec_clock s))in*.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaG warm_mark _ en z rv eq_refl Run)as(mid&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as E _;exact(eq_sym E)|discriminate End]. }
subst rv;apply N.eqb_neq in Tick.
unfold YsG;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.
Lemma YiL3(a e o s:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
assert(E:x=s/\args=QSI.YnJ).
{ change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(Yi5a s o ev rec site _ M Fr Gap(Yi5Z s ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Link)Here s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y2F(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiL2 s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(Yft s ev rec Ex)as(sp&_&Low&High).
destruct(YZV s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)as(_&_&It&_).
destruct(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)as(Pass&Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite<-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n Yy)with scratchStart;lia. }
destruct(YiKp a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj(Yfg t z _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)_)))).
refine(YiS a s z _ _ _ _ _ _ Pack _).
exact(YiS s t z _ _ _ _ _ _ Pass(Ypf t z _ _ _ _ _ _(eq_sym Exit))).
Qed.
End QcRT.
Module QcRU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc2G QMm QGR QHf Qas QZ QT QpT QU Qaa Qap QaO QaK Qcf Q7k Qbo Qj7 Qs4 QQ QvE Qka QWL Qaj Q1j Qmx QN QaA Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiL4(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep(Ix&Quiet&Words&Idx&Pack)Iz.
assert(Low:YlR x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply Yrv;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+assert(Eq:forall j,List.In j[8;232] ->Yl z ev j=Yl x ev j).
{ intros j J;unfold Yl;apply Keep;intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in J,I;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i[<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite<-(Words i L);unfold Yl;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[Ykg List.In]in J;intuition lia).
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal(fun g=>FLOOKUP g k)G)ltac:(now rewrite G)D B(proj2(proj2(proj2 Low))))).
- exact(YiS a x z _ _ _ _ _ _ Pack(YhOv x z _ _ _ _ _ _(refund_memory x z Low))).
Qed.
Lemma YiL5(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(YiL4 x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YqP o x z ev rec E(proj1 L))).
Qed.
Lemma YiL6(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->YwN[64;72;184]dst val=true ->Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(YfyB x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiL4 x z Fe Gap(proj2(Ybr _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykg]in In|-*;tauto.
Qed.
Lemma YiL7(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Live x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfyA x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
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
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiL4 x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykg List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End QcRU.
Module QcRV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas Qap Q7k QV1 QbOP Qs4 QQ Qac Q3r Qaq QbK Q1j QcRU QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiL8 root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YJ site f args ->YcR root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykg List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(Yfy9 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiL4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap(YfYJ c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _ YbOb r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfxw root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiL4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap(YfYK c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
End LocalWrite.
End QcRV.
Module QcRW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QGR QbcH Qas Qap Qs4 QQ QWL Qaq QbK Q1j Qnc QN QMy Qkh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiL9 root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcN f=true ->YJ site f args ->YcR root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix&Quiet&W&Idx&Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(YX5 root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(YDF root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(YD9 root h ev rec' q _ M Fr G(proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(YgXl root h ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Check Here x p ls rt r z At(conj Sx(W i I))Enter Run Flow)).
- refine(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1 Sx))Idx)_ _ D B Low)).
+intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+apply Keys;now left.
- refine(YiS a x z _ _ _ _ _ _ Pack _).
apply YhOn.
+intros X R;refine(Yji x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End QcRW.
Module QcRX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qdl Qas QBV Qgu Qkq Q2L Qan QaF Qap Qbl QCM Qbo QpI QAB QQ Qba Qac Qai Qaq QJ QcOd Q1j QcRV QcRU QcRW Q68 Qfz QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiLA(s t:S)stmt r writers:Yjk YGL(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Live s -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s Live site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiL5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(YEx stmt s Live(fun p=>YGL p||arithmetic_read_only(arithmetic_reader 5)p) (YFY(YC3 writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YGL in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfYA in Rc;subst q.
exact(YiL7 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiL6 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytz;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold YC3 in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytz.
exact(YiL9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytz.
exact(YiL8 a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytz.
exact(YiL8 a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
Lemma YiLB input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaX r ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiLA a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r YWW(proj1 Y48)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiKq input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QcRX.
Module QcRY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdl QcA Quw Qas Qji QBV Qkq Q2L Qan QaF Qap Qbl QaV QCw Qbo QaM QQ Qba Qac Qai Qaq QJ Qab Qaj QcOd Q1j QcRX QcRU Q68 Qfz QN QG QSe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Lemma YiLC(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yjk YGL(YC3 arm)yes=true -> (forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->Yhc yes u Live site f args) ->reached Yby en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached Yby en b m/\Live m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached Yby en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDG _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiL5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiLA a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiL5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma YiLD input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached Yby h Ygg m/\P m/\evaluate(Ygg,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(YiLC a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 Y48))_(reached_root _ _)Run Flow).
- intros y v;exact(YiLB input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma YiLE input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall m,reached Yby h Ygg m ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->forall site f args,YI7 f=true ->YJ site f args ->Yhc(before_mark gc_m2 Ygg)m(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiLD input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct Y48 as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygg,m)=(v,y) ->YaX v ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(YiLA a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v YI7 K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(YiLC a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r YNK M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiL5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End QcRY.
Module QcRZ.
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
Import Qbt QSI QfZ QGR QbZ QT QU QcLx Qkq Q2L QcM2 Q75 Q7K Q7n Q4t QoG Qko QaF Qap Qbl QaV QrE Qsl QQ Qac Qai Qkm Qaq QJ Qab QcRR Q1j QcRT QcRY Qfz QjJ QY QN Qkc SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiLF input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->YJ site(strlit "is_account_alive")args ->Yhc(before_mark gc_m2 Ygg)s(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi5b s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi5R input ctxt s0 k lower a u s o ev rec gc_m2 Ygg site args D U P Site R DRun Low M Fr Gap Here(Yi5f s ev M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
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
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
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
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yft w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiL1(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi5K input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiKp a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiS a w z _ _ _ _ _ _ Pack _).
exact(YiS w en z _ _ _ _ _ _(Ypf w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
Lemma YiLG input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall m,reached Yby h Ygg m ->Y2X m ev bs tx msg fence first ca ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->forall site args,YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)m(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiLE input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi96 input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiL3 a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiLF input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End QcRZ.
Module QcRa.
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
Import QcLj Qbt QFf QSI QfZ QFY QbZ QT QU QcLx Qan Qaa Qap QaG Qf8 QrE QQ Qba Qw7 Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiLH input ctxt s0 k lower(s z:S)b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->w2n YG<=w2n bs ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yci s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->Yaj bs tx ->YF s ev ->QJ.entry_call s(strlit "is_account_alive")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->let q:=set_var(strlit "alive")val(set_locals(locals s)z)in YF q ev/\Yd5 q bs pl rows n bo arr tx log builder msg fence first/\ Yci q bs tx msg fence first ca/\Ya q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev(vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi5K input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&_).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(YF z ev);unfold YF.
rewrite(Yi4b en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- refine(conj(Yfg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yca z q bs tx msg fence first ca(Ya0 z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Lemma YiLI(s t:S)ev bs pl rows n bo arr tx log builder msg fence first ca:YH ev ->YF s ev ->gas_step s t ev ->YYV s t ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yci s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->Yci t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca.
Proof.
intros Fr Act(G&D&B&W)Names Ix Created K.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
split;[exact(YTV s t bs tx msg fence first ca Pass Created)|].
unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
End QcRa.
Module QcRb.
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
Import QaD Qbcw Qbcz Qbd2 QGR QbZ Qbd7 QeK QbdB Qbd6 QbA1 QbA7 QT QU QcLy QcMy Qan QaG Qah Qf8 QrE QQ QbF Qac Qai QJ QgY Qab Qnu QY QN Qau QsA QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YiLJ sel input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfp s bs 72 20 key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ymb s t bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(Ypf s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoZ s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yga0 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfg s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgaH input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi9O a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(Yfg y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High), (f_equal memory Ea:memory a=memory y),(Yf4A x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell), (f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n Yy)with scratchStart;lia]. }
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yi6 x bs tx msg fence first O X R(Ya0 s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgZw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y&Keep).
pose proof(YeA y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(Ya0 b t _ _ _ _ _ Et X(Pass X(Ya0 y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy&_&_&_&PtrY&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in PtrY;rewrite H in PtrY;injection PtrY as<-.
destruct(Bounds base len Own)as(_&_&EndB).
unfold YD in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell), (f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End QcRb.
Module QcRc.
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
Import Qbae QfZ Qbcw QGR QbZ QT QU QcMJ Qan QP6 QaG Qah Qf8 QrE QQ QbF Qba Qac QQH Qai Qaf QJ QcRb QcPe Qfv Qnu QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiLK sel input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ymb en z bs tx msg fence first sel/\ (forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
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
pose proof(Yca en e bs tx msg fence first target(Ya0 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6k input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfg mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YVb mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Yua e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YK9 e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YiLJ sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoZ mid x _ _ _ _ eq_refl Bk)Ixx)as(P2&High).
pose proof(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlJ e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
split.
- pose proof(YiGO sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
refine(YiS en e z _ _ _ _ _ _(Ypf en e _ _ _ _ _ _ eq_refl)_).
refine(YiS e mid z _ _ _ _ _ _ P1 _).
refine(YiS mid x z _ _ _ _ _ _(Ypf mid x _ _ _ _ _ _ eq_refl)_).
exact(YiS x last z _ _ _ _ _ _ P2(Ypf last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(YKL input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first D Root(proj1 Ie)target(or_intror Tx)eq_refl Sp H ltac:(lia)U P Get ltac:(lia)).
Qed.
End QcRc.
Module QcRd.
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
Import Qbt Qbcb QSI QfZ QGR QbZ QT QU Qkq QcM1 QcN0 QcMD QcMC Q75 Q7K Q7n Q4t Qko Qco QaF Qap Qbl QaG QaV QrE Qsl QQ QbF Qf2 Qac Qai Qbr Qkm Qaq QJ Qab QcRZ QcRa QcRc Q1j Qbv Qfz QjJ QY QN Qkc SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiLL input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)s(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi5b s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi5P input ctxt s0 k lower a u s o ev rec gc_m2 Ygg site args D U P Site R DRun Low M Fr Gap Here(Yi6D input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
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
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Y9O s w ev(load_table(memory s)ev 168)ca M K0 Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YXd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiLH input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi6C ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiLI q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya0 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yft x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiLK(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi9R input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiKp a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(YiS a x z _ _ _ _ _ _ Pack _).
exact(YiS x en z _ _ _ _ _ _(Ypf x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
Lemma YiLM input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiLG input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiLL input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End QcRd.
Module QcRe.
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
Import Qbt QWa QfZ Qvv QGR Qdl QbZ QeA QT QU Qkq QcLe QC0 QAn QcLm QcN1 QwB Qan QaF Qap Qbl Qf8 Qj7 Qs4 Qsl QQ QbF Qf2 Qac Qai Qaq QJ Q8j QcRP Q1j Qfz QY QN Qkc Qc5 SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiLN(x:S)child bs pl rows n bo arr tx log builder msg fence first:YDQ x child msg ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\ w2n YG<=w2n bs/\ exists sender,Ya x(strlit "sender_address")sender/\Ycp bs tx msg fence first x sender.
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&ca&sender&_&_& (R0&_&Fields&Links) &Name&Key&_&Floor&_) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
exists sender;split;[exact Name|].
destruct Key as[Sep|(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own)];[now left|right].
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))).
Qed.
Lemma YiLO input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcK/\root=before_mark Yp8 YcK) ->reached Yby en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YDQ h child msg) ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc root h(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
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
destruct(YiLN x child bs pl rows n bo arr tx log builder msg fence first(YiBJ h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QWa.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yd0 x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qdl.Ycp bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(QbZ.Ya0 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qj7.qbb o ev rec z).
{ refine(Yi4n input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(YqP o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(Yft x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi4T input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiKp a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YM0 input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiKx z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(YiS a x z _ _ _ _ _ _ Pack _).
refine(YiS x c z _ _ _ _ _ _(Ypf x c _ _ _ _ _ _ eq_refl)_).
exact(YiKz input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QcRe.
Module QcRf.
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
Import QfZ QU Qkq Q0f QwB Q7K Qko QaF Qbl QaV QQ Qac Qai Qaq QJ Qab Q8j QcRd QcRe Q1j QcOs QcOt Qfz QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiLP input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->evaluate(Yby,en)=(r,t) ->Yah r ->let Q:=YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in Q t \/exists m last,reached Yby en YcK m/\Q m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last/\ (exists child,YDQ m child msg) /\ (forall site args,YJ site(strlit "increment_nonce")args ->Yhc(before_mark Yp8 YcK)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y0n en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached Yby en Ygg w ->YiEK msg a w ev).
{ intros w At;exact(proj2(YiEM input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcK) ->exists child,YDQ h child msg).
{ intros branch h At Kind;refine(YiEJ msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiEL msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiLO input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiLM input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r D U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcK m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End QcRf.
