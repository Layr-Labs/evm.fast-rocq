From Candidate Require Import ProofBatch0127 ProofBatch0126 ProofBatch0122 ProofBatch0078 ProofBatch0093 ProofBatch0092 ProofBatch0100 ProofBatch0080 ProofBatch0054 ProofBatch0120 ProofBatch0067 ProofBatch0081 ProofBatch0034 ProofBatch0090 ProofBatch0014 ProofBatch0007 ProofBatch0023 ProofBatch0058 ProofBatch0001 ProofBatch0121 ProofBatch0000 ProofBatch0021 ProofBatch0066 ProofBatch0024 ProofBatch0084 ProofBatch0039 ProofBatch0002 ProofBatch0131 ProofBatch0133 ProofBatch0125 ProofBatch0123 ProofBatch0124 ProofBatch0013 ProofBatch0057 ProofBatch0146 ProofBatch0138 ProofBatch0076 ProofBatch0062 ProofBatch0156 ProofBatch0128 ProofBatch0114 ProofBatch0091 ProofBatch0104 ProofBatch0035 ProofBatch0077 ProofBatch0022 ProofBatch0089 ProofBatch0082 ProofBatch0118 ProofBatch0087 ProofBatch0053 ProofBatch0047 ProofBatch0003 ProofBatch0129 ProofBatch0006 ProofBatch0026 ProofBatch0012 ProofBatch0004 ProofBatch0059 ProofBatch0018 ProofBatch0036 ProofBatch0037 ProofBatch0019 ProofBatch0095 ProofBatch0132 ProofBatch0106 ProofBatch0083 ProofBatch0063 ProofBatch0056 ProofBatch0011 ProofBatch0085 ProofBatch0055 ProofBatch0043 ProofBatch0051 ProofBatch0065 ProofBatch0046 ProofBatch0073 ProofBatch0052 ProofBatch0040 ProofBatch0064 ProofBatch0045 ProofBatch0028 ProofBatch0025 ProofBatch0061 ProofBatch0139 ProofBatch0044 ProofBatch0119 ProofBatch0154 ProofBatch0072 ProofBatch0075 ProofBatch0086 ProofBatch0157 ProofBatch0164 ProofBatch0098 ProofBatch0096 ProofBatch0010 ProofBatch0070 ProofBatch0097 ProofBatch0099 ProofBatch0102 ProofBatch0101 ProofBatch0060 ProofBatch0088 ProofBatch0069 ProofBatch0111 ProofBatch0144 ProofBatch0109 ProofBatch0103 ProofBatch0009 ProofBatch0005 ProofBatch0008 ProofBatch0130 ProofBatch0141 ProofBatch0155 ProofBatch0041 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0020 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0158 ProofBatch0161 ProofBatch0145 ProofBatch0134 ProofBatch0068 ProofBatch0029 ProofBatch0140 ProofBatch0142 ProofBatch0116 ProofBatch0160 ProofBatch0159 ProofBatch0032 ProofBatch0038 ProofBatch0163 ProofBatch0162 ProofBatch0094 ProofBatch0143 ProofBatch0049 ProofBatch0030 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0079 ProofBatch0074 ProofBatch0071 ProofBatch0115 ProofBatch0105 ProofBatch0135 ProofBatch0117 ProofBatch0112 ProofBatch0113 ProofBatch0137 ProofBatch0148.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
Module QCC.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM QgD Quo QEm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YlIU(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->Yod(bodyof f)h).
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlIV op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->Yod(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(YlIT(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_ready(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma YlIW op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->YlIU f k.
Proof.
intros Op B;unfold YlIU,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlIV op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlIX:YlIU(strlit "op_call")241.
Proof. apply(YlIW 241);[now left|vm_compute;reflexivity]. Qed.
Theorem YlIY:YlIU(strlit "op_callcode")242.
Proof. apply(YlIW 242);[now right|vm_compute;reflexivity]. Qed.
End QCC.
Module QMw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU QDc Qav Qap QzY Qf8 QQ Qaq QJ QN QcM7 QbdT Qac QY QjM Qab Qaj QcLW Qak Qqq QCO QbG1 QbdS Qad Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi Qaa QcLZ QAu QlI QbSV QzY Qli QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qf8 QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Qsl Q0B Q0A QZO Qli QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QDc QaF QbD Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qg7 Qar Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qak Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import Qav Q0n QcMS QlI QAu QjM QKE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlIZ {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(reached_trans _ _ _ _ _ _ Rz R)as At.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YhS op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi4D]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygb1 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YLW x q _ _ _ ls rt Hq Enter))as Cost.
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
exact(Yi5k input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Ype en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (YiX x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
Definition YFb:list funname:=[strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation YiZh:=(YjC YFb).
Definition YlIa op:=match prefix_target YgI[](Yh(Ygd op))with Some q=>q|None=>panLang.Skip end.
Example light_checked:prefix_target YgI[](Yh(Ygd 244))=Some(YlIa 244) /\prefix_target YgI[](Yh(Ygd 250))=Some(YlIa 250) /\ excludes_site YiZh(fun _=>true)(YlIa 244)=true/\excludes_site YiZh(fun _=>true)(YlIa 250)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlIb {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Ygd op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->List.In f YFb ->lreach(Yh(Ygd op))h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->Yod b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
pose proof(Y8 _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct light_checked as(T1&T2&X1&X2).
assert(At:exists c',reached(Ydu(Yh(Ygd op)))h c' x/\YJ c' f args).
{ assert(Tg:exists target,prefix_target YgI[](Yh(Ygd op))=Some target/\excludes_site YiZh(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlIP _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)];[exists c';split;assumption|exfalso].
pose proof(YUb YiZh YiZh _(YUc YiZh YiZh _ _ _ _ X Lv))as No.
rewrite(YrK YFb _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs).
destruct In as[<-|[<-|[]]].
- assert(Sd:YlIE(set_locals ls(dec_clock x))).
{ apply YlII;exact(Yi79 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(code_ready(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlIE(set_locals ls(dec_clock x))).
{ apply YlII;exact(Yi79 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlIO(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QMw.
Module QQv.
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
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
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
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt QjM Qcu Qkc Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Qsz Quo QlI QAu Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Theorem YlIc op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=244 \/op=250) ->reached Yz s(Yh(Ygd op))h ->Yj h=Yj s ->forall f c y args b ls rt,List.In f YFb ->lreach(Yh(Ygd op))h c y ->YJ c f args ->QJ.entry_call y f args b ls rt ->Yod b(set_locals ls(dec_clock y)).
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late Op Hit Eq f c y args bb ls rt In L Here En.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
exact(YlIb input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first c y f args bb ls rt D Site Hit U Prior Run Low Op Eq(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Buf Arena Runtime Layout Wl W1 W2 In L Here En).
Qed.
Example read_quiet_shape b:prefix_target YgI[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(YpE(quiet_op b))))(quiet_tail b)) /\ hasc(strlit "generic_call")(quiet_tail b)=false/\ excludes_site(YjC[strlit "generic_call"])(fun _=>true)(Ydu(quiet_body b))=true/\ excludes_site read_mark(fun f=>named(strlit "generic_call"::YFb)f||read_safe f)(quiet_body b)=true/\ keeps_key(strlit "cur_cont")YnL(Ydu(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem YlId b(h x:S)c a:lreach(quiet_body b)h c x ->YJ c(strlit "generic_call")a ->a=fst(Yls(YpE(quiet_op b))) /\exists pre,evaluate(Ydu(quiet_body b),h)=(None,pre) /\Yx pre=Yx x.
Proof.
intros L Here.
destruct(read_quiet_shape b)as(Cut&N1&Fr&_).
destruct(cut_state(YjC[strlit "generic_call"])YgI ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr(YrK[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(Yfy _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(Yfj _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem YlIe b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s ->Yod(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(ready_lexical(strlit "generic_call"::YFb)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yh(Ygd(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(YlIc(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlId b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma YlIf b f k:bodyof f=quiet_body b ->YlIU f k.
Proof.
intros B;unfold YlIU,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(YlIe b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlIg:YlIU(strlit "op_delegatecall")244.
Proof. apply(YlIf true);vm_compute;reflexivity. Qed.
Theorem YlIh:YlIU(strlit "op_staticcall")250.
Proof. apply(YlIf false);vm_compute;reflexivity. Qed.
End QQv.
Module QSk.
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
Import QpG Qdl QdM Qap QbJ QbD Qbu QhV QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QjV.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QZ QT Qag Qca Qcu Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import QkF Qat Qux QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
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
Import QpG QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QZ QT Qag Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG QkF Qat Qux QiM QtI Qcu Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Qsz Quo Qut Qav QMw QCC.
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
Import QpG Qdl QdM Qap QbJ QbD Qbu QhV QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QjV.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QZ QT Qag Qca Qcu Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import QkF Qat Qux QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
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
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad Qzp QVo QYd Qdl Qw7 QWL QQH QC0 QEa QQv QCC Qut Qsz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SiteTracker.
Definition YEP:prog 64:=Yh guestFn_op_selfbalance.
Definition YlIi:prog 64:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail.
Example self_checked:hasc(strlit "get_account")YrS=false/\hasc(strlit "get_account")balance_tail=false/\ excludes_site read_mark(fun f=>named[strlit "get_account"]f||read_safe f)YEP=true/\ keeps_key(strlit "ev")YnL YrS=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y8P {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->q=Seq a b \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfQe _ _ _ _ R)as[[->_]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YlIj:YEP=Seq YrS YlIi.
Proof. vm_compute;reflexivity. Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlIk input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s YEP h ->Yj h=Yj s ->Yod YEP h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YF s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfh bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(ready_lexical[strlit "get_account"]YEP h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlIj in L.
assert(Pick:exists mid,evaluate(YrS,h)=(None,mid) /\lreach YlIi mid c y).
{ destruct(Y8P _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]]; [contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(Yfy _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)]; [|exfalso;exact(Yfj _ _ _ _ _ _ Tail Here N2)].
assert(args=[YF3])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YI _ _ _ _ Fee Mh)as Mm.
assert(b=Yh guestFn_get_account)as ->by(rewrite(Qca.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(Y62 h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Y0p s h en ev(YNf s h ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YF en ev).
{ change(YF mid ev);unfold YF.
rewrite(Yao _ _(proj1 active_writer_table)(YrS,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
pose proof(YFQ ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en(conj Active(conj Runtime(conj Cache Reads)))Keep(eq_trans Ae(eq_sym Active))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
destruct EnIx as(_&Live&_&Re).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YxO s h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Runtime)Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Re)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[Lo|Hi]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target Live Re Lo).
- left;left;exact(conj(proj1 Re)Hi).
- right;exact R. }
assert(Rng:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lm as[->|Q];[left|now right].
pose proof Runtime as(hp0&_&_&_&_&_&Cap&_&_&_&Fit1&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
assert(PtM:Yl mid ev 112=panSem.Word cm).
{ unfold Yl;rewrite(YfZh h mid ev None _ Mh Ah);[exact Pt| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(NaM:Yl mid cm 32=panSem.Word target).
{ unfold Yl;rewrite(YfZh h mid ev None _ Mh Ah);[exact Name| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Rng as[Rng|Rng];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Rng;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YlIM en(proj1(YI _ _ _ _ Fee Mh))(YlIH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target en(conj Live(conj Phase _)))).
pose proof En as(vs&Args&Look&_).
rewrite(YfZi mid ev cm target vs Mm Fr Ae PtM NaM Args)in Look.
rewrite(proj1 Mm)in Look;unfold lookup_code in Look.
assert(Dg:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite Dg in Look;destruct(andb _ _)in Look;[|discriminate Look];injection Look as<- _.
unfold Ya,en;cbn[set_locals locals];reflexivity.
Qed.
End Heads.
Theorem YlIl:YlIU(strlit "op_selfbalance")71.
Proof.
unfold YlIU,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=YEP)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(YlIk input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End QSk.
Module QdbJ.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3a QNg QNf Qa2Y Qa2c Qa2t Qbx Qao Qbn QnS QbT QU Qa9a Qa9j Qa3b Qa3V.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QNf QNg QJ Qa3a Qa2t Qbx Qa3c Qa3V Qbn Qay Qao QQ QaM Qa67.
Import extra.
Import Qa68 Qa3V Qa3a Qa2Y Qa2c Qa6B Qa2X QkO Qa7.
Import lemmas.
Import alignment.
Import Qa6a Qa6X Qbl Qa6A QbM Qa9m Qa9d Qa9l Qa6c Qa6d Qa6R QHE QSS.
Import Parameters SourceSemantics.
Import Qfj QaJW Quk QaJY QaJX QaJZ.
Import Base Classical.
Import words alignment.
Import list.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QQ Qbn Qfj Qds QrN.
Import QdJS QrN Q8A Qbx QeC.
Import Qbx Qa5T Q7h Qhc Qbl Qa68 Qa3c Qa67 Qa6A Qa6c QSS QdJh Qa3a.
Open Scope N_scope.
Local Opaque evaluate source_work.
  Definition YlIm:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition YlIn:state2:=List.fold_left(take trial_text)YlIm YkWf.
Definition YlIo:N:=586759.
Example rotate_checked:option_map rc(plan_price trial_text YlIn 420 YajF[])=Some YlIo.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIp F:good F YlIn.
Proof. unfold YlIn;apply(plan_good F trial_text(trial_text_ok F));exact(YkWh F). Qed.
Lemma YlIq {F} (st:state2)n p c:good F st ->option_map rc(plan_price trial_text st n p[])=Some c ->@Yb1 F YA p c.
Proof.
intros[Env All]B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p[])as[o|]eqn:B;[|discriminate B0];injection B0 as<-.
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YlIr {F}:@Yb1 F YA YajF YlIo.
Proof. exact(YlIq YlIn 420 YajF YlIo(YlIp F)rotate_checked). Qed.
Local Opaque YlIo.
Definition YlIs:N:=1+(913789+YlIo).
Definition YlIt:N:=1000+YlIs.
Theorem YlIu {F} (s:state 64 F)a b qb n lead inv v:n<13 ->YaU7 lead inv ->YCy a b ->YCy qb a ->YCy qb b ->YbPS s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->Y2Y s a 13 v ->QbT.Ybq s YNp YlIs.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(YajL s a v Slot Cert)as[fuel Index].
apply(YGO(panLang.While YT4 division_iteration)YajF 913789 YlIo s(proj1 Ctx)).
- exact(YbPu s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YlIr F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YlIv:=YA YPH+(YA YPH+(before+YlIt))*14.
Hypothesis Before:@Yb1 F YA(before_mark Yazr YGy)before.
Hypothesis Finish:@Yb1 F YA Yb4D finish.
Hypothesis Start:@Yb1 F YA(before_mark Yb4B Qa6A.inverse_body)start.
Local Opaque YGy YNp YaI Yyq source_work evaluate.
Lemma YlIw(s t:state 64 F)r k:mapped s ->YbPa s ->evaluate(YGy,s)=(r,t) ->r<>Some TimeOut ->source_work YA YGy s=Some k ->k<=before+YlIt.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3x _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YlIt,YlIs in*;lia.
- destruct(Yb3w _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(Yaz YA YNp u)as(j&J).
destruct(YaoY _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbPb _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YlIu u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YlIt,YlIs in*;lia.
Qed.
Lemma YlIx(s t:state 64 F)r k:mapped s ->YbQ2 s ->evaluate(YPH,s)=(r,t) ->r<>Some TimeOut ->source_work YA YPH s=Some k ->k<=YlIv.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbQ2 st/\n=1+YZY st).
assert(B:k<=YA YPH+(YA YPH+(before+YlIt))*(1+YZY s)).
{ eapply(Yos YA Yazn YGy inv(before+YlIt));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcB0 _ _ _ _ _ _ _ Init)as At.
assert(A:YbPa(dec_clock st))by(apply YbQ3;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YlIw(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb0W _ _ _ Run)].
exists(1+YZY u);split.
- pose proof(YbQ0(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YZY(dec_clock st)=YZY st).
{ unfold YZY;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply Yaiu;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YI _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbQ5(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YlIv;pose proof(Yazp s);nia.
Qed.
Local Opaque YPH Yb4D.
Lemma YlIy(s t:state 64 F)r k:mapped s ->YbQ2 s ->evaluate(Yb4C,s)=(r,t) ->r<>Some TimeOut ->source_work YA Yb4C s=Some k ->k<=1+YlIv+finish.
Proof.
intros M I E NT W;rewrite Yb4E in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(evaluate(YPH,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(Yaz YA YPH s)as(j&J).
pose proof(YlIx _ _ _ _ M I Loop NT J);rewrite<-!YaO,J in W;injection W as<-;change(1+j<=1+YlIv+finish);lia.
- destruct(Yaz YA YPH s)as(j&J).
pose proof(YlIx _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(Yaz YA Yb4D mid)as(h&H).
pose proof(Finish mid r t h(YI _ _ _ _ Loop M)E NT H).
rewrite<-!YaO,J,H in W;injection W as<-;change(1+(j+h)<=1+YlIv+finish);lia.
Qed.
Theorem YlIz(s t:state 64 F)r k:mapped s ->YcB3 s ->evaluate(Qa6A.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YA Qa6A.inverse_body s=Some k ->k+1<=start+(1+YlIv+finish).
Proof.
intros M Init E NT W;exact(Yb4A _ _ _ _ start(1+YlIv+finish)s r t k Yb4F Start ltac:(lia) (fun u P Mu r' t' j=>YlIy u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YlJ0(s t:state 64 F)r k:mapped s ->evaluate(Qa6A.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YA Qa6A.inverse_body s=Some k ->k+1<=start+(1+YlIv+finish).
Proof.
intros M E NT W;apply(YlIz s t r k M);try assumption.
intros u Path;destruct(YcBB s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YTM List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbQ8 st u hp Map Ptr Init)as Dom.
assert(Space:Yb3R hp).
{ split;[exact(proj1(YDy _ Dom))|split;[rewrite(YcBD hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YJZ hp Dom)]]. }
refine(YcB5 u hp _ Space(Yb4J st u hp(YcBF st hp ls Dom Loc)Init)).
exact(Qac.path_mapped _ _ _ _ Map(YJm _ _ _ _ _ Init _ _(reached_root Yb3U st))).
Qed.
End Sharp.
Definition YlJ1:N:=Eval vm_compute in start_price+(1+YlIv before_price+finish_price).
Print YlJ1.
Section Sound.
Context {F:Type}.
Local Opaque YKI YaI YkWf.
Theorem YlJ2:@Yb1 F YA(Yh guestFn_fq12_inv)YlJ1.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YlJ0 before_price finish_price start_price(YkWj _ _ _ A) (YkWj _ _ _ C) (YkWj _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YlIv before_price+finish_price))with YlJ1 in L;lia.
Qed.
End Sound.
End QdbJ.
Module QdbK.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qa8 Qbx Qpk Qds QeC QFy QyR QdbJ.
Open Scope N_scope.
  Definition YRA:=YkVY|+ (strlit "fq12_inv",YlJ1).
Lemma YlJ3 {F}:@Ydq F(YaI YRA).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(YlX _ _ _ _ _ _ YkVZ D YlJ2).
Qed.
Definition YlJ4:list row:=Eval vm_compute in List.fold_left(more_rows YRA)YkVa([]:list row).
Lemma few_computed:list_eqb YkVd(List.fold_left(more_rows YRA)YkVa[])YlJ4=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlJ5:List.fold_left(more_rows YRA)YkVa[]=YlJ4.
Proof. exact(YkVf _ row_same _ _ few_computed). Qed.
Theorem YlJ6 {F}:List.Forall(row_fine F)YlJ4.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkVj YRA YkVa YlJ3[] (List.Forall_nil _))_ YlJ5). Qed.
End QdbK.
Module QdbL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qay QbM Qao QT QN QQ.
Open Scope N_scope.
Import QbT Qa8 QJ QsH Qa6f QSS Qa6g Qa2t QaM Qbx Qa6n Qa6o QU QFy Qds QeC.
Local Opaque evaluate Yi source_work.
Import QdaH QdbK.
  Definition few_pairs:renv:=[(strlit "n_pairs",(0,YlEc))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price YRA YlJ4 6000 Yb4X few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Ydq F(YaI m) ->List.Forall(row_fine F)T ->match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->Ybq s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque YRA YlJ4 body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlEc ->Ybq s Yb4X few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(Yc8 x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known YRA YlJ4 6000 Yb4X few_pairs few_check_price s YlJ3 YlJ6 few_computed M K).
Qed.
Definition few_wrapper_price:N:=YJn+YA YvH+few_check_price+Yb5h.
Theorem few_wrapper_work {F} root(start s:state 64 F):reached root start Ylw s ->mapped s ->YlEg s ->Ybq s Ylw few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YA YvH+(few_check_price+Yb5h)).
assert(Suffix:forall u,caller_path Y7c YvH u Ylw s ->mapped u ->Ybq u YvH suffix).
{ intros u Path Mu.
pose proof(YJm _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybq u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb4U YFg) (YA YvH+(few_check_price+Yb5h))).
apply(Yb5f _ _ _ _ _ few_check_price Yb5h _ Mu).
- intros body ls rt Entry.
destruct(YlEe _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@YdY F _ YXR _ _ post_price). }
pose proof(Yb4A _ _ _ _ YJn suffix s r t k checker_cut(@YdY F _ YXR _ _ prefix_price)ltac:(unfold suffix,Yb5h;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start Ylw s ->mapped s ->frame_values s ->Ybq s Ylw few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(YlEm s M V)). Qed.
End QdbL.
Module QdbM.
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
Import Qgr Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ Qhc Q7h QdMN.
  Import QdaG QdaI QdaJ QmP QmY QdJd QaM Qa68 Qbl Qa6X.
Definition fee_rate:N:=450000000000000.
Definition pair_plan:=QdaJ.take_cost trial_text(YyL,Yzt) (Row 400 "bls_pairing_exec" [top;(0,11184810);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdaJ.cost_good F trial_text(trial_text_ok F)).
split;[exact YGu|exact YG6].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,11184810))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YyL Yzt 400(before_mark charge_cut blue_pair) [].
Import QdbL.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbn.Yb1 F YA(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YyL Yzt 400(before_mark charge_cut blue_pair) []2329 s YGu YG6 front_ok M(knows_none F s)r t k).
Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->knows s at_k->YdR fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YGu|exact YG6]. }
exact(YU2 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
Qed.
End QdbM.
Module QdbN.
Import Base.
Import words.
Import lemmas.
Import Qa0g.
Open Scope N_scope.
Import Qa6i.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb5F a j r in if v<? d then prefix_division a j q v else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb5G a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb5F;nia).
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
exists(2*hi+1);repeat split;try assumption;unfold v,Yb5F in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QdbN.
Module QdbO.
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
Import Qjl Qa6i QT QU Qa1a QbC Qa0g QGy.
Open Scope N_scope.
Import Qa6j QaZ.
Local Opaque evaluate.
Import QdbN.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<384 ->eval s Yb5J=Some(ValWord(n2w(Yb5F(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb5N _ _ _ A I Small)as Bit.
unfold Yb5J;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLM;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb5L,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya5 _ _ _ _ Run)as(u&Dec&Tail).
destruct(Yc5 _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya5 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(Yc5 _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb5J=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb5F(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb5F;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb5K,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb5K evaluate_body eval QGy.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya5 _ _ _ _ Branch)as(y&Sub&Write).
destruct(Yc5 _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QGy.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(Yc5 _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4o=Some val)in V.
rewrite(Yb5P y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4s;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End QdbO.
Module QdbP.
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
Import Qjl Qa6i QT QU QCq QGy.
Open Scope N_scope.
Import Qa6j Qa6k Qiv Qa1.
Local Opaque evaluate.
Import Qa6l QdbN QdbO.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb5M,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb5M evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2P eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb5L,dec_clock s))as[res u]eqn:Body.
destruct(Yb4w Yb5L eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb5R,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb5M Yb5Q,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb5M,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YPp(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb5M eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb5Q evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb5S,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5S Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb5T s)in E.
change Yb5T with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb5R,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb5R,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End QdbP.
Module QdbQ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3V QaM.
Import extra.
Import Qa3V Qdb Qa2X QkO Qa7.
Import lemmas.
Import Qa7.
Import alignment.
Import Qr7 Qbe Qa5A Qa2i.
Import QaM QJ QN.
Import Qa6l QU QT Qaj Qdb.
Import Classical.
Import Base Classical.
Import QbM QT QN QJ QaM Qa2i Qa5n Qa5A QU Qa5m Qpo.
Import Qap QmZ MessageFields.
Import panSem.
Import QN QT QU Qaj QaM QJ Qpo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QN QU.
Open Scope N_scope.
Import Qa6l QU QT.
Import extra.
Import QdbP QeC Qds Qdb.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj Qdb.
Lemma division_preserves_frame {F} (s t:state 64 F)r:code s=Yi ->Ya s(strlit "b")(n2w 384) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb5S,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5S Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(YgH no_reads Yh3(Seq Yb5T Yb5R)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:code s=Yi ->Ya s(strlit "n")n ->entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=QdbP.quotient_result 384 n/\Yx mid=Yx s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.
Lemma YlJ7 {F} mark target(u s:state 64 F)e f a q:mark(Seq(If e(Raise f a)panLang.Skip)q)=false ->caller_path mark target u(Seq(If e(Raise f a)panLang.Skip)q)s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run; [destruct(FLOOKUP(eshapes s)f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as<-;assumption]end.
Qed.
End QdbQ.
Module QdbR.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3V QQ QaM.
Import extra.
Import Qa3V Qa2X QkO Qa7.
Import lemmas.
Import Qa7.
Import alignment.
Import Qr7 Qbe Qa5A Qa2i.
Import QaM QJ Qam QN.
Import Qa6l QU QT QQ Qaj.
Import Classical.
Import Base Classical.
Import QbM QT QN QQ QJ QaM Qa2i Qa5n Qa5A QU Qa5m Qpo.
Import Qc9 Qap QmZ QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaM QJ Qpo Qc9 Qa6o.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdbM QdaI QdbQ QdaH QeC Qds QdbP.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ knows caller at_k.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YMf s(YfP(strlit "ev")112)_ v(YdQ s _ ev _ Ev)Read).
pose proof(Yfl s ev 112 msg Ev DM Msg)as M.
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YMf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybj st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybj st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJ7 _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb5a _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdbQ.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJ7 _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YOt _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Yc8 x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdbR.
Module QdbS.
Import Qac.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h Qa6o.
  Import QdaG QdaI QmY QSS QaM Qbl Qa6X QdbR QdbM QdaH QbM Qay.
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
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->YdR fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3x _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(Yyv fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(Yaz YA charge_tail u)as(j&J).
destruct(YaoY _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YJm _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qcz.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdbS.
Module QdbT.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS Qjq QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ QdJd Qhc Q7h Qa6f Qa6o QdaF QdMN.
  Import QdbS QdaI QdbM QdaO.
Definition lean_rate:N:=450000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YtU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YAs root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbL Yfd)sharp_rows.
Definition curves:rows_fun:=known YyL Yzt.
Definition digits:rows_fun:=least base_rows(known(fst YRy) (snd YRy)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YU2 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n) ->Yb2 lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yb2 lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbJ:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbJ:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YdF(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YdF(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YdF(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlF3)(snd YlF3)).
Lemma check_p256:YdF(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YdF(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YdF(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YdF(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:YdF(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yhp root start Yfd Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YyL Yzt YGu YG6)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YRy).
{ exact(YlEb F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=forall s,reached root start blue_pair s->mapped s->QdaH.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Yb2 lean_rate root start)grown_rows.
Proof.
intro Blue;unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YdT _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YdT _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YdT _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(YdT _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlF4 F))(proj2(YlF4 F))).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YdT _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YdT _ _ check_g2)).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YdT _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yb2 lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ybt lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start Ylw s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ybt lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (YdT _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdbT.
Module QdbU.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 Qsa QdbT.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Lemma pre_entry {F} root(start:state 64 F)n:Ybt lean_rate root start run_body n ->Yb2 lean_rate root start(Ydy n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)Qv8.run_decl)). subst body.
exact(P s R M H).
Qed.
End QdbU.
Module QdbV.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h Qa6f Qa6o QdMN QdaG QdaH QdbL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbJ:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body.
Lemma few_computed:YdF(walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body)few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Definition pairs_funded:Prop:=forall s,reached root start Ylw s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->Ybt lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _(List.Forall_cons _ _(grown_hold root start Given)) (YdT _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdbV.
Module QdbW.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG Qoj QD3 QFj QH8 Qca QcK Qxd QCp Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QAM Qa6f Qa6o Qa2i QaA4 QfQ Qaci Qbs QbN QdaH.
Local Opaque evaluate Yi guestAst.
    Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark Ylw=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaD pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s Ylw e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yh9 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykv name,s)=(None,t) ->False.
Proof.
unfold Ykv;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykv name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykv name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold Ykv in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YSR _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Yfj _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yfj _ _ _ _ _ _ L Here Free).
- unfold YaVT in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YSR _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yfj _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVU=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match Ylw with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached Ylw s Ylw e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct Ylw eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaR pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YzE s.
Proof.
intros C V;refine(pairs_lexical[check_name]YzE s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVU route_free _ _ _ _ L Here)as ->.
assert(b=Ylw)as ->by(rewrite(Qca.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdbW.
Module QdbX.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav Qbf QaV QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG QD3 QFj QH8 Qag Qca QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdI Qaf Qaq QJ QN.
Import QAM Qa2i QaA4 Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbW Qj9 QjF QaV Qaci Qbf QdaH.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example YkgE:forallb(YaD run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkgE as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdJ _(@Yb3 F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Y8 _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YzE)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yl in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached YfO entry prologue p ->Yj p=Yj entry ->pairs_ok prologue p) ->pairs_ok YfO entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YfO entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qca.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdbX.
Module QdbY.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx QdI QkF QiM Qat QAL Qco Qc8 Qg5 QjY Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas QcS Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN Qc5 QG Qae Qbb QD3 QFj QH8 Qag Qca QcK Qxd QbZ QCp Qhw QzN Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdI Qaj Qaq QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF Qaci Qaj.
Local Opaque evaluate Yi guestAst.
Import QdbX QYW QbgU QbgV Q3h Q0S Qdl.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YfO entry ->late_run lower YfO entry ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yz1 entry child cr msg ->reached YfO entry prologue en ->Yj en=Yj entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YfO,entry)))).
{ destruct(evaluate(YfO,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y0C input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhy en child(cr+n2w 103)%w).
{ apply(YuF entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->Yhy x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YuF en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YZn input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfRy input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached YeQ z YfO entry/\reached YfO entry prologue p/\Yj p=Yj entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\YeK(w2n cr)(globals entry) /\Yhy entry child(cr+n2w 103)%w/\ Yl p child 64=Yl z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached YeQ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YeQ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YfO)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
  assert(Gas:Yl x child 64=Yl z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yrz op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YH7 op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybx op m 120)Open)as Length.
destruct(YaxC op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybx op m 120)Length(Ybx op m 40)(Ybx op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl at 1;rewrite Keep.
- change(Yl opened child 64=Yl z m 40);rewrite G64,<-(Ybx op m 40);unfold Yl;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(YuF x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yl at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeQ z ->late_run lower YeQ z ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Ycp bs tx msg fence first z sender ->Ycp bs tx msg fence first z recipient ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YeQ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfr z op p _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:YcU cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YGn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yd0 p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycp bs tx msg fence first z key ->Ycp bs tx msg fence first entry key).
{ intros key K0;apply(YgB p entry);[intros Ow;apply YhE;exact(eq_sym Ep)|exact(YgB z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yl;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdbY.
Module QdbZ.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import Qaf Qaq SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC QpT Qm9 Qlk QaN Qlt Qos Qkm QjJ Quk QsU Qtj QB7 QzN QIw QAM.
Import Quk QsU Qtj QB7 QzN QIw QS4 QdNU Qbtg Qbtf Qa58 QAM QxZ QdbW QdbX QdbY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybn s c x ->YJ c(strlit "start_child")a ->exists v,reached Ybn s message_site v/\lreach message_site v c x/\YCO call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(Ymr _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdW _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Ymr _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YVy(snd YxW))u c x)in L3.
destruct(YdW _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ Bad Here N1)|].
destruct(YapU _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxW)u)in Dr;rewrite S1 in L4,Dr.
destruct(Ymr _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YE0=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybg key YE0 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YJ c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yl x m 40=panSem.Word g0/\Yl x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Y8 _ _ _ _ L)as Visit.
unfold Qt9.child_msg_site,Ybn in L;rewrite YapS in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YI3(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YPx en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YdW _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yfj(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh9U v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YklK v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh9T en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YapP en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->pairs_ok YeQ(YhZ e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->Yl z m 40=panSem.Word gas ->Yl z m 96=panSem.Word size ->pairs_ok YeQ z) ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdbZ.
Module Qdba.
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
Import QuM QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qft QcWC QyE Qsv Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QZ QU Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qb1 Qa3 Qap Qbp QaP QaH Qac Qqv Qll QrK QrJ QrB QrO QhK QgQ Qi4 QT QuQ QrQ.
Import Qv9 Qvc.
Import Qdl Qas FrameIterationWork QQ Qbu QhV QJ Qab Qvk Qru QfI Qfb Qpn QN QG.
Import Qaf Qaq Qy3 QcOa Qzi Q0f SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ QFJ QjJ Qe0 QtI QyF QLQ QAM Qaci Qaj QbtH Qee Qtc QCO Qkm QbtI QaM QbD Qar Qa2 Qge QkC QuF QAO QdNZ.
Open Scope N_scope.
Import ListNotations.
Import QbtI QuM Qp1 QcVs QlI QH3 QcYz QcYx QcZ1 QcZ6 QbtU QRW QdNb QdNc.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:Yj h=Yj s ->YaE s ev rec ->Yad s ev ->YZ s ->YdU s ev ->Ynn s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YKh s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yj h=Yj s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybw,Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->YdU s ev ->spendable s ev<=30000002 ->Yidm h(Yax op)ev rec -> (forall o node a0,YJ node(strlit "get_account")a0 ->YiVW(YeM op)h o ev rec node(strlit "get_account")a0) ->lreach(Yh(Yax op))h c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Yklf op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Yklh op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Ykld pay v c x args b ls rt i j m n Shape(YN _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path Yb8 tgt v(Yh(Yax op))h).
{ replace Yb8 with(YklV op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Yidv s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(YhX i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->mapped s ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->YdU s ev ->spendable s ev<=30000002 ->Yidd h(Yax op)ev rec ->lreach(Yh(Yax op))h c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Yklf op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Yklh op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Ykld pay v c x args b ls rt i j m n Shape(YN _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path YgI(Y8U(Yh(Yax op)))x(Yh(Yax op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(Ykkf d)as(Cut&N1&Free&_).
destruct(cut_state(YjC[strlit "generic_call"])YgI ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yax(quiet_op d)))_ h c x Cut Free(YrK[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(Yfy _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(Yfj _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Yu8(request_site(YQW(Yh(Yax op))))y(Yh(Yax op))h ->Ynn s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(Yidh s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(YklR start s h x op ev rec gas Op M At Fr Gap Before Start Fx)as Paid.
exists(YhX i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End Qdba.
Module Qdbb.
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
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QtI QyF QLQ.
Open Scope N_scope.
Import ListNotations.
Import QWj QcZ9 QcZ1 Qee Qge QAO QdbW Qdba.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx ->YdU s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yidy input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiVc o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdbb.
Module Qdbc.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtI Qft Qq7 Qc5 QyF QAO QxZ.
Open Scope N_scope.
Import Qee Qge QPL QdbW QdbZ Qdbb.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdbc.
Module Qdbd.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QdI QkF QiM Qat QGm QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QJd QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QJu QhE.
Import QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QHw QC1 QHr QJj QbF Qw7 QJ Qab Qzi Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa Qlk Qkm QjJ QzN Qhw Qq8 QiX QAM.
Import QzN Qhw Qq8 QiX QS4 QdNg QdbZ QAM QxZ QdbW QdbX QdbY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Y6f en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yklk en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiP z m ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg07 p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdbd.
Module Qdbe.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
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
Import QpG Qqv Qll QrK QrJ QrB QrO QuQ QrQ Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qag Qca Qil QiK QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QaF FrameIterationWork Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QkF Qat Qux QiM QtI QNA QEt QlI Qcu Qkc Qb1 Qkm.
Import QAM QxZ.
Open Scope N_scope.
Import ListNotations.
Import QRW QdbW Qdbd Qdba.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Ykkf b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdbe.
Module Qdbf.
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
Import QpG Qdl QhH Qb1 QdM Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtI Qft Qq7 Qc5 QyF QAO QxZ.
Open Scope N_scope.
Import Qee Qge QPL QdbW QdbZ Qdbb QaF QcYy QRW Qdba Qdbe.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002) ->eval s Yar=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yj h=Yj s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(YeG x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(Yidg input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdbf.
Module Qdbg.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import Qaq SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu QhE.
Import QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ Qkq QHw QC1 QHr QJj QbF Qac Qw7 Qai QJ Qab Qzi QY QG.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QJC Qos Qkm QjJ QAM.
Import QS4 QAM QxZ QdbW QdbX QdbY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaI QiZ Qf7 Qmo Qbl Qav Qcc Qkq Qyi QIU QuF QdMl QdbZ QdNk.
  Local Abbreviation creation_calls:=(YjC[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcK=Some Y46/\ excludes_site(YjC[strlit "start_child"])(fun _=>true)(before_mark message_mark YcK)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaD message_mark Ynx)(functions guestAst)=true/\ forallb(YaD message_mark Ykd)(functions guestAst)=true/\excludes_site message_mark Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->exists m,reached Yby g YcK m/\lreach YcK m c x.
Proof.
intros L Here.
pose proof(YrK[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(YrK[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YdW _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YSR _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygg gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(YdW _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YSR _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yggf=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yggf extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yby g0 ->lower<=clock x ->lreach Yby g0 c x ->YJ c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yl x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(YjC[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcK _ g c x Cut Free(YrK[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y46 in Lv.
destruct(Yfy _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YI3(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yas _ _ _ _(Y8 _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:YZ v).
{ refine(Yld message_mark start v Y46 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Ykln en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YYG in Tail.
destruct(YdW _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yfj(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdbg.
Module Qdbh.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav Qbf QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QY QN QD3 QFj QH8 QcK Qxd QCp Qaf QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdI Qaf QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdbW QjF Qaci Qbf.
Local Opaque evaluate Yi guestAst.
Import QdbX QU Qam QuF Qf1 QdNZ QaM Qbl.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Ywq Yly.
Definition ca_body:=match Yly with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YjC[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybc(strlit "ev")112)after_msg) /\ Yly=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yly/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaD dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdJ _(@Yb3 F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(Yfj _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ymr _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdQ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(YrK[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yly s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YklQ _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yly(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Ymr _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybj v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YdW _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YEw _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(Yfj _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yfj _ _ _ _ _ _ In Here No).
Qed.
End Qdbh.
Module Qdbi.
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
Import Qbfn Qma QcOk QB7 QxP QcNL.
Import QCi QGk QGl QDs Qdl QbZ QT Qag Qca Qil QbQ Qbk QbF QlZ QIC QID QIz QIK Qfb Qsv Qae.
Import Qra QfZ Qvv Qbg3 QeA Qas QZ Qhw QU QC1 QcLv QwB QaF Qaa Qap Qah QaE Qs4 QrE QQ QcOl Qac Qai QJ QbR Qab QGL QcRP QcRQ Qy3 Q1j QcW9 QcOm Qzi QY QN Qkc QG Qaz Qar QkF QiM Qat QcWA.
Import QbfZ Qbfa SiteTracker QjJ Qkm QuF QdMl QJC QdN1 QdN2 QJu QdN3 QdN4 QdN5 QdN6 QdN7 Qf1 QhE QCp QcK Qzv QoQ QH8.
Open Scope N_scope.
Import ListNotations.
Import QbgU QdN8 QdbW QdbX QdbY Qdbh.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->QJ.entry_call w(strlit "start_child")YZq p ls rt -> (exists m,Ya w(strlit "cm")m/\Yl w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhP w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6m w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbfn.create_args=Some vs)in A.
cbn[Qbfn.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YhZ en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:YiA5 s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ym7 w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yca w s _ _ _ _ _ _(Ya0 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YhZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiE3 w s msg Frame Seed Launch)as Start.
destruct(YRP s bs pl rows n bo arr tx log builder msg fence first Start(Yfg w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(YrK _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(Yfj _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a Yf5 s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y7k en0 z).
{ apply Yggl;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yf5,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:Yiz z(strlit "csnap"::YfL)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfL ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi5A s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykkb input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(Yho e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykkc bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ykke bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1(Yho e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Ykkd cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YWY input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ Lz))as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ym7 z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Y8 _ _ _ _ Lz)).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycp bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(Yfr z op entry _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:YcU cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YGn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YhZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yl entry m 104=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya7 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End Qdbi.
Module Qdbj.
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
Import Qra QXZ QfZ Qyi QEF QHf QZ Q8V Qfp Qs4 QrE Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QiM Qat QpG Qno Qan Qa3 Qap QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG QpF Qar.
Import QdB Qaf QGR Qy3 QcP QkF Qkg Qa0 Qko QcOa Qkq QwB Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdMz QdN0 QdN8 QkQ Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Import QbF QtI QdbW Qdbg Qdbi Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfB d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfB d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qca.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YVN d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YkkO root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YkkX input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YkkK cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yej a pre en bs tx Eq Spre))].
refine(conj(Yho e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfg pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiS a pre en _ _ _ _ _ _ Pass(Ypf pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Y8 _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YZq)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End Qdbj.
Module Qdbk.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QkB QaR QN QG QkK QpF.
Import QkF Qat Qux Qko Qqi QdE QiM QtI.
Open Scope N_scope.
Import QdbW Qdbj.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfB d)h ->Yj h=Yj s ->pairs_ok(YfB d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjZ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyC s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnF s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdbk.
Module Qdbl.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav Qbf QaV QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG QD3 QFj QH8 Qag Qca QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdI Qaf Qaq QJ QN.
Import QAM Qa2i QaA4 Qaci.
Local Opaque evaluate Yi guestAst.
Import QdaI Qj9 QjF QaV Qaci Qbf QdaH.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example YkgE:forallb(YaD run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkgE as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdJ _(@Yb3 F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Y8 _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YzE)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yl in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached YfO entry prologue p ->Yj p=Yj entry ->pairs_ok prologue p) ->pairs_ok YfO entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YfO entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qca.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qdbl.
Module Qdbm.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx QdI QkF QiM Qat QAL Qco Qc8 Qg5 QjY Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas QcS Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN Qc5 QG Qae Qbb QD3 QFj QH8 Qag Qca QcK Qxd QbZ QCp Qhw QzN Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdI Qaj Qaq QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdaI QjF Qaci Qaj.
Local Opaque evaluate Yi guestAst.
Import Qdbl QYW QbgU QbgV Q3h Q0S Qdl.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YfO entry ->late_run lower YfO entry ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yz1 entry child cr msg ->reached YfO entry prologue en ->Yj en=Yj entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YfO,entry)))).
{ destruct(evaluate(YfO,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y0C input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhy en child(cr+n2w 103)%w).
{ apply(YuF entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->Yhy x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YuF en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YZn input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfRy input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached YeQ z YfO entry/\reached YfO entry prologue p/\Yj p=Yj entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\YeK(w2n cr)(globals entry) /\Yhy entry child(cr+n2w 103)%w/\ Yl p child 64=Yl z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached YeQ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YeQ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YfO)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
  assert(Gas:Yl x child 64=Yl z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yrz op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YH7 op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybx op m 120)Open)as Length.
destruct(YaxC op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybx op m 120)Length(Ybx op m 40)(Ybx op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl at 1;rewrite Keep.
- change(Yl opened child 64=Yl z m 40);rewrite G64,<-(Ybx op m 40);unfold Yl;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(YuF x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yl at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeQ z ->late_run lower YeQ z ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Ycp bs tx msg fence first z sender ->Ycp bs tx msg fence first z recipient ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YeQ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfr z op p _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:YcU cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YGn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yd0 p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycp bs tx msg fence first z key ->Ycp bs tx msg fence first entry key).
{ intros key K0;apply(YgB p entry);[intros Ow;apply YhE;exact(eq_sym Ep)|exact(YgB z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yl;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End Qdbm.
Module Qdbn.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import Qaf Qaq SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC QpT Qm9 Qlk QaN Qlt Qos Qkm QjJ Quk QsU Qtj QB7 QzN QIw QAM.
Import Quk QsU Qtj QB7 QzN QIw QS4 QdNU Qbtg Qbtf Qa58 QAM QxZ QdaI Qdbl Qdbm.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybn s c x ->YJ c(strlit "start_child")a ->exists v,reached Ybn s message_site v/\lreach message_site v c x/\YCO call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(Ymr _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdW _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Ymr _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YVy(snd YxW))u c x)in L3.
destruct(YdW _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ Bad Here N1)|].
destruct(YapU _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxW)u)in Dr;rewrite S1 in L4,Dr.
destruct(Ymr _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YE0=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybg key YE0 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YJ c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yl x m 40=panSem.Word g0/\Yl x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Y8 _ _ _ _ L)as Visit.
unfold Qt9.child_msg_site,Ybn in L;rewrite YapS in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YI3(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YPx en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YdW _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yfj(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh9U v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YklK v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh9T en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YapP en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->pairs_ok YeQ(YhZ e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->Yl z m 40=panSem.Word gas ->Yl z m 96=panSem.Word size ->pairs_ok YeQ z) ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qdbn.
Module Qdbo.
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
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QtI QyF QLQ.
Open Scope N_scope.
Import ListNotations.
Import QWj QcZ9 QcZ1 Qee Qge QAO QdaI Qdba.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx ->YdU s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yidy input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiVc o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdbo.
Module Qdbp.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtI Qft Qq7 Qc5 QyF QAO QxZ.
Open Scope N_scope.
Import Qee Qge QPL QdaI Qdbn Qdbo.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdbp.
Module Qdbq.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QdI QkF QiM Qat QGm QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QJd QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QJu QhE.
Import QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QHw QC1 QHr QJj QbF Qw7 QJ Qab Qzi Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa Qlk Qkm QjJ QzN Qhw Qq8 QiX QAM.
Import QzN Qhw Qq8 QiX QS4 QdNg Qdbn QAM QxZ QdaI Qdbl Qdbm.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Y6f en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yklk en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiP z m ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg07 p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdbq.
Module Qdbr.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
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
Import QpG Qqv Qll QrK QrJ QrB QrO QuQ QrQ Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qag Qca Qil QiK QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QaF FrameIterationWork Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QkF Qat Qux QiM QtI QNA QEt QlI Qcu Qkc Qb1 Qkm.
Import QAM QxZ.
Open Scope N_scope.
Import ListNotations.
Import QRW QdaI Qdbq Qdba.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Ykkf b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdbr.
Module Qdbs.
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
Import QpG Qdl QhH Qb1 QdM Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtI Qft Qq7 Qc5 QyF QAO QxZ.
Open Scope N_scope.
Import Qee Qge QPL QdaI Qdbn Qdbo QaF QcYy QRW Qdba Qdbr.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002) ->eval s Yar=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yj h=Yj s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(YeG x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(Yidg input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdbs.
Module Qdbt.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import Qaq SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu QhE.
Import QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ Qkq QHw QC1 QHr QJj QbF Qac Qw7 Qai QJ Qab Qzi QY QG.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QJC Qos Qkm QjJ QAM.
Import QS4 QAM QxZ QdaI Qdbl Qdbm.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaI QiZ Qf7 Qmo Qbl Qav Qcc Qkq Qyi QIU QuF QdMl Qdbn QdNk.
  Local Abbreviation creation_calls:=(YjC[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcK=Some Y46/\ excludes_site(YjC[strlit "start_child"])(fun _=>true)(before_mark message_mark YcK)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaD message_mark Ynx)(functions guestAst)=true/\ forallb(YaD message_mark Ykd)(functions guestAst)=true/\excludes_site message_mark Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->exists m,reached Yby g YcK m/\lreach YcK m c x.
Proof.
intros L Here.
pose proof(YrK[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(YrK[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YdW _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YSR _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygg gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(YdW _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YSR _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yggf=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yggf extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yby g0 ->lower<=clock x ->lreach Yby g0 c x ->YJ c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yl x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(YjC[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcK _ g c x Cut Free(YrK[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y46 in Lv.
destruct(Yfy _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YI3(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yas _ _ _ _(Y8 _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:YZ v).
{ refine(Yld message_mark start v Y46 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Ykln en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YYG in Tail.
destruct(YdW _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yfj(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdbt.
Module Qdbu.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav Qbf QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QY QN QD3 QFj QH8 QcK Qxd QCp Qaf QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdI Qaf QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import QdaI QjF Qaci Qbf.
Local Opaque evaluate Yi guestAst.
Import Qdbl QU Qam QuF Qf1 QdNZ QaM Qbl.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Ywq Yly.
Definition ca_body:=match Yly with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YjC[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybc(strlit "ev")112)after_msg) /\ Yly=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yly/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaD dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdJ _(@Yb3 F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(Yfj _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ymr _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdQ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(YrK[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yly s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YklQ _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yly(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Ymr _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybj v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YdW _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YEw _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(Yfj _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yfj _ _ _ _ _ _ In Here No).
Qed.
End Qdbu.
Module Qdbv.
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
Import Qbfn Qma QcOk QB7 QxP QcNL.
Import QCi QGk QGl QDs Qdl QbZ QT Qag Qca Qil QbQ Qbk QbF QlZ QIC QID QIz QIK Qfb Qsv Qae.
Import Qra QfZ Qvv Qbg3 QeA Qas QZ Qhw QU QC1 QcLv QwB QaF Qaa Qap Qah QaE Qs4 QrE QQ QcOl Qac Qai QJ QbR Qab QGL QcRP QcRQ Qy3 Q1j QcW9 QcOm Qzi QY QN Qkc QG Qaz Qar QkF QiM Qat QcWA.
Import QbfZ Qbfa SiteTracker QjJ Qkm QuF QdMl QJC QdN1 QdN2 QJu QdN3 QdN4 QdN5 QdN6 QdN7 Qf1 QhE QCp QcK Qzv QoQ QH8.
Open Scope N_scope.
Import ListNotations.
Import QbgU QdN8 QdaI Qdbl Qdbm Qdbu.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->QJ.entry_call w(strlit "start_child")YZq p ls rt -> (exists m,Ya w(strlit "cm")m/\Yl w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhP w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6m w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbfn.create_args=Some vs)in A.
cbn[Qbfn.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YhZ en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:YiA5 s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ym7 w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yca w s _ _ _ _ _ _(Ya0 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YhZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiE3 w s msg Frame Seed Launch)as Start.
destruct(YRP s bs pl rows n bo arr tx log builder msg fence first Start(Yfg w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(YrK _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(Yfj _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a Yf5 s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y7k en0 z).
{ apply Yggl;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yf5,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:Yiz z(strlit "csnap"::YfL)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfL ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi5A s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykkb input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(Yho e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykkc bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ykke bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1(Yho e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Ykkd cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YWY input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ Lz))as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ym7 z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Y8 _ _ _ _ Lz)).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycp bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(Yfr z op entry _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:YcU cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YGn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YhZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yl entry m 104=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya7 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End Qdbv.
Module Qdbw.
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
Import Qra QXZ QfZ Qyi QEF QHf QZ Q8V Qfp Qs4 QrE Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QiM Qat QpG Qno Qan Qa3 Qap QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG QpF Qar.
Import QdB Qaf QGR Qy3 QcP QkF Qkg Qa0 Qko QcOa Qkq QwB Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdMz QdN0 QdN8 QkQ Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Import QbF QtI QdaI Qdbt Qdbv Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfB d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfB d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qca.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YVN d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YkkO root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YkkX input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YkkK cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yej a pre en bs tx Eq Spre))].
refine(conj(Yho e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfg pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiS a pre en _ _ _ _ _ _ Pass(Ypf pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Y8 _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YZq)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End Qdbw.
Module Qdbx.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QkB QaR QN QG QkK QpF.
Import QkF Qat Qux Qko Qqi QdE QiM QtI.
Open Scope N_scope.
Import QdaI Qdbw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfB d)h ->Yj h=Yj s ->pairs_ok(YfB d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjZ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyC s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnF s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdbx.
Module Qdby.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qeb Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QaF QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ Qeb.
Import QZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng Qpd QQ QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 QvX QuX QuO.
Open Scope N_scope.
Import QvT QhE.
Import Qeb Qee Qge Qa2 Qft QuO QuX Qnn SiteTracker QAM Qf1 QRW QtY IRBackCapBuilderShift QpF.
Import QdaG QdaI QdNA QdNB Qdbp Qdbs Qdbx QdaH.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YlF x ->Yj s=Yj x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Ykki x ev credit Act Pot)as Low.
split;[apply(Yty x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybw,Yl in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ YmJ Ykkj))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ YmJ Ykkj))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfB d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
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
Example round_closed:forallb(YqG(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YmO(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Ykkh f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->forall e,reached YR s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YRr 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(Yvq 3 _ _ _ _ At)(YBl 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(Yvq 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qdby.
Module Qdbz.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import FrameIterationWork.
Import Qu0 QvX.
Open Scope N_scope.
Import QvT QhE.
Import Qee Qa2 SiteTracker QAM QRW IRBackCapBuilderShift.
Import QdaG QdbV QdbW Qdbc Qdbf Qdbk.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->QdbT.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ya8 _ _ _(Yab _ _ Qdby.done_pairs_hold QdNq.done_pairs_hold)).
intros input ctxt s0 k[B P]s t At Run;split;[exact(B s t At Run)|exact(P s t At Run)].
Qed.
End Qdbz.
Module Qdc0.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qoq Qcg QhT.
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
Import Qbe QT Qap QN QQ Qa7 Qum QbM QcO Qab.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qoq Qcg QhT QBB QcO QsL Qfo Qtm QIm QH2 QBL QtH QDg QrL QIL QIH QrU QIM QIN QdbT.
Open Scope N_scope.
Local Opaque walk known YbL Yea.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt witness_rate root start p n ->Ybt lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):YcM witness_rate root start(Qff.Ybh hot_layers) ->List.Forall(Yb2 lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdbU QEz Qsa.
Definition split_rows price m:=Yel lean_rate(known m sharp_rows)Yea 200 Yyi(hot_rows++Y6B lean_rate m[Ydy price]).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YtU root start f args out) ->List.Forall(Yb2 lean_rate root start)R ->YuJ lean_rate m R split_all=Some n ->Ybt lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Y5E s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YD4(YED lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YED in Q.
destruct(walk_ok lean_rate _ Yea R root start A(YiE root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=YbL Yj0 in YuJ lean_rate m(split_rows price m)split_all.
  Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaI(YbL Yj0)) [(dispatch_name,done_flat)]Yex with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaI(YbL Yj0)) [(dispatch_name,done_flat)]Yex=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Yb2 lean_rate root start(Ydy price) -> (let m:=YbL gs in YuJ lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(YaW root start)gs ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Ybt lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Yhp _ _ _ G)_ Check).
unfold split_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Y6B;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yel lean_rate(known m sharp_rows)Yea 200 YE2[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yea(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiL)].
Lemma revert_exit_checked:YdF(exit_cost(YbL lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YaW root start)lower_given ->Ybt lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yea _ root start(Yhp _ _ _ G) (YiE root start)_ 200%nat _[]_ s(YdT _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNq.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR lean_rate s YR price).
Theorem finished_dear:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qdbz.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ hot_environment(Yab _ _ YQL undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YaW YR s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:YcM witness_rate YR s(Qff.Ybh hot_layers)).
{ intros f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:YcM lean_rate YR s(Qff.Ybh[(dispatch_name,done_flat)])).
{ apply Ywp.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YQB in D;injection D as _<- _;exact(marked_dispatch _ _ Yj0 pre_new done_flat(QdbU.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YDH _ _ _ Gm)as Env.
assert(GU:List.Forall(YaW YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdK _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YaW YR s)new_given).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YaW YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdK _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YaW YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+(28+revert_exit_flat))eq_refl _).
refine(YPI _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
Qed.
End Qdc0.
Module Qdc1.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qoq Qcg QhT.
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
Import Qbe QT Qap QN QQ Qa7 Qum QbM QcO Qab.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qoq Qcg QhT QBB QcO QsL Qfo Qtm QIm QH2 QtH QDg QrL QIL QIH QrU QFh QIM QIN QdbT.
Open Scope N_scope.
Local Opaque walk known YbL Yea.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt witness_rate root start p n ->Ybt lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):YcM witness_rate root start(Qff.Ybh hot_layers) ->List.Forall(Yb2 lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdbU Qsa Qdc0 QAX QBd.
Definition restore_given:=List.app QAX.new_given[(strlit "state_restore",YIf)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiL)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbL lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YdF(exit_cost(YbL lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YaW root start)lower_given ->Ybt lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yea _ root start(Yhp _ _ _ G) (YiE root start)_ 200%nat _[]_ s(YdT _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNq.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR lean_rate s YR price).
Theorem finished_dear:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qdbz.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ hot_environment(Yab _ _ YQL undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YaW YR s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:YcM witness_rate YR s(Qff.Ybh hot_layers)).
{ intros f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:YcM lean_rate YR s(Qff.Ybh[(dispatch_name,done_flat)])).
{ apply Ywp.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YQB in D;injection D as _<- _;exact(marked_dispatch _ _ Yj0 pre_new done_flat(QdbU.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YDH _ _ _ Gm)as Env.
assert(GU:List.Forall(YaW YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdK _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YaW YR s)new_given).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YaW YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdK _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YaW YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(YPI _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
Qed.
End Qdc1.
Module Qxq.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QaH QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qeb Qbp QT QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QaF QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ Qeb.
Import QZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng Qpd QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 QvX QuX QuO.
Open Scope N_scope.
Import QvT QhE.
Import Qeb Qee Qge Qa2 Qft QuO QuX Qnn SiteTracker QAM Qf1 QRW QtY IRBackCapBuilderShift QpF.
Import Qa6f QdaG QdbV QdbW QdNA QdNB Qdbc Qdbf Qdbk.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YlF x ->Yj s=Yj x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Ykki x ev credit Act Pot)as Low.
split;[apply(Yty x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybw,Yl in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ YmJ Ykkj))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ YmJ Ykkj))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfB d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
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
  Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_alt_bn128_pairing_check"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(YqG(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YmO(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h Ylw e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Ykkh f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YRr 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(Yvq 3 _ _ _ _ At)(YBl 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(Yvq 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qxq.
Module Qdc2.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QrU QdbT.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU.
  Import QI1.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykdm trie_given(YBM trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaI leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaI leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app Yj0[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(YbL extras)sharp_rows)Yea 100%nat[] (Yh guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=Yel lean_rate(known(YbL extras)sharp_rows)Yea 200 names[(strlit "ws_get_account_optional",([top],66322741437990));Ydy pre_new].
End Qdc2.
Module Qdc3.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcn Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qoq Qcg QhT.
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
Import Qbe QT Qap QN QQ Qa7 Qum QbM QcO Qab.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcn Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qoq Qcg QhT QBB QcO QsL Qfo Qtm QIm QH2 QBL QtH QDg QrL QIL QIH QrU QIM QIN QdbT.
Open Scope N_scope.
Local Opaque walk known YbL Yea.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt witness_rate root start p n ->Ybt lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):YcM witness_rate root start(Qff.Ybh hot_layers) ->List.Forall(Yb2 lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yel lean_rate(known m sharp_rows)Yea 200 Yyi(hot_rows++Y8I lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YtU root start f args out) ->List.Forall(Yb2 lean_rate root start)R ->YuJ lean_rate m R split_all=Some n ->Ybt lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Y5E s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YD4(YED lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YED in Q.
destruct(walk_ok lean_rate _ Yea R root start A(YiE root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=YbL Yj0 in YuJ lean_rate m(split_rows m)split_all.
  Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=YbL gs in YuJ lean_rate m(split_rows m)split_all=Some q) ->List.Forall(YaW root start)gs ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Ybt lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yhp _ _ _ G)_ Check).
unfold split_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkeT _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yel lean_rate(known m sharp_rows)Yea 200 YE2[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yea(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiL)].
Lemma revert_exit_checked:YdF(exit_cost(YbL lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YaW root start)lower_given ->Ybt lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yea _ root start(Yhp _ _ _ G) (YiE root start)_ 200%nat _[]_ s(YdT _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor].
- intros x a v A;discriminate A.
Qed.
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaI(YbL Yj0)) [(dispatch_name,mark_flat)]Yex=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->Yyx lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Given(Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ hot_environment(Yab _ _ YQL undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(YaW YR s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:YcM witness_rate YR s(Qff.Ybh hot_layers)).
{ intros f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:YcM lean_rate YR s(Qff.Ybh[(dispatch_name,mark_flat)])).
{ apply Ywp.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YQB in D;injection D as _<- _;exact(marked_dispatch _ _ Yj0 mark_flat mark_checked Gm B). }
pose proof(YDH _ _ _ Gm)as Env.
assert(GU:List.Forall(YaW YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdK _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YaW YR s)new_given).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YaW YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdK _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YaW YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+(mark_select+5))eq_refl _).
refine(YPI _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
Qed.
End Qdc3.
Module Qdc4.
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
Import QG Qgr QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qfl QaP QbM.
Import Qcz QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qcg.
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
Import Qbe QT Qap QQ Qa7 Qum QbM Qab.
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
Import QG Qgr QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qfl QaP QbM.
Import Qcz QJ.
Import QjS QeC FrameIterationWork.
Import Qhf Qcg Qfo QdbT.
Open Scope N_scope.
Local Opaque walk known YbL Yea.
Import Qcm Qcz.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=price+rate*room s).
End Qdc4.
Module Qdc5.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qak Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QfW QyS Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QY QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn QcR Qej Qa2 Qdx Qcz Qcg Qff QsL QsJ.
Import QsJ.
Open Scope N_scope.
Import ListNotations.
Import Qnv QhT QGP QKa QeW Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QIV Qff QJL QdUO QdUX Qdc4 QdUS QdUZ QKb.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YLp QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)rate cheap) ->Yyx rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR rate s YR high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt rate Yae sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal Yz9(Yz9+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5(Yab _ _ Split(Yab _ _ Med Cl)))(Yab _ _(Yab _ _(Yab _ _ Dear Done)Yl1U) (Yab _ _ Ycn(Ykev _ 3(Yab _ _ Ycn Yei)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Yef in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykeu input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YYs cheap dear terminal rate _ _(YlS rate _ _ Yae sys YR terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdUZ.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(reached_trans _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(reached_trans _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(Yl4R s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YGB _ _ _ P L)_)));lia.
Qed.
End Qdc5.
Module Qdc6.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QdbT.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdc2.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match YhY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdF(YhY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdc6.
Module Qdc7.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qoq Qds Qfo Qcg.
Import words.
Import QEz QF2 Qcl Qcn Qsa QdNq QsT QdbT.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QdbU.
Import QpU Qdc2.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Lemma leaf_given {F} root(start:state 64 F):YaW root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YaW root start)trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YPk root start trie_given(YBM trie_given)(strlit "ws_account_leaf") (YMa root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YaW root start)extras ->Yb2 lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yhp root start extras G) (YiE root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Qdc6 QdUX.
Theorem quick_given quick_price(checked:YdF(YhY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YkR Yfd ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _ G(Yab _ _ YwR Qdbz.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YaW YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykjl YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price Gm _(YdT _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Yla;[exact(Yhp _ _ _ Gm)|apply YiE|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdc7.
Module Qdc8.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QdbT.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdc2.
Definition quick_price:N:=Eval vm_compute in match YhY account_rates lean_rate extras[84;85;240;245]paid_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdF(YhY account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdc8.
Module Qdc9.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qoq Qds Qfo Qcg.
Import words.
Import QEz QF2 Qnv Qcl Qcn Qsa QdNq QsT QdbT.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QdbU.
Import QpU Qdc2.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Lemma leaf_given {F} root(start:state 64 F):YaW root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YaW root start)trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YPk root start trie_given(YBM trie_given)(strlit "ws_account_leaf") (YMa root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YaW root start)extras ->Yb2 lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yhp root start extras G) (YiE root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:YdF(YhY account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true):YkR Yfd ->covered_starts(fun _ _ s0 k=>YLp QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _ G(Yab _ _ YwR Qdbz.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YaW YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykjl YR s account_rates lean_rate extras[84;85;240;245]paid_ranges quick_price Gm _(YdT _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Yla;[exact(Yhp _ _ _ Gm)|apply YiE|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdc9.
Module QdcA.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ.
Import QjS QlB QeC FrameIterationWork Qa8 QbA.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT QN Qay Qa7 Qum QbM.
Import Qds Qfo Qcg QF2 QdbT QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import QbA Qem QeN Qbx.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qa8 Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg QlB.
Import QGP QeW QKA QdbT.
Import QKB Qt1 QmX QlU Qhc QmY QmP.
Import QLI.
Import Base.
Import list.
Import QN QT Qa8 Qbx Qds QeC Qv8 Qhc Qfo QmP QmY QlU Qkw QmX QbA QnR Qrl Qqj.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QaP QeQ Qay QbM QbA QT QN Qds Qa8 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition quick_low:YoP:=YoX|+(strlit"u256_divmod",Y8y)|+(strlit"u256_div",Yl3q)|+(strlit"u256_mod",Yl3u)|+(strlit"u256_mulmod",YLo)|+(strlit"u256_addmod",YLo)|+(strlit"fn_mul",Yl40)|+(strlit"trie_lookup",QI1.trie_lookup_price).
Lemma quick_low_env F:@Ydq F(YaI quick_low).
Proof.
unfold quick_low.
refine(YsB _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(QI1.trie_lookup_work F)]].
refine(YsB _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl41 F)]].
refine(YsB _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Yl3z F)]].
refine(YsB _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Yl3y F)]].
refine(YsB _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl3v F)]].
refine(YsB _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl3r F)]].
refine(YsB _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl3p F)]].
exact(@YHQ F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(YkVp trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply YkVr;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YSl F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known YbL all_loops Y9e.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(YbL P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in Y9e(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(YaW root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Yhp root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YAs root start op_loops.
Proof.
exact(YkUi root start _(Yl48 F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End QdcA.
Module QdcB.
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
Import QU QT Qao QQ QN Qbx Qbn QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import panSem panProps.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 Qbx QGO QFy Qhc QGt Qbn QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qyl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf.
Import Qbe QT QN QQ Qao Qay Qa7 Qum QbM.
Import QU.
Import Qcz Qds Qfo Qcg QF2 Qnv QdNq QdbT QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QU QeG Qa3 QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ Qdx Qcz Qcg QHI QIO QrP QsJ.
Import QrP QsJ Qnv QGP QKa QeW QKA QdbT.
Import QKB Qt1 QmX Qhc QmY.
Import Base.
Import Qbn Qao QN QT QU QQ Qbx Qds QeC Qhc Qfo QmY QmX QnR Qrl Qqj.
Import Lia List.
Import Qds Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QzV QiA QlQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=Ydc f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=Ydc f(strlit "alloc")||Ydc f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAF.YAL evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAF.YwT evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAF.YAL evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(Yc8 f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAF.YAL evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(Yc8 f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAF.YwT evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(Yc8 f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAF.YwT evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAF.YAL evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAF.YwT evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes(c:word 64):32<=w2n(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2)mod 18446744073709551616=2*q/\r=q)by(exists(((a*2)mod 18446744073709551616)/2),(((a*2)mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q&_& -> &_);lia.
Qed.
Lemma alloc_entry:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP(locals s) (strlit "ncap")=Some(ValWord(word_mul c(n2w 2))).
Definition eats(I:state 64 F ->Prop)p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s/\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I(Dec key sh e q)d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;exact(Q(set_var key v s)z o(K s v Is Ev)M H B S).
Qed.
Definition still(p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->Qcg.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(Yl4E p s u _ St L S)as X;discriminate X.
- destruct(YdS p s u None Fl M H L eq_refl)as(X&Y).
assert(Iu:even u)by(destruct Is as(c&C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(YI _ _ _ _ L M)Y E S)as(X2&Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->eats even q b ->eats even(DecCall key sh(strlit "alloc") [e]q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite<-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(YTL en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YI _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:Qcg.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(YdS p s t r Ok M H E(YGi r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats(fun _=>True) (Yh guestFn_htab_grow)32.
Proof.
refine(eats_dec _(fun _=>True)_ _ _ _ _ _(fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP(locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as<-;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v(c&C)_;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w(c&C)Ev;cbn[eval]in Ev.
replace w with(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as<-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match YaI YoX(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yb1 F YA(Yh guestFn_htab_grow)grow_flat.
Proof. refine(Ykdc YoX "htab_grow" _ _ YHQ _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Ybs lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(Yc8 m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End QdcB.
Module QWv.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import QT3 QUT.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma res_other {F} (s:state 64 F)y o x:x<>y ->FLOOKUP(res_var(locals s) (y,o))x=FLOOKUP(locals s)x.
Proof. intro D;destruct o;cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite finite_map.DOMSUB_FLOOKUP_THM];destruct(decide _);first[congruence|reflexivity]. Qed.
Lemma set_same {F} (s:state 64 F)y v:FLOOKUP(locals(set_kvar Local y v s))y=Some v.
Proof. change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma set_other {F} (s:state 64 F)y v x:x<>y ->FLOOKUP(locals(set_kvar Local y v s))x=FLOOKUP(locals s)x.
Proof. intro D;change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma le_cost_eq c n k:k=n ->le_cost c k(addc c n).
Proof. intros ->;apply le_cost_base. Qed.
Section Sound.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Hypothesis Gs:forall f,@spec_ok F f(G f).
Lemma called_spec s f(vs:list(panSem.v 64))body ls rt r t k:mapped s ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k -> (exists ps,FLOOKUP Yi f=Some(ps,(body,rt))) /\(forall n,fst(G f)=Some n ->k<=n) /\(forall z v,snd(G f)=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
Proof.
intros M L E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
split;[exists ps;reflexivity|].
refine(Gs f ps b sh D vs(set_locals _(dec_clock s))r t k M eq_refl _ E Nt W).
clear -Sh;induction Sh;constructor;assumption.
Qed.
Section Loop.
Variable q:prog 64.
Variable e:exp 64.
Variable W:zenv ->cost ->option(list(zenv*cost)).
Hypothesis Ws:forall l c out s r t k,W l c=Some out ->mapped s ->holds l s ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YA q s=Some k ->concl B c out r t k.
Hypothesis St:stable J W e=true.
Lemma while_split s r t k:evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While e q)s=Some k -> (exists v,eval s e=Some v/\forall w,v<>ValWord w) \/eval s e=None \/exists w,eval s e=Some(ValWord w) /\ ((w=n2w 0/\r=None/\t=s/\k=YA(While e q)) \/ (w<>n2w 0/\clock s<>0/\exists o u j,evaluate(q,dec_clock s)=(o,u) /\source_work YA q(dec_clock s)=Some j/\o<>Some TimeOut/\ ((Ykh o=true/\exists h,evaluate(While e q,u)=(r,t) /\source_work YA(While e q)u=Some h/\k=YA(While e q)+(j+h) /\clock u<clock s) \/ (Ykh o=false/\(o=Some panSem.Break \/r=o) /\t=u/\k=YA(While e q)+j)))).
Proof.
intros E Nt Wk;rewrite YaO in Wk;cbn[work_layer]in Wk;unfold Yam in Wk.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|right;left;reflexivity].
destruct v as[[w]| |];[|left;eexists;split;[reflexivity|intros w X;discriminate X]..].
right;right;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in*.
- left;apply bool_decide_spec in Z;injection Wk as<-;injection E as<- <-;split;[exact Z|split;[reflexivity|split;[reflexivity|lia]]].
- right;split;[intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence|].
destruct(N.eqb_spec(clock s)0)as[C0|C0];cbn[negb]in*;[injection E as<- _;contradiction|split;[exact C0|]].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(q,dec_clock s))as[o u]eqn:Q.
rewrite<-?YaO in Wk.
destruct(Yaz YA q(dec_clock s))as[j Jq];rewrite Jq in Wk.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
exists o,u,j;split;[reflexivity|split;[exact Jq|split;[exact Good|]]].
assert(Ck:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Q)as Lk;cbn in Lk;lia).
destruct o as[[]|];cbn[Ykh]in*;first[left;split;[reflexivity|];destruct(Yaz YA(While e q)u)as[h Hh];exists h;split;[exact E|split;[exact Hh|split;[|exact Ck]]];change(source_work YA(While e q)u)with(source_work YA(While e q)u)in Wk;rewrite Hh in Wk;injection Wk as<-;lia|right;split;[reflexivity|];injection E as<- <-;split;[first[left;reflexivity|right;reflexivity]|split;[reflexivity|injection Wk as<-;lia]]].
Qed.
Lemma steady n:forall s r t,clock s<n ->mapped s ->(exists j,List.In j J/\holds j s) ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->concl B None(jexits J e)r t 0.
Proof.
induction n as[|n IH]using N.peano_ind;[intros;lia|];intros s r t Ck M(j&Ij&H)E Nt.
destruct(Yaz YA(While e q)s)as[k Wk].
pose proof(proj1(List.forallb_forall _ _)St j Ij)as Sj;cbv beta in Sj.
destruct(while_split s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> &_)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false j,None);split;[|split;[exact(rf_ok j s e _ H Ev)|exact I]].
unfold jexits;apply List.in_map_iff;exists j;split;[reflexivity|apply List.filter_In;split;[exact Ij|]].
destruct(gk e j)as[[]|]eqn:Gk;try reflexivity;pose proof(gk_ok j s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
- pose proof(rf_ok j s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true j) (dec_clock s))by(exact(Ykbd _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps,W(rf e true j)None=Some ps/\List.forallb(fun b=>inJ J(fst b))ps=true).
{ destruct(gk e j)as[[]|]eqn:Gk;[|pose proof(gk_ok j s e _ _ H Ev Gk);congruence|];(destruct(W(rf e true j)None)as[ps|];[exists ps;split;[reflexivity|exact Sj]|discriminate Sj]). }
destruct Ps as(ps&Wp&In0).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&_&_&Ck2)|(Rp&Ro& -> &_)].
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&_).
refine(IH u r t ltac:(lia) (YI _ _ _ _ Q(M:mapped(dec_clock s))) (inJ_ok J _ _ Ha(proj1(List.forallb_forall _ _)In0 a Ia))E2 Nt).
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
intro Z;destruct(C Z)as(x&X&_);discriminate X.
Qed.
Lemma unroll_ok n:forall l c out s r t k,unroll J W e(YA(While e q))n l c=Some out ->mapped s ->holds l s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While e q)s=Some k ->concl B c out r t k.
Proof.
induction n as[|n IH];intros l c out s r t k U M H E Nt Wk;[discriminate U|cbn[unroll]in U].
destruct(while_split s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> & ->)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false l,addc c(YA(While e q)));split;[|split;[exact(rf_ok l s e _ H Ev)|apply le_cost_base]].
destruct(gk e l)as[[]|]eqn:Gk.
+pose proof(gk_ok l s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
+injection U as<-;left;reflexivity.
+destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|];[|discriminate U];injection U as<-;left;reflexivity.
- pose proof(rf_ok l s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true l) (dec_clock s))by(exact(Ykbd _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps xs,W(rf e true l) (addc c(YA(While e q)))=Some ps/\every(fun b=>if inJ J(fst b)then Some(jexits J e)else unroll J W e(YA(While e q))n(fst b) (snd b))ps=Some xs/\forall a,List.In a xs ->List.In a out).
{ destruct(gk e l)as[[]|]eqn:Gk;[|pose proof(gk_ok l s e _ _ H Ev Gk);congruence|];(destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|]eqn:Ex;[|discriminate U];injection U as<-;exists ps,xs;split;[reflexivity|split;[exact Ex|intros a Ia;first[exact Ia|right;exact Ia]]]). }
destruct Ps as(ps&xs&Wp&Ex&Sub).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&W2& -> &Ck2)|(Rp&Ro& -> & ->)].
+apply concl_add.
destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&La);destruct(every_in _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(YI _ _ _ _ Q(M:mapped(dec_clock s)))as Mu.
refine(concl_sub B _ oo out r t _(fun b Ib=>Sub b(Sb b Ib))_).
refine(concl_after B _(snd a)h h2 oo r t La _).
destruct(inJ J(fst a))eqn:Ij.
*injection Go as<-;pose proof(steady(clock u+1)u r t ltac:(lia)Mu(inJ_ok J _ _ Ha Ij)E2 Nt)as Sd.
destruct r as[[]|];cbn[concl]in Sd|-*;try exact Sd.
-- intro Z;destruct(Sd Z)as(x&X&_);discriminate X.
-- destruct Sd as(b&Ib&Hb&_);exists b;split;[exact Ib|split;[exact Hb|]].
unfold jexits in Ib;apply List.in_map_iff in Ib as(j& <- &_);exact I.
*exact(IH _ _ _ u r t h2 Go Mu Ha E2 Nt W2).
+apply concl_add;destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
exact C.
Qed.
End Loop.
Theorem zw_ok fuel:forall p l c out s r t k,zw G J B fuel l c p=Some out ->mapped s ->holds l s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->concl B c out r t k.
Proof.
induction fuel as[|fuel IH];intros p l c out s r t k Q M H E Nt Wk;[discriminate Q|cbn[zw]in Q].
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- injection Q as<-;rewrite YaO in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;injection Wk as<-.
exists(l,addc c(YA panLang.Skip));split;[left;reflexivity|split;[exact H|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p)as[ps|]eqn:Qp;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
rewrite YaO in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;exact I].
rewrite<-?YaO in Wk.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in*.
destruct(evaluate(p,set_var y v s))as[o z]eqn:Bd;injection E as<- <-.
destruct(Yaz YA p(set_var y v s))as[j Jq];rewrite Jq in Wk;injection Wk as<-.
apply concl_add.
assert(H2:holds(killx y l) (set_var y v s)).
{ apply(Ykbc l s);[exact H|intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]. }
assert(H3:holds(match ef l e with Some f=>((y,None),f)::killx y l|None=>killx y l end) (set_var y v s)).
{ destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;cbn[kexp eval set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;destruct(decide _);[|congruence];injection U as<-;exact(ef_ok l s e f v H Fe Ev)]. }
pose proof(IH p _ _ _(set_var y v s)o z j Qp M H3 Bd Nt Jq)as C.
destruct o as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(a&Ia&Ha&La);exists(killx y(fst a),snd a);split;[apply List.in_map_iff;exists a;split;[reflexivity|exact Ia]|split;[|exact La]].
apply(Ykbc(fst a)z);[exact Ha|intros x Dx;exact(res_other _ y _ x Dx)].
- destruct vk;injection Q as<-;rewrite YaO in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E; (destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I]);(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;exact I]);injection E as<- <-;injection Wk as<-; (eexists;split;[left;reflexivity|split;[|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]]);cbn[fst].
+assert(H2:holds(killx y l) (set_kvar Local y v s)).
{ apply(Ykbc l s);[exact H|intros x Dx;exact(set_other s y v x Dx)]. }
destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;change(FLOOKUP(locals(set_kvar Local y v s))y=Some u)in U;rewrite set_same in U;injection U as<-;exact(ef_ok l s e f v H Fe Ev)].
+apply(Ykbd _ s);[reflexivity|exact H].
- injection Q as<-;rewrite YaO in Wk;cbn[work_layer]in Wk;injection Wk as<-.
assert(R:r=None \/r=Some panSem.Error).
{ clear -E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto. }
destruct R as[->| ->];[|exact I].
destruct(Ykbf l s t d e M H E)as(_&Hs);eexists;split;[left;reflexivity|split;[exact Hs|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p1)as[ps|]eqn:Q1;[|discriminate Q].
rewrite YaO in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:L1;rewrite<-?YaO in Wk;destruct(Yaz YA p1 s)as[j Jq];rewrite Jq in Wk.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p1 _ _ _ s o u j Q1 M H L1 No Jq)as C.
destruct o as[o|].
+injection E as<- <-;injection Wk as Kk;assert(Xk:YA(Seq p1 p2)+(j)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply concl_add;destruct o;cbn[concl]in C|-*;try exact C;destruct C.
+destruct(Yaz YA p2 u)as[h Hw];rewrite Hw in Wk;injection Wk as Kk;assert(Xk:YA(Seq p1 p2)+(j+h)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply concl_add.
destruct C as(a&Ia&Ha&La);destruct(every_in _ _ _ Q a Ia)as(oo&Go&Sb).
refine(concl_sub B _ oo out r t _ Sb(concl_after B _(snd a)j h oo r t La _)).
exact(IH p2 _ _ _ u r t h Go(YI _ _ _ _ L1 M)Ha E Nt Hw).
- rewrite YaO in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:Ev;try solve[injection E as<- <-;exact I].
rewrite<-?YaO in Wk.
pose proof(rf_ok l s e w H Ev)as Hr;pose proof(gk_ok l s e w)as Gk.
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
+destruct(Yaz YA p2 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply concl_add.
destruct(gk e l)as[[]|];[pose proof(Gk true H Ev eq_refl)as X;discriminate X|exact(IH p2 _ _ _ s r t j Q M Hr E Nt Jq)|].
destruct(zw _ _ _ _ _ _ p1)as[x|];[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|]eqn:Q2;[|discriminate Q];injection Q as<-.
exact(concl_sub B _ z _ r t j(fun a Ia=>List.in_or_app _ _ _(or_intror Ia)) (IH p2 _ _ _ s r t j Q2 M Hr E Nt Jq)).
+destruct(Yaz YA p1 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply concl_add.
destruct(gk e l)as[[]|];[exact(IH p1 _ _ _ s r t j Q M Hr E Nt Jq)|pose proof(Gk false H Ev eq_refl)as X;discriminate X|].
destruct(zw _ _ _ _ _ _ p1)as[x|]eqn:Q1;[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|];[|discriminate Q];injection Q as<-.
exact(concl_sub B _ x _ r t j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia)) (IH p1 _ _ _ s r t j Q1 M Hr E Nt Jq)).
- destruct(stable _ _ _)eqn:Sb;[|discriminate Q].
exact(unroll_ok p e(fun l0 c0=>zw G J B fuel l0 c0 p) (fun l0 c0 out0 s0 r0 t0 k0 Q0=>IH p l0 c0 out0 s0 r0 t0 k0 Q0)Sb 5%nat l c out s r t k Q M H E Nt Wk).
- assert(Kd:exists tgt,kind=Some tgt)by(destruct kind;[eauto|discriminate Q]);destruct Kd as([dst hd] & ->).
rewrite YaO in Wk;cbn[work_layer]in Wk;unfold YgK in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(called_spec s f vs body ls rt o z j M L Bd Good Jq)as((ps&D) &Fl&Ze).
pose proof(YI _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
+assert(Wk':k=YA(panLang.Call(Some(dst,hd))f args)+j)by(destruct hd as[[? [? ?]]|];injection Wk as<-;lia);subst k;clear Wk.
destruct(negb _)eqn:Rt in E;[injection E as<- <-;exact I|].
apply negb_false_iff in Rt;apply bool_decide_spec in Rt.
destruct dst as[[[]key]|].
*destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|exact I].
rewrite D in Q.
assert(P:concl B(addc c(YA(panLang.Call(Some(Some(Local,key),hd))f args))) (posts(G f)rt key l(addc c(YA(panLang.Call(Some(Some(Local,key),hd))f args))))None(set_kvar Local key v(set_locals(locals s)z))j).
{ cbn[concl];refine(posts_ok G f rt key l _ s _ v j H Rt _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;exact(set_other(set_locals(locals s)z)key v x Dx).
- exact(set_same(set_locals(locals s)z)key v). }
apply concl_add;destruct hd as[[tag[err hh]]|].
-- destruct(zw _ _ _ _ _ _ hh)as[xs|];[|discriminate Q];injection Q as<-;exact(concl_sub B _ _ _ None _ j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia))P).
-- injection Q as<-;exact P.
*discriminate Q.
*destruct hd as[|];[discriminate Q|];injection Q as<-;injection E as<- <-;apply concl_add;eexists;split;[left;reflexivity|split;[apply(Ykbd _ s);[reflexivity|exact H]|]];cbn[snd].
destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
+destruct hd as[[tag[err hh]]|];[|injection E as<- <-;exact I].
destruct dst as[[[|]key]|];[|discriminate Q|discriminate Q];rewrite D in Q.
destruct(zw _ _ _ _ _ _ hh)as[xs|]eqn:Qh;[|discriminate Q];injection Q as<-.
destruct(bool_decide(eid=tag))eqn:Tg;[|injection E as<- <-;exact I].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection E as<- <-;exact I].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in Wk;[|injection E as<- <-;exact I].
rewrite<-?YaO in Wk.
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(Yaz YA hh en)as[h Hw];change(source_work YA hh en)with(source_work YA hh en)in Wk;rewrite Hw in Wk;injection Wk as<-;apply concl_add.
refine(concl_sub B _ xs _ r t _(fun a Ia=>List.in_or_app _ _ _(or_intror Ia))_).
refine(concl_after B _(addo(addc c(YA(panLang.Call(Some(Some(Local,key),Some(tag,(err,hh))))f args))) (fst(G f)))j h xs r t _ _).
*destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
*refine(IH hh _ _ _ en r t h Qh Mz _ E Nt Hw).
apply(Ykbc l s);[exact H|intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- destruct(every _ _)as[ps|]eqn:Ex;[|discriminate Q];injection Q as<-.
rewrite YaO in Wk;cbn[work_layer]in Wk;unfold YgK in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(called_spec s f vs body ls rt o z j M L Bd Good Jq)as(_&Fl&Ze).
pose proof(YI _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;exact I].
apply Bool.andb_true_iff in Sh as[S1 _];apply bool_decide_spec in S1.
lazymatch type of Wk with context[source_work _ p ?entry]=>set(en:=entry)in*end.
destruct(Yaz YA p en)as[h Hw];rewrite Hw in Wk;injection Wk as<-;apply concl_add.
destruct(evaluate(p,en))as[o2 yy]eqn:Qe;injection E as<- <-.
assert(P:exists a,List.In a(posts(G f)sh y l(addc c(YA(DecCall y sh f args p)))) /\holds(fst a)en/\le_cost(addc c(YA(DecCall y sh f args p)))j(snd a)).
{ refine(posts_ok G f sh y l _ s en v j H S1 _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct P as(a&Ia&Ha&La);destruct(every_in _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(concl_after B _(snd a)j h oo o2 yy La(IH p _ _ _ en o2 yy h Go Mz Ha Qe Nt Hw))as C.
destruct o2 as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(b&Ib&Hb&Lb);exists(killx y(fst b),snd b);split;[apply List.in_map_iff;exists b;split;[reflexivity|exact(Sb b Ib)]|split;[|exact Lb]].
apply(Ykbc(fst b)yy);[exact Hb|intros x Dx;exact(res_other _ y _ x Dx)].
- injection Q as<-;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;exact I.
- destruct(orb _ _)eqn:Ok;[|discriminate Q];injection Q as<-;rewrite YaO in Wk;cbn[work_layer]in Wk;injection Wk as<-;try rewrite N.add_0_r.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(_<=? _)in E;injection E as<- <-;[|exact I];cbn[concl];intro Z;apply orb_true_iff in Ok as[Ok|Ok];[destruct(rnz_ok l s e v H Ok Ev Z)|].
destruct c as[x|];[|discriminate Ok];cbn in Ok;apply N.leb_le in Ok;exists x;split;[reflexivity|exact Ok].
Qed.
End Sound.
End QWv.
Module QWP.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QeC Qm0 Qbx QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import QT3 QUT.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import Qbe QT QN Qay Qa7 Qum QbM.
Import Qcz Qds Qfo Qcg QF2 QdMO QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QdH QFO QAv QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcz Qcg.
Import QGP QeW QKA QdMO.
Import QKB Qt1 QlU Qhc QmY.
Import Base.
Import QN QT Qbx Qds QeC Qhc Qfo QmY QlU Qg3 QnR Qrl Qqj.
Import Lia List.
Import Qds Qg3 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QdUq QT3 QUT QWv.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition entry_facts(ps:list(varname*shape)):zenv:=List.map(fun p=>((fst p,None),Wd))ps.
Definition all_words(ps:list(varname*shape)):bool:=List.forallb(fun p=>match snd p with One=>true|_=>false end)ps.
Definition fully_new:N:=Eval vm_compute in QdYZ.decode_cost.
Definition flat_spec:mlstring ->spec:=let m:=fst fixed in fun f=>(if Ydc f(strlit "rlp_decode_fully")then Some fully_new else YaI m f,None).
Definition put_spec f z(G:mlstring ->spec):mlstring ->spec:=fun g=>if Ydc g f then(None,Some z)else G g.
Definition walked G J B f:bool:=match FLOOKUP Yi f with Some(ps,(b,_))=>andb(all_words ps) (match zw G J B 100(entry_facts ps) (Some 0)b with Some _=>true|None=>false end)|None=>false end.
Definition zstep:N:=51200000000000.
Definition zbody:N:=51200000100000.
Definition zmpt:N:=51200000200000.
Definition znode:N:=51200000300000.
Definition G1:=put_spec(strlit "_decode_step")zstep flat_spec.
Definition G2:=put_spec(strlit "_decode_witness_node_body")zbody G1.
Definition G3:=put_spec(strlit "_decode_witness_node_mpt")zmpt G2.
Definition mode_is c:key*fact:=((strlit "mode",None),K(n2w c)).
Definition loop_cut:list zenv:=List.app(List.map(fun c=>[((strlit "top",None),NZ);((strlit "go",None),NZ);mode_is c]) [0;1;2]) [[((strlit "result",None),NZ);mode_is 0]].
Eval vm_compute in(YaI(fst fixed) (strlit "rlp_decode_fully"),YaI(fst fixed) (strlit "scratch_release"),YaI(fst fixed) (strlit "mpt_fail"),YaI(fst fixed) (strlit "scratch_mark")).
Lemma step_checked:walked flat_spec[]zstep(strlit "_decode_step")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma body_checked:walked G1 loop_cut zbody(strlit "_decode_witness_node_body")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma mpt_checked:walked G2[]zmpt(strlit "_decode_witness_node_mpt")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma node_checked:walked G3[]znode(strlit "_decode_witness_node")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi source_work fixed zw.
Section Specs.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma zip_value ns:forall(vs:list(panSem.v 64)) (m:finite_map.fmap mlstring(panSem.v 64))x v,FLOOKUP(m|++ZIP(ns,vs))x=Some v ->List.In v vs \/FLOOKUP m x=Some v.
Proof.
induction ns as[|n ns IH];intros vs m x v Q;[destruct vs;right;exact Q|].
destruct vs as[|w vs];[right;exact Q|].
change(FLOOKUP((m|+ (n,w)) |++ZIP(ns,vs))x=Some v)in Q.
destruct(IH _ _ _ _ Q)as[I0|L];[left;right;exact I0|rewrite FLOOKUP_UPDATE in L;destruct(decide _);[injection L as ->;left;left;reflexivity|right;exact L]].
Qed.
Lemma entry_holds ps(vs:list(panSem.v 64))s:locals s=FEMPTY|++ZIP(List.map fst ps,vs) ->List.Forall2(fun p v=>snd p=shape_of v)ps vs ->all_words ps=true ->holds(entry_facts ps)s.
Proof.
intros L Sh W k f v I0 E;unfold entry_facts in I0;apply List.in_map_iff in I0 as([x sh] & [= <- <-] &_).
cbn[kexp eval]in E;rewrite L in E.
destruct(zip_value _ _ _ _ _ E)as[Iv|Bad];[|rewrite FLOOKUP_EMPTY in Bad;discriminate Bad].
assert(One0:shape_of v=One).
{ clear -Sh W Iv;unfold all_words in W;induction Sh as[|p w ps vs P _ IH];[destruct Iv|].
cbn[List.forallb]in W;apply andb_true_iff in W as[W1 W2];destruct Iv as[->|Iv];[rewrite<-P;destruct(snd p);[reflexivity|discriminate W1..]|exact(IH W2 Iv)]. }
destruct v as[[w]| |];try discriminate One0;exists w;reflexivity.
Qed.
Lemma flat_ok f:@spec_ok F f(flat_spec f).
Proof.
intros ps body rt D vs s r t k M _ _ E Nt W;split;[|intros z v Q;discriminate Q].
intros n Q;unfold flat_spec in Q;cbn[fst]in Q;destruct(Yc8 f(strlit "rlp_decode_fully"))as[->|_].
- injection Q as<-.
assert(Dc:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Dc in D;injection D as _<- _;exact(QdYZ.decode_price F s r t k M E Nt W).
- exact(proj1(fixed_good F)f _ _ _ _ D Q s r t k M E Nt W).
Qed.
Lemma walked_ok G J B f:(forall g,@spec_ok F g(G g)) ->walked G J B f=true ->@spec_ok F f(None,Some B).
Proof.
intros Gs Q ps body rt D vs s r t k M L Sh E Nt W;split;[intros n X;discriminate X|].
intros z v[= <-] ->Z;unfold walked in Q;rewrite D in Q;apply andb_true_iff in Q as[Wo Q].
destruct(zw _ _ _ _ _ _ body)as[out|]eqn:Zw;[|discriminate Q].
destruct(zw_ok G J B Gs 100%nat body _ _ _ s _ t k Zw M(entry_holds ps vs s L Sh Wo)E Nt W Z)as(x& [= <-] &Le);exact Le.
Qed.
Lemma put_ok f z G:(forall g,@spec_ok F g(G g)) ->@spec_ok F f(None,Some z) ->forall g,@spec_ok F g(put_spec f z G g).
Proof. intros Gs S0 g;unfold put_spec;destruct(Yc8 g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g(G1 g).
Proof. exact(put_ok _ _ _ flat_ok(walked_ok _ _ _ _ flat_ok step_checked)). Qed.
Lemma G2_ok:forall g,@spec_ok F g(G2 g).
Proof. exact(put_ok _ _ _ G1_ok(walked_ok _ _ _ _ G1_ok body_checked)). Qed.
Lemma G3_ok:forall g,@spec_ok F g(G3 g).
Proof. exact(put_ok _ _ _ G2_ok(walked_ok _ _ _ _ G2_ok mpt_checked)). Qed.
Theorem node_zero:@spec_ok F(strlit "_decode_witness_node") (None,Some znode).
Proof. exact(walked_ok _ _ _ _ G3_ok node_checked). Qed.
End Specs.
End QWP.
Module QdcC.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum Qbc QbM Qab.
Import Qtm QIm QtF QtH Qsp QIH QIN.
Import Qdc0 QAX Qdc1 Qds QBB Qfo Qcg QcO QBL QEz QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ Qbc FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QFv QGP QeW Qtm Qff QtF QtH QKA QLv QdbT Qdc3 Qdc0 Qdc7 Qdc1.
Import Qdc2 Qdc0 QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match Qff.Ybh hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YdF(grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbJ:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:YbJ:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=Yel lean_rate T X 200 late_names(ws_row::Yel lean_rate T X 200 tab_names[Ydy pre_new;decode_row]).
Definition op_base T X P:=YfW lean_rate T X P 200 late_names(ws_row::YfW lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=YfW lean_rate T X P 200 YEG(op_base T X P).
Definition op_high T X P:=YfW lean_rate T X P 200 Yyi(op_mid T X P).
Definition op_exit T X P:=YfW lean_rate T X P 200 YE2(op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_mid T X P))paid_ranges.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:YdF mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_high T X P))split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.
Definition op_select R:=awalk lean_rate(op_rows extras)op_loops[]R 200[]Yex.
Definition select_flat_of:=match op_select[(dispatch_name,([top],high_flat))]with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.
Lemma select_checked:YdF(op_select[(dispatch_name,([top],high_flat))])select_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition exit_given:=List.app extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid(op_rows extras)X in awalk lean_rate T X P(op_exit T X P)200[]Ybo.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy pre_new).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Lemma decode_holds:Yb2 lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:Qff.Ybh hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:Qcg.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(Qdc0.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:Yb2 lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start)100%nat _[]_ s(YdT _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma paid_hold:List.Forall(Yb2 lean_rate root start) (op_paid(op_rows extras)op_loops).
Proof.
unfold op_paid;apply Yla;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply Yla;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall(YaW root start)P ->List.Forall(Ybs lean_rate root start) (op_base(op_rows P)op_loops(op_paid(op_rows extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply YG9;[exact T|apply op_loops_hold|exact Q|constructor;[exact(YyR _ _ _ _ ws_holds)|]].
apply YG9;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YyR _ _ _)Q).
Qed.
Lemma mid_hold:List.Forall(Ybs lean_rate root start) (op_mid(op_rows extras)op_loops(op_paid(op_rows extras)op_loops)).
Proof. unfold op_mid;apply YG9;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.
End Alive.
End QdcC.
Module QdcD.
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
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import QT3 QUT.
Import words.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qyl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf.
Import Qbe QT QN QQ Qa7 Qum QbM.
Import QIm Qsp.
Import Qds Qfo Qcg QF2 Qnv QdNq QdMO QpU QdUF QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAk QBO Qgr QeW QcJ QoX Qsm QzJ QN QEG QE7 QGh QaH.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl QwT Qa2 QFR QGU QHQ Qdx Qcg QHI QIO QrP QsJ.
Import QrP QsJ Qnv Qsp QGP QKa QeW QKA QdMO.
Import QdUF QKB Qt1 Qhc QmY Qqx.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds Qqx QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QiA.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition none_called(f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb(fun g=>Ydc f g)names.
Fixpoint quiet(p:prog 64):bool:=match p with|Seq a b|If _ a b=>quiet a&&quiet b|While _ a|Dec _ _ _ a=>quiet a|DecCall _ _ f _ a=>listed f&&quiet a|panLang.Call(Some(_,Some(_,(_,h))))f _=>listed f&&quiet h|panLang.Call _ f _=>listed f|panLang.Break|panLang.Continue=>true|_=>QaAF.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(callees a) (callees b) |While _ a|Dec _ _ _ a=>callees a|DecCall _ _ f _ a=>f::callees a|panLang.Call(Some(_,Some(_,(_,h))))f _=>f::callees h|panLang.Call _ f _=>[f] |_=>[]end.
Fixpoint gather n(seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with[]=>seen|f::r=>if listed seen f then gather n seen r else gather n(f::seen) (match FLOOKUP Yi f with Some(_,(b,_))=>List.app(callees b)r|None=>r end)end end.
Definition quiet_of:=gather 2000[] [strlit "_decode_witness_node"].
Definition quiet_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>negb(quiet quiet_names b)|None=>true end)quiet_names.
Eval vm_compute in(List.length quiet_names,loud).
Lemma quiet_checked:List.forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>quiet quiet_names b|None=>true end)quiet_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlJ8:listed quiet_names(strlit "_decode_witness_node")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi quiet_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed quiet_names f=true ->FLOOKUP Yi f=Some(ps,(b,sh)) ->quiet quiet_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as(g&Ig&Q);destruct(Yc8 f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _)quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f(vs:list(panSem.v 64))b ls rt:listed quiet_names f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->quiet quiet_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as<- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaAF.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some(Exception evm_tag v),t).
Proof. intros Q M;refine(@QaAF.YwT evm_tag none_called _ F p Q s t v(proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet quiet_names p=true ->evaluate(p,s)=(Some(Exception evm_tag v),t) ->False.
Proof.
induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intro p;induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E];try solve[exact(leaf_quiet _ s t w Q M E)];cbn[quiet]in Q.
-   rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as ->_;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:R.
+injection E as ->_;exact(IHp1 _ _ _ Ck M A R).
+pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (YI _ _ _ _ R M)B E).
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(dec_clock s))with(clock s-1)in Lk.
pose proof(YI _ _ _ _ R(M:mapped(dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some(Exception evm_tag w),t) ->False)by(intro X;exact(IHn(clock u)ltac:(lia) (While e p)u t w ltac:(lia)Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)p(dec_clock s)u w(N.le_refl _)M Q R).
-   assert(Lf:listed quiet_names f=true)by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YI _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
pose proof(fun x y z=>IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))x y z M(looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k x]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+destruct o as[[d[[tag[x h]]|]]|].
*destruct(bool_decide(_=tag))eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
apply andb_true_iff in Q as[_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn(clock u)ltac:(lia)h en t w(N.le_refl _)Mu Qh E)end.
-- injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
-   apply andb_true_iff in Q as[Lf Qp];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YI _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+destruct(andb _ _)in E;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as ->_;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn[set_var set_locals clock];lia.
+injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))u _(N.le_refl _)M(looked _ _ _ _ _ Lf L)R).
Qed.
Theorem called_quiet f ps b sh s t v:listed quiet_names f=true ->FLOOKUP Yi f=Some(ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some(Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok(clock s)b s t v(N.le_refl _)M(listed_quiet _ _ _ _ L D)E). Qed.
End Sound.
End QdcD.
Module QdcE.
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
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 Qbx QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import QT3 QUT.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qyl QaP QbT QbM.
Import Qcz QJ QvJ Qff.
Import QjS QeC FrameIterationWork.
Import QAt Qhf Qcg.
Import words.
Import Qbe QT QN QQ Qao Qay Qa7 Qum QbM.
Import QIm Qsp.
Import Qdc0 Qdc1 Qcz Qds QBB Qfo Qcg QF2 Qnv QdNq QdbT QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ QjS Qdx Qcz Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ Qnv Qsp QGP QKa QeW Qff QKA QLv QdbT Qdc3 Qdc0 Qdc1.
Import Qdc0 QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QdcA QT3 QUT QWv.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN Qbx Qk9 QbM Qay.
Import Qsx QoT Qhj Qem QbT QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QzV QiA QlQ QdcA.
Import QdcB QWP QdcC.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition to_name:=strlit "decode_witness_to_mpt".
Definition node_name:=strlit "_decode_witness_node".
Definition to_body:=Yh guestFn_decode_witness_to_mpt.
Definition to_first:=match to_body with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition to_second:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition to_args1:=match to_body with DecCall _ _ _ a _=>a|_=>[]end.
Definition to_args2:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))=>a|_=>[]end.
Definition to_args3:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))))=>a|_=>[]end.
Definition keep_hash:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq(If _ p _)_)))))=>p|_=>panLang.Skip end.
Definition hash_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Definition after_node:=Seq(If hash_guard keep_hash panLang.Skip) (panLang.Return(Var Local(strlit "nd"))).
Definition node_bind:=DecCall(strlit "nd")One node_name to_args3 after_node.
Definition lookup_shape:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ s _ _ _))=>s|_=>One end.
Lemma to_shape:to_body=DecCall(strlit "is_empty")One(strlit "memeq")to_args1(Seq to_first(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))).
Proof. vm_compute;reflexivity. Qed.
Definition memeq_of:=match YaI(fst fixed) (strlit "memeq")with Some n=>n|None=>0 end.
Definition memeq_fee:=Eval vm_compute in memeq_of.
Definition nodedb_of:=match YaI(fst fixed) (strlit "nodedb_lookup")with Some n=>n|None=>0 end.
Definition nodedb_fee:=Eval vm_compute in nodedb_of.
Definition keep_of:=match Ywm(op_rows[])op_loops[]keep_hash with Some n=>n|None=>0 end.
Definition keep_fee:=Eval vm_compute in keep_of.
Lemma lows_checked:YaI(fst fixed) (strlit "memeq")=Some memeq_fee/\YaI(fst fixed) (strlit "nodedb_lookup")=Some nodedb_fee.
Proof. vm_cast_no_check(conj(eq_refl(Some memeq_fee)) (eq_refl(Some nodedb_fee))). Qed.
Lemma keep_checked:Ywm(op_rows[])op_loops[]keep_hash=Some keep_fee.
Proof. vm_cast_no_check(eq_refl(Some keep_fee)). Qed.
Definition small_quote p:=Ywm(op_rows[])op_loops[]p.
Lemma small_checked:(match small_quote to_first with Some n=>n<=?100|None=>false end)=true/\(match small_quote to_second with Some n=>n<=?100|None=>false end)=true.
Proof. vm_cast_no_check(conj(eq_refl true) (eq_refl true)). Qed.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+znode.
Print to_fee.
Lemma pays_enough:decode_fee+keep_fee+100<=lean_rate*32.
Proof. vm_compute;discriminate. Qed.
Lemma keep_calls:QaAF.avoids_exception evm_tag grow_calls keep_hash=true.
Proof. vm_compute;reflexivity. Qed.
Definition keep_rest:=match keep_hash with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma keep_shape:keep_hash=DecCall(strlit "h")One(strlit "alloc") [panLang.Const(n2w 32)]keep_rest.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_floor:Qcg.floor_ok keep_rest=true/\Qcg.floor_ok(DecCall(strlit "is_empty")One(strlit "memeq")to_args1 panLang.Skip)=true/\ Qcg.floor_ok(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2 panLang.Skip)=true.
Proof. vm_compute;auto. Qed.
Lemma guard_shape:hash_guard=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Proof. reflexivity. Qed.
Definition node_body:=Yh guestFn__decode_witness_node.
Lemma node_checks:Qcg.floor_ok node_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_decl:body_of(FLOOKUP Yi node_name)=node_body.
Proof. vm_compute;reflexivity. Qed.
Lemma steps_fit:YA to_body<=20/\YA(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))<=20/\YA node_bind<=20/\YA after_node<=20/\ YA(If hash_guard keep_hash panLang.Skip)<=20/\YA(panLang.Skip:prog 64)<=20/\YA(panLang.Return(Var Local(strlit "nd")):prog 64)<=20/\YA(Seq to_second node_bind)<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma sizes:keep_fee<=lean_rate/\decode_fee<=lean_rate*31/\znode+200<=lean_rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque node_body evaluate Yi source_work fixed op_rows op_loops Ywm walk known YbL keep_hash to_first to_second to_args1 to_args2 to_args3 lookup_shape.
Section Row.
Context {F:Type} (root:prog 64) (start:state 64 F).
Implicit Types s t u z:state 64 F.
Lemma keep_takes s t r:mapped s ->has_heap s ->evaluate(keep_hash,s)=(r,t) ->alive r=true ->r=None \/(exists v,r=Some(panSem.Return v)) \/r=Some panSem.Break \/r=Some panSem.Continue ->room t+32<=room s/\has_heap t.
Proof.
intros M H E A Kind;pose proof(QdVb.Yl6W(F:=F) (strlit "h")One(n2w 32)keep_rest(proj1 keep_floor))as T.
rewrite<-keep_shape in T.
assert(S:settles r=true)by(destruct Kind as[->|[(v& ->)|[-> | ->]]];reflexivity).
destruct(T s t r M H E S)as(X&Y);change(w2n(n2w 32:word 64)+0)with 32 in X;exact(conj X Y).
Qed.
Lemma keep_rich s:reached root start keep_hash s ->mapped s ->has_heap s ->forall r t k,evaluate(keep_hash,s)=(r,t) ->r<>Some TimeOut ->source_work YA keep_hash s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+lean_rate*room s/\has_heap t.
Proof.
intros Site M H r t k E Nt W A.
assert(Q:room t+32<=room s/\has_heap t).
{ refine(keep_takes s t r M H E A _).
destruct r as[[]|];try discriminate A;eauto.
cbn[alive]in A;destruct(Yc8 m evm_tag)as[->|];[|discriminate A].
destruct(@QaAF.YwT evm_tag grow_calls(@grow_calls_free)F keep_hash keep_calls s t _(proj1 M)E). }
destruct Q as(X&Y);split;[|exact Y].
pose proof(proj1(YJN(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []keep_hash keep_fee s keep_checked Site M(knows_none F s))r t k E Nt W)as B.
nia.
Qed.
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Lemma return_alive s e:has_heap s ->Ycl lean_rate s(panLang.Return e) (YA(panLang.Return e:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|injection E as<- <-;discriminate A].
destruct(_<=? _)in E;injection E as<- <-;[|discriminate A];split;[change(room(empty_locals s))with(room s);lia|exact H].
Qed.
Lemma skip_alive s:has_heap s ->Ycl lean_rate s panLang.Skip(YA(panLang.Skip:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[lia|exact H].
Qed.
Lemma guard_value s w:FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->eval s hash_guard=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro L;unfold hash_guard;cbn[eval];rewrite L;cbn;unfold asm.word_cmp;destruct(bool_decide(w=n2w 0))eqn:Z;cbn; (destruct(bool_decide _)eqn:Z2;first[reflexivity|exfalso;first[apply bool_decide_spec in Z|idtac];first[apply bool_decide_spec in Z2|idtac];first[congruence| (pose proof(proj2(bool_decide_spec _)Z)as X;congruence)|(pose proof(proj2(bool_decide_spec _)Z2)as X;congruence)]]).
Qed.
Lemma after_zero s:has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord(n2w 0)) ->Ycl lean_rate s after_node 80.
Proof.
intros H L;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
refine(YiT lean_rate s _ _ _(YiA lean_rate s _ _ _ _(YkZ6 lean_rate s _ _ _(YA(panLang.Skip:prog 64))_) (fun u _ Hu=>return_alive u _ Hu))_);[|lia].
intros w V;rewrite(guard_value s _ L),(proj2(bool_decide_spec _)eq_refl)in V;injection V as<-;rewrite(proj2(bool_decide_spec _)eq_refl);exact(skip_alive s H).
Qed.
Lemma seq_split s(p q:prog 64)r t k:evaluate(Seq p q,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Seq p q)s=Some k ->exists o u j,evaluate(p,s)=(o,u) /\source_work YA p s=Some j/\ (((exists o1,o=Some o1) /\r=o/\t=u/\k=1+j) \/(o=None/\exists i,evaluate(q,u)=(r,t) /\source_work YA q u=Some i/\k=1+(j+i))).
Proof.
intros E Nt W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:Ei;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j Jq];rewrite Jq in W.
exists o,u,j;split;[reflexivity|split;[exact Jq|]];destruct o as[o|].
- left;injection E as<- <-;split;[eexists;reflexivity|split;[reflexivity|split;[reflexivity|injection W as X;exact(eq_sym X)]]].
- right;split;[reflexivity|];destruct(Yaz YA q u)as[i Iw];rewrite Iw in W;exists i;split;[exact E|split;[exact Iw|injection W as X;exact(eq_sym X)]].
Qed.
Lemma if_split s e c(p q:prog 64)r t k:eval s e=Some(ValWord c) ->c<>n2w 0 ->evaluate(If e p q,s)=(r,t) ->source_work YA(If e p q)s=Some k ->evaluate(p,s)=(r,t) /\exists h,source_work YA p s=Some h/\k=YA(If e p q)+h.
Proof.
intros V Nc E W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
rewrite<-?YaO in W;destruct(bool_decide(c=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|unfold ValWord in E,W;cbn beta iota in E,W;rewrite Z in E,W;cbn[negb]in E,W].
split;[exact E|];destruct(Yaz YA p s)as[h Hw];rewrite Hw in W;exists h;split;[exact Hw|injection W as X;exact(eq_sym X)].
Qed.
  Lemma after_rich s w:reached root start after_node s ->mapped s ->has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->w<>n2w 0 ->forall r t k,evaluate(after_node,s)=(r,t) ->r<>Some TimeOut ->source_work YA after_node s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+60+lean_rate*room s/\has_heap t.
Proof.
intros Site M H L Nz r t k E Nt W A;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(Vc:exists c,eval s hash_guard=Some(ValWord c) /\c<>n2w 0).
{ eexists;split;[rewrite(guard_value s w L),Z;reflexivity|intro X;apply(f_equal w2n)in X;vm_compute in X;discriminate X]. }
destruct Vc as(c&V&Nc).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ s)) (branch_run _ _ _ s _ V))as Kr;destruct(bool_decide(c=n2w 0))eqn:Z1 in Kr;[apply bool_decide_spec in Z1;contradiction|cbn[negb]in Kr].
destruct(seq_split s _ _ r t k E Nt W)as(o&u&j&Ei&Jq&Rest).
destruct(if_split s _ c _ _ o u j V Nc Ei Jq)as(Ek&h&Hw&Qj).
destruct Rest as[(_& -> & -> &Qk)|(-> &i&Eq&Iw&Qk)].
- destruct(keep_rich s Kr M H o u h Ek Nt Hw A)as(X&Y);split;[lia|exact Y].
- destruct(keep_rich s Kr M H None u h Ek ltac:(discriminate)Hw eq_refl)as(X&Y).
destruct(return_alive u _ Y r t i Eq Nt Iw A)as(X1&Y1);split;[lia|exact Y1].
Qed.
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->Ycl lean_rate s node_bind(znode+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_&_&S1&_);pose proof sizes as(K1&K2&K3).
unfold node_bind in E,W,S1,Site;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s node_name to_args3 body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
pose proof L as L0;rewrite(proj1 M)in L0;unfold lookup_code in L0.
destruct(FLOOKUP Yi node_name)as[[ps[b sh]]|]eqn:D;[|discriminate L0];destruct(andb _ _)eqn:Cc in L0;[|discriminate L0];injection L0 as Eb El Er.
apply andb_true_iff in Cc as[_ Shs];apply bool_decide_spec in Shs.
assert(Nb:body=node_body)by(rewrite<-Eb;transitivity(body_of(FLOOKUP Yi node_name));[rewrite D;reflexivity|exact node_decl]).
assert(Dear:Ycl lean_rate(set_locals ls(dec_clock s))body decode_fee).
{ pose proof(YyR _ _ _ _(decode_holds root start Hot))as Ra;unfold decode_row in Ra;cbn[fst snd]in Ra.
subst b;refine(YkZ4 _ _ _ _(Qdc0.hot_rate_lift root start body decode_fee _ _(set_locals ls(dec_clock s))_ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some(panSem.Return v) ->zeroish v ->j<=znode).
{ intros v ->Zv;subst b.
refine(proj2(node_zero ps body sh D vs(set_locals ls(dec_clock s))_ z j M(eq_sym El)_ Bd Good J)znode v eq_refl eq_refl Zv).
clear -Shs;induction Shs;constructor;assumption. }
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;discriminate A].
- destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[Q1 Q2];apply bool_decide_spec in Q1;apply bool_decide_spec in Q2.
destruct(Dear _ _ _ Bd Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Rz:room z<=room s).
{ refine(proj1(Qcg.YdS body(set_locals ls(dec_clock s))z _ _ M H Bd eq_refl));rewrite Nb;exact(node_checks). }
lazymatch type of W with context[source_work _ after_node ?entry] =>set(en:=entry)in*end.
destruct(Yaz YA after_node en)as[h Hw];rewrite Hw in W.
destruct(evaluate(after_node,en))as[o2 y]eqn:Qe;injection E as<- <-.
assert(Rn:reached root start after_node en)by(refine(reached_child _ _ _ _ _ _ Site _);eapply continuation_run;eassumption).
assert(Qk:YA(DecCall(strlit "nd")One node_name to_args3 after_node)+(j+h)=k)by(injection W as X0;exact X0).
destruct v as[[w]| |];try discriminate Q1.
assert(Ln:FLOOKUP(locals en) (strlit "nd")=Some(ValWord w))by(exact(set_same(set_locals(locals s)z) (strlit "nd") (ValWord w))).
change(room en)with(room z)in*.
lazymatch goal with|-_+_*room ?w<=_/\_=>change(room w)with(room y)end.
destruct(classic(w=n2w 0))as[->|Nz].
+pose proof(Cheap _ eq_refl(or_introl eq_refl))as Cj;destruct(after_zero en Y Ln o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 Cj X2 Rz;nia|exact Y2].
+destruct(after_rich en w Rn Mz Y Ln Nz o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 X X2 K1 K2;nia|exact Y2].
- exfalso;injection E as<- <-;cbn[alive]in A;destruct(Yc8 eid evm_tag)as[->|];[|discriminate A].
subst b;exact(QdcD.called_quiet _ _ _ _ _ z exn QdcD.YlJ8 D(M:mapped(set_locals ls(dec_clock s)))Bd).
Qed.
Lemma small_alive s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->Ycl lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|]eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(YJN(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []p n s Sq Re M(knows_none F s))as(B&Fl).
exact(YiT lean_rate s p _ _(YoA lean_rate s p n Fl M H B)Q).
Qed.
Lemma low_call s f args body ls rt n:YaI(fst fixed)f=Some n ->mapped s ->QJ.entry_call s f args body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body n.
Proof.
intros Q M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _);[|discriminate L];injection L as<- <- <-.
exact(proj1(fixed_good F)f _ _ _ _ D Q(set_locals _(dec_clock s))r t k M E Nt W).
Qed.
Theorem decode_alive:Ybs lean_rate root start(to_name,([top;top],to_fee)).
Proof.
intros ps body sh D s vs Site M H _ _ _;cbn[fst snd]in*.
assert(Eb:body=to_body)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
pose proof steps_fit as(S0&S1&_&_&_&_&_&S2);rewrite to_shape in Site,S0|-*.
refine(YiT lean_rate s _ _ _(Yzn lean_rate 0 s _ _ _ _ _ memeq_fee(1+(100+(20+(nodedb_fee+(1+(100+(znode+100)))-lean_rate*0))))M H(fun body ls rt En=>low_call s _ _ body ls rt _(proj1 lows_checked)M En) (proj1(proj2 keep_floor))_ _)_).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(YiA lean_rate en _ _ _ _(small_alive en to_first(proj1 small_checked) (reached_child _ _ _ _ _ _ Ren(seq_left_run _ _ en))Me He)_).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren(seq_right_run _ _ en u Eu))as Ru;pose proof(YI _ _ _ _ Eu Me)as Mu.
refine(YiT lean_rate u _ _ _(Yzn lean_rate 0 u _ _ _ _ _ nodedb_fee(1+(100+(znode+100)))Mu Hu(fun body ls rt En=>low_call u _ _ body ls rt _(proj2 lows_checked)Mu En) (proj2(proj2 keep_floor))_ _)_).
+intros;lia.
+intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(YiA lean_rate e2 _ _ _ _(small_alive e2 to_second(proj2 small_checked) (reached_child _ _ _ _ _ _ R2(seq_left_run _ _ e2))M2 H2)_).
intros u2 E2 Hu2;exact(node_alive u2(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ e2 u2 E2)) (YI _ _ _ _ E2 M2)Hu2).
+clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+znode<=to_fee)by(vm_compute;discriminate);lia.
Qed.
End Row.
End QdcE.
Module QdcF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import QT QQ QN QbM Qay QJ QeQ QaN Qag Qcz Qcg Qff QdPO QaS Qhj Qce Qao.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition outs:=(option N*N)%type.
Definition YlJ9(o:outs) (r:option(panSem.result 64)):option N:=match r with None=>fst o|Some _=>Some(snd o)end.
Definition Y2J(n:N) (o:outs):outs:=(option_map(N.add n) (fst o),n+snd o).
Definition YlJA(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.max x y)|Some x,None=>Some x|None,_=>b end.
Definition YlJB(a b:outs):outs:=(YlJA(fst a) (fst b),N.max(snd a) (snd b)).
Definition YlJC(a b:outs):outs:=match fst a with None=>(None,1+snd a)|Some x=>(option_map(fun y=>1+(x+y)) (fst b),1+N.max(snd a) (x+snd b))end.
Definition YlJD(n:N) (h:outs):outs:=(Some(n+match fst h with Some x=>x|None=>0 end),n+snd h).
Definition worst(o:outs):N:=match fst o with Some x=>N.max x(snd o)|None=>snd o end.
  Definition ends(p:prog 64):bool:=match p with panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YlJE {F} p:ends p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->False.
Proof.
destruct p;try discriminate;intros _ s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Section Rate.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Abbreviation owed:=(owed C).
Definition YlJF(s:state 64 F)p(o:outs):=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->exists n,YlJ9 o r=Some n/\k+owed r t<=n+C*room s/\(resumes r=true ->has_heap t).
Definition YFO p o:=forall s,reached root start p s ->mapped s ->has_heap s ->YlJF s p o.
Local Abbreviation paid:=(Ybt C root start).
Lemma YlJG p o:YFO p o ->paid p(worst o).
Proof.
intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(n&Q&X&Y);split;[|exact Y].
unfold worst;destruct r as[r|];cbn[YlJ9]in Q;[injection Q as<-;destruct(fst o);lia|rewrite Q;lia].
Qed.
Lemma YlJH p n:paid p n ->YFO p(Some n,n).
Proof. intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);exists n;split;[destruct r;reflexivity|split;assumption]. Qed.
Lemma YlJI p n:ends p=true ->paid p n ->YFO p(None,n).
Proof.
intros L P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);exists n;split;[|split;assumption].
destruct r as[r|];[reflexivity|exfalso;exact(YlJE p L s t E)].
Qed.
Lemma YlJJ p q a b:YFO p a ->YFO q b ->YFO(Seq p q) (YlJC a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(n&N0&X&Y);injection W as<-;cbn[YlJ9]in N0;injection N0 as<-.
destruct a as[[x|]y];cbn[YlJC fst snd]in*.
+exists(1+N.max y(x+snd b));split;[reflexivity|split;[change(1+j+owed(Some z)u<=1+N.max y(x+snd b)+C*room s);lia|exact Y]].
+exists(1+y);split;[reflexivity|split;[change(1+j+owed(Some z)u<=1+y+C*room s);lia|exact Y]].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(n&N0&X&Y);cbn[YlJ9]in N0;cbn[Qcg.owed resumes]in X.
destruct a as[[x|]y];cbn[fst]in N0;[injection N0 as<-|discriminate N0].
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(m&M0&X2&Y2).
injection W as<-;cbn[YlJC fst snd];destruct r as[r|];cbn[YlJ9 fst snd]in*.
+injection M0 as<-;eexists;split;[reflexivity|split;[change(1+(j+h)+owed(Some r)t<=1+N.max y(x+snd b)+C*room s);lia|exact Y2]].
+rewrite M0;eexists;split;[reflexivity|split;[change(1+(j+h)+owed None t<=1+(x+m)+C*room s);lia|exact Y2]].
Qed.
Lemma YlJK a b n r:YlJ9 a r=Some n ->exists m,YlJ9(YlJB a b)r=Some m/\n<=m.
Proof. destruct a as[[x|]y],b as[[u|]v],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJL a b n r:YlJ9 b r=Some n ->exists m,YlJ9(YlJB a b)r=Some m/\n<=m.
Proof. destruct a as[[x|]y],b as[[u|]v],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJM n o r m:YlJ9 o r=Some m ->YlJ9(Y2J n o)r=Some(n+m).
Proof. destruct o as[[x|]y],r;cbn;intro E;try discriminate E;injection E as<-;reflexivity. Qed.
Local Ltac stuck:=eexists;split;[reflexivity|split;[cbn[Qcg.owed resumes Y2J snd];lia|discriminate]].
Lemma YlJN e p q a b:YFO p a ->YFO q b ->YFO(If e p q) (Y2J(YA(If e p q)) (YlJB a b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;stuck].
rewrite<-?YaO in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H _ _ _ E Nt J)as(n&N0&X&Y);destruct(YlJL a b n r N0)as(m&M0&Le).
exists(YA(If e p q)+m);split;[exact(YlJM _ _ _ _ M0)|split;[lia|exact Y]].
- destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H _ _ _ E Nt J)as(n&N0&X&Y);destruct(YlJK a b n r N0)as(m&M0&Le).
exists(YA(If e p q)+m);split;[exact(YlJM _ _ _ _ M0)|split;[lia|exact Y]].
Qed.
Lemma YlJO key sh e q o:YFO q o ->YFO(Dec key sh e q) (Y2J(YA(Dec key sh e q))o).
Proof.
intros Q s Re M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;stuck].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;stuck].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o1 z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o1 z j B Nt J)as(n&N0&P&G).
change(room(set_var key v s))with(room s)in P.
exists(YA(Dec key sh e q)+n);split;[exact(YlJM _ _ _ _ N0)|split;[change(YA(Dec key sh e q)+j+owed o1 z<=YA(Dec key sh e q)+n+C*room s);lia|exact G]].
Qed.
Lemma YlJP key sh f args q a o: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->paid body a) ->YFO q o ->YFO(DecCall key sh f args q) (Y2J(YA(DecCall key sh f args q)+a)o).
Proof.
intros P Q s Re M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;stuck].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;stuck].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o1 z]eqn:B.
assert(Good:o1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o1 as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[Qcg.owed resumes]in X;try solve[injection W as<-;injection E as<- <-;eexists;split;[reflexivity|split;[cbn[Qcg.owed resumes Y2J snd];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;stuck].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(n&N0&X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;eexists;split;[exact(YlJM _ _ _ _ N0)|split;[lazymatch goal with|-context[Qcg.owed C o2 ?w]=>change(owed o2 w)with(owed o2 y)end;nia|exact Y2]].
Qed.
  Lemma YlJQ n h r:exists m,YlJ9(YlJD n h)r=Some m/\n<=m.
Proof. destruct r;cbn;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJR n h r m:YlJ9 h r=Some m ->exists x,YlJ9(YlJD n h)r=Some x/\n+m<=x.
Proof. destruct h as[[a|]b],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJS kind f args a h: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->paid body a) ->Yg8(panLang.Call kind f args)=true -> (forall dst tag key p,kind=Some(dst,Some(tag,(key,p))) ->YFO p h) ->YFO(panLang.Call kind f args) (YlJD(YA(panLang.Call kind f args)+a)h).
Proof.
intros P Pure Hd s Re M H r t k E good W.
assert(Reduce:(exists dst tag key p x(u:state 64 F)j i,kind=Some(dst,Some(tag,(key,p))) /\reached p x p x/\True/\ evaluate(p,x)=(r,t) /\source_work YA p x=Some i/\reached root start p x/\mapped x/\has_heap x/\ k=YA(panLang.Call kind f args)+(j+i) /\j+C*room x<=a+C*room s) \/ (k+owed r t<=YA(panLang.Call kind f args)+a+C*room s/\(resumes r=true ->has_heap t))).
2:{ destruct Reduce as[(dst&tag&key&p&x&u&j&i&Kd&_&_&Ev&Wk&Rx&Mx&Hx& -> &Le)|(X&Y)].
- destruct(Hd _ _ _ _ Kd x Rx Mx Hx r t i Ev good Wk)as(m&M0&X&Y).
destruct(YlJR(YA(panLang.Call kind f args)+a)h r m M0)as(y&Y0&Ly);exists y;split;[exact Y0|split;[lia|exact Y]].
- destruct(YlJQ(YA(panLang.Call kind f args)+a)h r)as(y&Y0&Ly);exists y;split;[exact Y0|split;[lia|exact Y]]. }
destruct kind as[[dst[[tag[key p]]|]]|].
2,3:right;refine(eq_rect _(fun v=>k+owed r t<=v+C*room s/\_) (paid_call C root start _ f args a 0 P Pure _ s Re M H r t k E good W)_ _);[intros;discriminate|lia].
pose proof E as E0;pose proof W as W0.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
  destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|right;injection W as<-;injection E as<- <-;split;[cbn[Qcg.owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|right;injection W as<-;injection E as<- <-;split;[cbn[Qcg.owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run _ f args s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[Qcg.owed resumes]in X;try solve[right;injection W as<-;injection E as<- <-;split;[cbn[Qcg.owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- right;assert(W1:Some(YA(panLang.Call(Some(dst,Some(tag,(key,p))))f args)+(j+0))=Some k)by exact W;rewrite N.add_0_r in W1;injection W1 as<-;clear W W0.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[Qcg.owed resumes];lia|discriminate]|].
destruct dst as[[kd name]|];[|injection E as<- <-;split;[cbn[Qcg.owed resumes];change(room(set_locals(locals s)z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[Qcg.owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[lazymatch goal with|- ?l+_<= ?w=>change(l+C*room z<=w)end;nia|intros _;exists low;exact Al].
+assert(Ne:name<>strlit "heap_ptr").
{ unfold Yg8 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkUp low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[Qcg.owed C _ ?u]=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (name,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkUq _ u Au)as Ru end.
split;[cbn[Qcg.owed resumes];nia|intros _;eexists;exact Au].
- destruct(bool_decide(eid=tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|right;injection W as<-;injection E as<- <-;split;[cbn[Qcg.owed resumes];change(room(empty_locals z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|right;injection W as<-;injection E as<- <-;split;[cbn[Qcg.owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|right;injection W as<-;injection E as<- <-;split;[cbn[Qcg.owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?YaO in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(Yaz YA p entry)as[i Hw];left;exists dst,eid,key,p,entry,entry,j,i;split;[reflexivity|split;[apply reached_root|split;[exact Logic.I|split;[exact E|split;[exact Hw|split;[exact(reached_child _ _ _ _ _ _ Re(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))|split;[exact Mz|split;[exact(Y eq_refl)|split;[|change(room entry)with(room z);lia]]]]]]]]];change(source_work YA p entry)with(source_work YA p entry)in W;rewrite Hw in W;injection W as<-;reflexivity end.
Qed.
End Rate.
  Section Quote.
Variables(plain:prog 64->option N) (prices rate:mlstring->option N).
Definition YlJT p:option outs:=match QdPO.row_quote plain prices rate 400%nat p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Definition lift2(g:outs->outs->outs)a b:=match a,b with Some x,Some y=>Some(g x y)|_,_=>None end.
Fixpoint exit_quote(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlJC(exit_quote a) (exit_quote b) |If _ a b=>option_map(Y2J(YA p)) (lift2 YlJB(exit_quote a) (exit_quote b)) |Dec _ _ _ b=>option_map(Y2J(YA p)) (exit_quote b) |DecCall _ _ f _ b=>match YkUu prices rate f with Some n=>option_map(Y2J(YA p+n)) (exit_quote b)|None=>YlJT p end|panLang.Call(Some(_,Some(_,(_,h))))f _=>if Yg8 p then match YkUu prices rate f,exit_quote h with Some n,Some o=>Some(YlJD(YA p+n)o)|_,_=>None end else None|_=>YlJT p end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Lemma YlJU p o:YlJT p=Some o ->YFO C root start p o.
Proof.
unfold YlJT;destruct(QdPO.row_quote _ _ _ _ p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
pose proof(QdPO.row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok _ p n Q)as P.
destruct(ends p)eqn:L;[exact(YlJI C root start p n L P)|exact(YlJH C root start p n P)].
Qed.
Theorem YlJV:forall p o,exit_quote p=Some o ->YFO C root start p o.
Proof.
fix rec 1;intros p o Q;destruct p;try exact(YlJU _ _ Q);cbn[exit_quote]in Q.
- destruct(exit_quote p)as[a|]eqn:Qa;[|discriminate Q];injection Q as<-;exact(YlJO C _ _ _ _ _ _ _(rec _ _ Qa)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJJ C _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJN C _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct o0 as[[dst[[tag[key h]]|]]|];try exact(YlJU _ _ Q).
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
destruct(YkUu prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(exit_quote h)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
refine(YlJS C _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Qa)Pure _);intros d tg ky p0 E;injection E as<- <- <- <-;exact(rec _ _ Qb).
- destruct(YkUu prices rate _)as[n|]eqn:Qa;[|exact(YlJU _ _ Q)].
destruct(exit_quote p)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJP C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Qa) (rec _ _ Qb)).
Qed.
Definition exit_price p:=option_map worst(exit_quote p).
Theorem YlJW p n:exit_price p=Some n ->Ybt C root start p n.
Proof. unfold exit_price;destruct(exit_quote p)as[o|]eqn:Q;[|discriminate];intro E;injection E as<-;exact(YlJG C root start p o(YlJV p o Q)). Qed.
End Quote.
End QdcF.
Module QdcG.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QpU Qhc Q7h Qa6f Qa6o QdMN QdbT QdaH QdbL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbJ:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Import QdcF.
Definition rates:=few_row::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlJC(choose a) (choose b) |If _ a b=>option_map(Y2J(YA p)) (lift2 YlJB(choose a) (choose b)) |_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition few_pre:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Print few_pre.
Lemma checked:quote=Some few_pre.
Proof. vm_cast_no_check(eq_refl(Some few_pre)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)Yfd.
Definition pairs_funded:Prop:=blue_funded root start/\ forall s,reached root start Ylw s ->mapped s ->frame_values s.
Lemma atom_ok:List.Forall(Yb2 lean_rate root start)rates ->forall p o,atom p=Some o ->YFO lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
assert(P:Ybt lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(YlJI lean_rate root start p n L P)|exact(YlJH lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(Yb2 lean_rate root start)rates ->forall p o,choose p=Some o ->YFO lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJJ lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJN lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem few_precompile_paid:pairs_funded ->Ybt lean_rate root start run_body few_pre.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite<-Q;refine(YlJG lean_rate root start _ _(choose_ok(List.Forall_cons _ _(grown_hold root start Given B))_ _ E)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yyv lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdcG.
Module QdcH.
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
Import Qgr Qay Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qao Qay Qa7 Qum QbM Qab.
Import QIH QIN.
Import QAX Qdc1 Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QN Qbn QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qbn Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg.
Import QGP QeW QKA QdbT Qdc7 Qdc1.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import Qbn Qao QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP QdcC.
Import QiA QdcC QdbT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition count_new:N:=Eval vm_compute in QdXz.count_steps QrN.YgD.
Definition item_new:N:=Eval vm_compute in QdYZ.item_cost.
Definition fully_new:N:=Eval vm_compute in QdYZ.decode_cost.
Definition lookup_new:N:=Eval vm_compute in Q23.trie_lookup_price.
  Definition leaf_new:N:=QdYY.leaf_steps.
Lemma leaf_new_price F:@Yb1 F YA(Yh guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdYY.YRQ F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Definition more_extras:=List.app extras decoder_rows.
Definition exit_given:=List.app more_extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
  Definition fast_fee_of:=match grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YdF(grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbJ:=(strlit "ws_get_account_optional",([top],fast_fee)).
Eval vm_compute in(leaf_new,fast_fee).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(YaW root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(YdK root start "ws_account_leaf" _ leaf_new _(Ydr _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(YdK root start "trie_lookup" _ lookup_new _(Ydr _ _ _ _(Q23.trie_lookup_work F)));vm_compute;reflexivity.
- refine(YdK root start "rlp_list_count" _ count_new _(Ydr _ _ _ _(QdYZ.count_price F)));vm_compute;reflexivity.
- refine(YdK root start "rlp_item" _ item_new _(Ydr _ _ _ _(QdYZ.item_price F)));vm_compute;reflexivity.
- refine(YdK root start "rlp_decode_fully" _ fully_new _(Ydr _ _ _ _(QdYZ.decode_price F)));vm_compute;reflexivity.
Qed.
Lemma more_given:List.Forall(YaW root start)extras ->List.Forall(YaW root start)more_extras.
Proof. intro G;unfold more_extras;apply List.Forall_app;split;[exact G|exact decoder_given]. Qed.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Lemma ws_holds:Yb2 lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start)100%nat _[]_ s(YdT _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
End Rows.
End QdcH.
Module QdcI.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum Qbc QbM Qab.
Import QIm QtH Qsp.
Import Qds Qfo Qcg QBL QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ Qbc FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QFv QGP QeW Qff QtH QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP QdcC.
Import QiA QlQ QyD QdcC.
Import QdbT QdcG QdcH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition later_names:=List.filter(fun a=>negb(Ydc(fst a) (strlit "decode_witness_to_mpt")))late_names.
Definition to_row:YbJ:=(QdcE.to_name,([top;top],QdcE.to_fee)).
Definition few_paid T X:=Yel lean_rate T X 200 late_names(ws_row::Yel lean_rate T X 200 tab_names[Ydy few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Lemma few_paid_hold:List.Forall(Yb2 lean_rate root start) (few_paid(op_rows more_extras)op_loops).
Proof.
unfold few_paid;apply Yla;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply Yla;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names(to_row::ws_row::YfW lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 YEG(low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 Yyi(low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 YE2(low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Lemma low_base_hold P:List.Forall(YaW root start)P ->List.Forall(Ybs lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(QdcE.decode_alive root start Hot)|constructor;[exact(YyR _ _ _ _(ws_holds root start Given))|]]].
apply YG9;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YyR _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Ybs lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Ybs lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End QdcI.
Module QdcJ.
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
Import QBo QiD QzM Qzv QFg QE4 Qdl QbZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qsi QJ QbR Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz Qbz.
Import QCp Qab QAC QpG Qqv QpI Qdx Qaq QbF QAL.
Open Scope N_scope.
Import QgD.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import QFk QhE.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YlJX input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya1 start ws ->YpC log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->Yod move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(YlIG input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YBn _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem YlJY input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya1 boot ws ->YpC log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->Yod body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(YlJX input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QdcJ.
Module QdcK.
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
Import QiD QQV QAC QbZM QbiL Qzv QbZN Qdl QbZ QT Qag QU Qcu QCJ Qb1c Qan Qap QaG Qf8 QQ Qba Qbu Qac Qai Qkm Qaq QJ Qab QjJ QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Example second_checked:contextual_prefix_check(fun _=>false)YgSW YgSX YgSV=true.
Proof. vm_compute;reflexivity. Qed.
Import QbiM.
  Theorem YlJZ input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcA bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->lower<=clock x ->exists key,Ycp bs tx msg fence first x key/\ Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here Tx.
destruct(YgiY input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
exists key;assert(Ready:Ycp bs tx msg fence first x key/\Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y7C in Next,Path.
apply Yfy in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj Key(conj I(conj Orig(eq_sym(proj2 Here))))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgSV w).
{ exact(reached_child _ _ _ _ _ _ Path(Ys6 _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y34 _ _ _ _(Y8 _ _ _ _ Later)))).
destruct(Ygo7 input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first _ p l0 ret val D(reached_trans _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu)as(Pass&Iu&_).
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YF w ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
split.
{ exact(Ygo9 w x ev bs tx msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YgB y w bs tx msg fence first key(Yfr y u w bs tx msg fence first Pass(Ya0 u w bs tx msg fence first eq_refl))Key) (Yfek y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact(YgSa w x ev bs pl rows n bo arr tx log builder msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YiX u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) (Yfek y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact Ready.
Qed.
End QdcK.
Module QdcL.
Import QpG.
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
Import QiD QcD QzM Qdl QI8 Qas Qb2 QdM Qmj QaF QbJ QbD Qgv Qpf Qac Qai QJ QbR QcVU QcVW Qll QcVd QDe Qey QN Qau Qc5 Qat QG Qae.
Import Qab QpG QCS QpI Qdx Qav QaV Qaq QbF SiteTracker QY QQ Qah QU QT QaE.
Import Qbf QAC QMm QbVI Qcu Qap Qcf Qbo Qzp Qbu QdF Qaj QcK Qqv Qf1 QAL QdLP.
Open Scope N_scope.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qaa Qad QbZ Qzv QrE Qsz QgD Qut QKE QMw QdcJ QdcK QbYq Qca.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YlJa:list funname:=[strlit "move_ether";strlit "is_account_alive";strlit "get_account"].
Lemma YlJb:excludes_site read_mark(fun f=>named YlJa f||read_safe f)opcode=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJc:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlJd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma one_argument(x:S)f v key body0 body ls rt:code x=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,One)) ->Ya x v key ->QJ.entry_call x f[Var Local v]body ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")key.
Proof.
intros C Fn H(vs&Read&L&_);cbn[extra.OPT_MMAP eval]in Read;unfold Ya in H;rewrite H in Read;injection Read as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
unfold Ya;cbn[set_locals locals];reflexivity.
Qed.
  Theorem YlJe input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yj h=Yj s ->Yod opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(YkiX input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YpC log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaK _ _ _ Nest))).
set(Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YDS HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@YTY HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YI8 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaX o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgQI h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,Yzv f=true ->lreach opcode h q u ->YJ q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold Yzv in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(YU0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YSx x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgQJ f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(ready_lexical YlJa opcode h(proj1 Mh)YlJb _).
intros f c x args b1 ls rt Nf Ac0 Here En.
pose proof(Y8 _ _ _ _ Ac0)as Ac.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(path_mapped _ _ _ _ Mh Ac)as Mx.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 Eq B)as Bh.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
unfold named,YlJa in Nf;cbn[existsb]in Nf;rewrite !orb_true_iff,!bool_decide_spec in Nf.
destruct Nf as[->|[->|[->|Nf]]];[| | |discriminate Nf].
- destruct(YiOy opcode h Step lower YI8 Yzv Mh Same Atom Calls c x destruct_checked Ph Ac Lx)as[(L&_&Px)|[(a&v&Leaf&_&_&_&In)|(a&v&f&xs&b2&ls2&rt2&_&Lex&Here2&En2&_&_&In)]].
+exact(YlJY input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq L Here Px En(late_reached _ _ _ _ _ Late Inside)).
+rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here).
+destruct(no_move_inside h a v f xs b2 ls2 rt2 c x args(proj1 Mh)(Y8 _ _ _ _ Lex)Here2 En2 In Here).
- destruct(YVA h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 c args Mh Bh Floor Ac0 Here)as(Ix&Addr& ->).
rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En).
pose proof(one_argument x _ _ _ _ _ _ _(proj1 Mx)YlJc Addr En)as Arg.
pose proof(Yfg x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo0&Hi0&_);change(scratchStart<=w2n ev)in Lo0;change(w2n ev+280<=2965299200)in Hi0.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlIN;[exact(proj1 Mx)|].
exact(YlIQ _ bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- destruct(YlJZ input ctxt s0 k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 c args lower D(reached_trans _ _ _ _ _ _ Site Hit)U P Mh Eq Bh Target Floor Order Ac0 Here Lx)as(key&Key&Ix&Addr& ->).
rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En).
pose proof(one_argument x _ _ _ _ _ _ _(proj1 Mx)YlJd Addr En)as Arg.
pose proof(Yfg x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlIM;[exact(proj1 Mx)|].
refine(YlIQ _ bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
exact(YgB x(set_locals ls(dec_clock x))bs tx msg fence first key(Ya0 x(set_locals ls(dec_clock x))bs tx msg fence first eq_refl)Key).
Qed.
End QdcL.
Module QdcM.
Import QpG.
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
Import Qp2 Qdl QbZ Qas QhH QdM Qmj QaF Qa3 Qap QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qhb QhV Qai QoY QJ Qab Qaj Qd3 Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QfI QfJ Qfb QaR QN QG QkK Qm4 Qgv Qi4 QjV QT QaJ QuQ QrQ Qcp QfL Qec Qc5 QdE QhE QkQ Qv9.
Open Scope N_scope.
Import Qca QtY QgD QdcL QCC Qu0 QuX QuO.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem YlJf input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yj h=Yj s ->Yod opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yta x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:Yu7 s).
{ exact(YEJ x s Begin Order). }
assert(Fields:Yt9 s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi27 s ev rec tail l Os Ca X)))))). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(YlJe input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
Import Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM QgD Quo QEm.
Open Scope N_scope.
Import Qca QCC.
Local Opaque evaluate Yi guestAst evaluate_decls.
Theorem YlJg:YlIU(strlit "op_selfdestruct")255.
Proof.
unfold YlIU,opcode_place.
assert(B:bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlJf input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
End QdcM.
Module QXN.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qiq Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf QlQ.
Import QdcM QSs QAM QgD Qsz QCC QQv QSk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Definition YFw:list(funname*N):=[(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_staticcall",250);(strlit "op_selfbalance",71);(strlit "op_selfdestruct",255)].
Lemma YlJh:List.Forall(fun c=>YlIU(fst c)(snd c))YFw.
Proof. repeat constructor;[exact YlIX|exact YlIY|exact YlIg|exact YlIh|exact YlIl|exact YlJg]. Qed.
  Definition numbers(p:prog 64):list N:=List.map(fun e:exp 64=>match e with panLang.Const w=>1+w2n w|_=>0 end)(fst(QlI.Yls p)).
Fixpoint same_numbers(a b:list N):bool:=match a,b with[]%list,[]%list=>true|cons x a,cons y b=>(x=?y) &&same_numbers a b|_,_=>false end.
Definition YlQ f(p:prog 64):bool:=Yj2 p(bodyof f) &&same_numbers(numbers p)(numbers(bodyof f)).
Lemma Ysw f p:YlQ f p=true ->Yj2 p(bodyof f)=true.
Proof. intro H;apply andb_true_iff in H as[H _];exact H. Qed.
Definition pick(l:list(funname*list funname))f:list funname:=match List.find(fun a=>bool_decide(fst a=f))l with Some a=>snd a|None=>[]end.
Definition code_family:=Eval vm_compute in List.map(fun c:funname*N=>(fst c,YjQ(bodyof(fst c))))YFw.
  Definition YmW(f g:funname):bool:=true.
Example code_checks:List.forallb(fun c=>let f:=fst c in round_check f(snd c) &&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(pick code_family f)))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(pick code_family f)))(YBP(bodyof f)) &&forallb(in_list(pick code_family f))(ep_callees(bodyof f)) &&YlQ f(bodyof f))YFw=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlJi:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->Yod(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->Yod(bodyof(fst c))h)_ YlJh)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
  Theorem YTs d C(region:prog 64)(rows:list YbJ):covered_starts(fun _ _ s0 k=>Yfi d s0 k ->forall s t,reached QG.entry_call(set_clock k s0)region s ->evaluate(region,s)=(None,t) ->List.Forall(Ybs C region s)rows) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)region s ->evaluate(region,s)=(None,t) ->List.Forall(Ybs C region s)rows).
Proof.
intro A;refine(YRr d _ _ A _).
intros input ctxt s0 k Cm B s t Hs Run.
pose proof(B(raised d s)(raised d t)(Yvq d _ _ _ _ Hs)(YBl d _ _ _ _ Run ltac:(discriminate)))as Rows.
refine(List.Forall_impl _ _ Rows);intros a Row ps body sh D x vs At M H Lo Sh Rg r u w E N W Al.
pose proof(Y1h _ _ _ _ Cm(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(Row ps body sh D(raised d x)vs(Yvq d _ _ _ _ At)M H Lo Sh Rg r(raised d u)w(YBl d _ _ _ _ E N)N _ Al).
rewrite(Y1Y _ d body x Cs);exact W.
Qed.
End QXN.
Module QdcN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QzY QQ Qaq QJ QN.
Open Scope N_scope.
Import ListNotations.
Import QbdT QY QjM Qab QcLW Qqq QCO QbdS QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QAu QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QcM9 QbSU ReachKey Q1c.
Import QuM Qft QcMT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QzY QQ Qaq QJ QN.
Open Scope N_scope.
Import ListNotations.
Import QbdT QY QjM Qab QcLW Qqq QCO QbdS QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QcM9 QbSU ReachKey Q1c.
Import Q0n QcMU QAu.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
  Theorem YlJj(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->forall site x args p ls rt,reached(Ydu(Yh f0))e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->P(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5p op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
exact(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px).
Qed.
Theorem YlJk(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YsM(YeM op)e P ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->P(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgS9 op Op)as(Cut&Only&Scan&_).
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YsM(YNS op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi7O op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi7Q op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
exact(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px).
Qed.
End QdcN.
Module QdcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ QaJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ QD2 Qwr Qqf Qbe QJk.
Import Qmz Qb2 QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import QFl Qaz5 Qb3 Qfo QeC Qhf QM3.
Local Opaque evaluate Yi guestAst.
  Theorem YlJl {F}(u:state 64 F)c row ev rest b ls rt bs pl rows n bo arr tx log builder msg fence first:mapped u ->Yak u bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->Ybi u ev msg -> (c,row)=(168,Build_record_table 152 20 24 4) \/(c,row)=(176,Build_record_table 160 52 56 4) ->QJ.entry_call u(strlit "htab_set")(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w c)])::rest)b ls rt ->exists hp r,YGP(set_locals ls(dec_clock u))hp r.
Proof.
intros M Ru Ev Links Cr En.
destruct(YeWC u(strlit "htab_set")_ ev c rest b ls rt(proj1 M)(or_introl eq_refl)Ev En)as(tab&T&Slot).
destruct Links as(L1&L2).
assert(Row:List.In row(owner_rows warm_fields) /\Yl u(owner_record warm_fields bs tx msg)(record_offset row)=Word tab).
{ unfold Yl in*;destruct Cr as[Cr|Cr];injection Cr as -> ->;split;[exact warm152| |exact warm160|];cbn[owner_record record_offset].
- exact(Y82 u _ _ tab Slot L1).
- exact(Y82 u _ _ tab Slot L2). }
destruct Row as(Row&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(YgW u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,Yai;right;split;reflexivity).
assert(In0:YD fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(YeVW en bs pl rows n bo arr tx log builder msg fence first warm_fields row tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exists hp',r;exact Rd.
Qed.
End QdcO.
Module QTD.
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
Import Qaz QT QN QQ Qap QaJ.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics.
Import QG Qai Qba QU Qah Qac QJ QbF QbYl QbIP QDV QbYs.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QaR QN QG Qa2 Qaz.
Import QpX QcJ QfI Qn8 Qah QgZ Qbp Qac QT QaJ Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI Qaz.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qaf QJ Qab QY Qng Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qah QQ.
Import FrameIterationWork.
Import Qu0 QhE.
Import Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz.
Open Scope N_scope.
Import QbND QnC QdcO QrE QKi QbYs QbIP QDV.
Import QaT FirstDirectRows Qqq Qaq QaR Qoj QSs QcK QAM QuF QhE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition set_ok {F}(x:state 64 F):Prop:=exists hp r,YGP x hp r.
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation costb:=(Yh guestFn_calculate_delegation_cost).
Definition set_mark(p:prog 64):bool:=Yj2 p setb.
Definition YlJm:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "htab_set"].
Definition YlJn f:=negb(in_list YlJm f).
Definition get_mark(p:prog 64):bool:=Yj2 p getc.
Definition get_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_code"].
Definition YBL f:=negb(in_list get_users f).
Example set_closed:forallb(YaD set_mark YlJn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_closed:forallb(YaD get_mark YBL)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_self:get_mark getc=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlJo(f:funname):bool:=bool_decide(f=strlit "htab_set").
Example set_scopes:excludes_site set_mark(fun f=>YlJo f||YlJn f)getc=true/\excludes_site set_mark(fun f=>YlJo f||YlJn f)warmb=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YY8(p:prog 64):=YjQ p.
Definition YJ1(p:prog 64):bool:=forallb(YaD(fun q=>Yj2 q p)(in_list(YY8 p)))(functions guestAst) && (forallb(excludes_site(fun q=>Yj2 q p)(in_list(YY8 p)))(YBP p) &&forallb(in_list(YY8 p))(ep_callees p)).
Example own_checked:YJ1 setb=true/\YJ1 getc=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yor {F} p(e:state 64 F)u:YJ1 p=true ->Yj2 p p=true ->code e=Yi ->reached p e p u ->u=e.
Proof.
intros H Sm C At;apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3].
exact(proj2(YmM _ p e p u H1 H2 H3 C At Sm)).
Qed.
Lemma YlJp {F} root(e u:state 64 F):code e=Yi ->excludes_site set_mark(fun f=>YlJo f||YlJn f)root=true ->reached root e setb u ->exists c x args b ls rt,lreach root e c x/\YJ c(strlit "htab_set")args/\QJ.entry_call x(strlit "htab_set")args b ls rt/\u=set_locals ls(dec_clock x).
Proof.
intros C O At.
destruct(Yh9 set_mark YlJo YlJn set_closed root e _ u C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(YN _ _ C _ _(Y8 _ _ _ _ L))as Cx.
assert(b=setb)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
exists c,x,args,setb,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(Yor setb(set_locals ls(dec_clock x))u(proj1 own_checked)ltac:(vm_compute;reflexivity)Cx In).
Qed.
Theorem YlJq {F}(e u:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped e ->Ygs e ev rec root bs pl rows n bo arr tx log builder msg fence first ->reached warmb e setb u ->set_ok u.
Proof.
intros M(_&_& (Ex&_) &Links&a&b0& (Rm&_))At.
destruct(YlJp warmb e u(proj1 M)(proj2 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
cbn[Yh guestFn_warm_address body]in L.
destruct(YeWE _ e x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&Ea).
rewrite<-Ea in En.
exact(YlJl e 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first M Rm Ex Links(or_introl eq_refl)En).
Qed.
Lemma YlJr {F}(e u:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YE bs)) ->reached getc e setb u ->set_ok u.
Proof.
intros M Rm Order Sk At.
destruct(YlJp getc e u(proj1 M)(proj1 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;exact(Qio.active_key_region bs pl rows n bo arr tx log builder)).
change(Y7 e bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first))in Rm.
exact(Yfui e x c args(YE bs)bs tx msg fence first _ 64 b ls rt M Rm Own ltac:(lia)Sk ltac:(pose proof(proj2 Order);lia)L Here En).
Qed.
Theorem YlJs input ctxt s0 k(ex e u:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start extb ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YIq ex bs pl rows n bo arr tx log builder msg fence first ->reached extb ex getc e ->lower<=clock e ->reached getc e setb u ->set_ok u.
Proof.
intros D start At U P(target&Sponge&Order&Ready&Addr&Target)Rg Time Ru.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(YON input ctxt s0 k ex _ e D At Rg)as(bs' &Bs' &Sk).
assert(Sh:exists q,extb=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q/\ exists r2 p2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2 p2/\get_mark extb=false/\get_mark q=false/\excludes_site get_mark YBL p2=true)by(eexists;split;[reflexivity|do 2 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]]).
destruct Sh as(q&Sh&r2&p2&Shq&K1&K2&X2).
rewrite Sh in At,Rg,K1.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(QhE.step_call _ _ _ _ _ _ get_mark _ e K1 get_self Rg)as[(b&ls&rt&En&In)|(b&ls&rt&v1&z&En&Body&_&_&In)];pose proof(Qca.entry_body ex _ _ _ _ _(proj1 Mx)En)as Eb;change(bodyof(strlit "get_account"))with(Yh guestFn_get_account)in Eb;subst b.
{ exfalso.
assert(X:excludes_site get_mark YBL(Yh guestFn_get_account)=true)by(vm_compute;reflexivity).
pose proof(Qav.YaR _ _ get_closed _ _ _ _(proj1 Mx:code(set_locals ls(dec_clock ex))=Yi)X In)as No;vm_compute in No;discriminate No. }
set(en:=set_locals ls(dec_clock ex))in*.
assert(Aen:Ya en(strlit "addr")target).
{ pose proof En as(vs&Av&L&_);cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L];reflexivity. }
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_root _ ex)(conj eq_refl eq_refl:YJ(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]q)(strlit "get_account")[Var Local(strlit "addr")])En)as Rin.
pose proof(Yas _ _ _ _ In)as Tz.
assert(Low:lower<=clock z)by(change(clock e<=clock z)in Tz;lia).
pose proof(Yfg ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Rin)U P Low Sponge Rm Cache Idx Order Aen(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
set(m:=set_var _ _ _)in*.
pose proof(Yfg z m _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
assert(Mm:mapped m)by exact(YI _ _ _ _ Body(Mx:mapped en)).
rewrite Shq in In,K2.
destruct(QhE.step_call _ _ _ _ _ _ get_mark _ e K2 get_self In)as[(b&ls2&rt2&En2&In2)|(b&ls2&rt2&v2&z2&En2&Body2&_&_&In2)].
2:{ exfalso.
assert(Cm:code(set_var(strlit "c")v2(set_locals(locals m)z2))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body2)(proj1 Mm)).
pose proof(Qav.YaR _ _ get_closed _ _ _ _ Cm X2 In2)as No;vm_compute in No;discriminate No. }
pose proof(Qca.entry_body m _ _ _ _ _(proj1 Mm)En2)as Eb;change(bodyof(strlit "get_code"))with getc in Eb;subst b.
set(en2:=set_locals ls2(dec_clock m))in*.
assert(e=en2)as ->by exact(Yor getc en2 e(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 Mm)In2).
pose proof(Yfg m en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(Rm2&_).
pose proof Rm2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
exact(YlJr en2 u bs pl rows n bo arr tx log builder msg fence first(Mm:mapped en2)Rm2 Order Sk Ru).
Qed.
Theorem YlJt input ctxt s0 k(ex e u:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start costb ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YIq ex bs pl rows n bo arr tx log builder msg fence first ->reached costb ex getc e ->lower<=clock e ->reached getc e setb u ->set_ok u.
Proof.
intros D start At U P Seed Rg Time Ru.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
assert(Sh:exists sh q,costb=panLang.DecCall(strlit "code")sh(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]q/\get_mark costb=false/\excludes_site get_mark YBL q=true)by(do 2 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]).
destruct Sh as(sh&q&Sh&K1&X2).
rewrite Sh in At,Rg,K1.
destruct(QhE.step_call _ _ _ _ _ _ get_mark _ e K1 get_self Rg)as[(b&ls&rt&En&In)|(b&ls&rt&v1&z&En&Body&_&_&In)].
2:{ exfalso.
assert(Cm:code(set_var(strlit "code")v1(set_locals(locals ex)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 Mx)).
pose proof(Qav.YaR _ _ get_closed _ _ _ _ Cm X2 In)as No;vm_compute in No;discriminate No. }
pose proof(Qca.entry_body ex _ _ _ _ _(proj1 Mx)En)as Eb;change(bodyof(strlit "ext_code_of"))with extb in Eb;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_root _ ex)(conj eq_refl eq_refl:YJ(DecCall(strlit "code")sh(strlit "ext_code_of")[Var Local(strlit "addr")]q)(strlit "ext_code_of")[Var Local(strlit "addr")])En)as Rin.
refine(YlJs input ctxt s0 k(set_locals ls(dec_clock ex))e u lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Rin)U P _ In Time Ru).
pose proof Seed as(key&Floor&Order&Ix&A&Look).
exact(Yi4A ex bs pl rows n bo arr tx log builder msg fence first(strlit "addr")key _ ls rt Mx Floor Order Ix A Look En).
Qed.
End QTD.
Module Q7c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QzY QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QAu QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 QCk Qco Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf QbZ Qb2 QT QdM QaF QbJ Qft QbD Qah QQX Qpf QbF Qbu Qac Qai Qec Qab QX7 QlZ Q09 Qfb QY QaJ Qg7 Qar Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi QzG.
Import Qav Q0n QcMS QlI QAu QKE.
Open Scope N_scope.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QaG QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO Qav QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 QCk Qco Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf QbZ Qb2 QT QdM QaF QbJ Qft QbD Qah QQX Qpf QbF Qbu Qac Qai Qec Qab QX7 QlZ Q09 Qfb QY QaJ Qg7 Qar Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi QzG.
Open Scope N_scope.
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
Import QpG Qno Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK Qar.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qb2 Qg7 Qc5 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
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
Import QpG Qno Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6 QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK Qar QkF Qat Qux Qqi QdE QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Import QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qar QmW Qkh QaF QfW Qfp Ql5 QfY Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QbD QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY Qng Qaw Qb1 Qah Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn Qd6 Qah QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QSs QAM Qsz QCC QQv QSk.
Open Scope N_scope.
Import QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN QTD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation costb:=(Yh guestFn_calculate_delegation_cost).
Definition YlJu:list funname:=[strlit "warm_address";strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation set_call:=(YjC YlJu).
Definition warm_mark(p:prog 64):bool:=Yj2 p warmb.
Definition YlJv:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "warm_address"].
Definition warm_safe f:=negb(in_list YlJv f).
Definition YlJw(f:funname):bool:=bool_decide(f=strlit "warm_address").
Definition YlJx(f:funname):bool:=bool_decide(f=strlit "ext_code_of") ||bool_decide(f=strlit "calculate_delegation_cost").
Example warm_closed_all:forallb(YaD warm_mark warm_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warm_self:warm_mark warmb=true/\YJ1 warmb=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition root_ok(p:prog 64):bool:=excludes_site warm_mark(fun f=>YlJw f||warm_safe f)p&&excludes_site get_mark(fun f=>YlJx f||YBL f)p.
Example YlJy:root_ok(Yh(Ygd 244))=true/\root_ok(Yh(Ygd 250))=true/\ root_ok(Yh(Yax 241))=true/\root_ok(Yh(Yax 242))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_targets: (exists t,prefix_target YgI[](Yh(Ygd 244))=Some t/\excludes_site set_call(fun _=>true)t=true) /\ (exists t,prefix_target YgI[](Yh(Ygd 250))=Some t/\excludes_site set_call(fun _=>true)t=true) /\ (exists t,prefix_target Yb8[](Yh(Yax 241))=Some t/\excludes_site set_call(fun _=>true)t=true) /\ (exists t,prefix_target Yb8[](Yh(Yax 242))=Some t/\excludes_site set_call(fun _=>true)t=true).
Proof. repeat split;eexists;(split;[vm_compute;reflexivity|vm_compute;reflexivity]). Qed.
Definition YkI {F} root(s:state 64 F):Prop:=forall d e u,(d=getc \/d=warmb) ->reached root s d e ->reached d e setb u ->set_ok u.
  Lemma YlJz mark(root target:prog 64)(h:S):code h=Yi ->root_ok root=true ->prefix_target mark[]root=Some target ->excludes_site set_call(fun _=>true)target=true -> (forall c x f args b ls rt e d u,reached(before_mark mark root)h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->reached root h b(set_locals ls(dec_clock x)) -> (f=strlit "warm_address" /\d=warmb \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") /\d=getc) ->reached b(set_locals ls(dec_clock x))d e ->reached d e setb u ->set_ok u) ->YkI root h.
Proof.
intros C Ok T X All d e u Dd Rd Ru;apply andb_true_iff in Ok as[Ok1 Ok2].
assert(Site:exists f c x args b ls rt,lreach root h c x/\YJ c f args/\QJ.entry_call x f args b ls rt/\ (f=strlit "warm_address" /\d=warmb \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") /\d=getc) /\reached b(set_locals ls(dec_clock x))d e).
{ destruct Dd as[->| ->].
- destruct(Yh9 get_mark YlJx YBL get_closed root h _ e C Ok2 Rd get_self)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exists f,c,x,args,b,ls,rt;split;[exact L|split;[exact Here|split;[exact En|split;[|exact In]]]].
right;split;[|reflexivity];apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;auto.
- destruct(Yh9 warm_mark YlJw warm_safe warm_closed_all root h _ e C Ok1 Rd(proj1 warm_self))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exists f,c,x,args,b,ls,rt;split;[exact L|split;[exact Here|split;[exact En|split;[|exact In]]]].
left;split;[apply bool_decide_spec in N;exact N|reflexivity]. }
destruct Site as(f&c&x&args&b&ls&rt&L&Here&En&Kind&In).
assert(Inn:List.In f YlJu)by(destruct Kind as[(-> &_)|([->| ->] &_)];cbn;tauto).
destruct(YlIP _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)].
- refine(All c' x f args b ls rt e d u A1 A2 En _ Kind In Ru).
exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En).
- exfalso;pose proof(YUb set_call set_call _(YUc set_call set_call _ _ _ _ X Lv))as No.
rewrite(YrK YlJu _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact Inn|apply bool_decide_spec;reflexivity]))in No;discriminate No.
Qed.
Theorem YlK0 input ctxt s0 k lower(x s:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->exists ow u ev rec,evaluate(Yz,s)=(ow,u) /\lower<=clock u/\mapped s/\YH ev/\w2n rec+104<=w2n ev/\YaE s ev rec/\ YZ s/\YfM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Ybi s ev msg/\ YbO s msg 152/\YbO s msg 160.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
exists ow,u,ev,rec.
exact(conj eq_refl(conj Low(conj(path_mapped _ _ _ _ M Site)(conj Fr(conj Gap(conj(proj1 X)(conj Arena(conj Layout(conj Wl(conj W1 W2)))))))))).
Qed.
Theorem YlK1 {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Ygd op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YkI(Yh(Ygd op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Ygd op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct YlJy as(O1&O2&O3&O4);destruct set_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target YgI[](Yh(Ygd op))=Some t/\excludes_site set_call(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
assert(Ok:root_ok(Yh(Ygd op))=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(YlJz YgI _ t h(proj1 Mh)Ok T X _).
intros c x f args b ls rt e d v At Here En Rb Kind In Ru.
pose proof(path_mapped _ _ _ _ Mh Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Root Rb)as Ab.
assert(Tx:lower<=clock x)by(pose proof(Late _ _ Rb)as Q;change(lower<=clock x-1)in Q;lia).
pose proof(Late _ _(reached_trans _ _ _ _ _ _ Rb In))as Te.
assert(Bd:b=bodyof f).
{ exact(Qca.entry_body x _ _ _ _ _(proj1 Mb:code x=Yi)En). }
destruct Kind as[(-> & ->)|([->| ->] & ->)].
- change(bodyof(strlit "warm_address"))with warmb in Bd;subst b.
assert(e=set_locals ls(dec_clock x))as ->by exact(Yor warmb _ e(proj2 warm_self)(proj1 warm_self)(proj1 Mb)In).
refine(YlJq _ v ev rec ev bs pl rows n bo arr tx log builder msg fence first Mb _ Ru).
exact(YlJj s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 Cbk c x args _ ls rt At Here En).
- change(bodyof(strlit "ext_code_of"))with extb in Bd;subst b.
refine(YlJs input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Here En).
- change(bodyof(strlit "calculate_delegation_cost"))with costb in Bd;subst b.
refine(YlJt input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Here En).
Qed.
Theorem YlK2 {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YkI(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Yax op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(Ykkp input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct YlJy as(O1&O2&O3&O4);destruct set_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target Yb8[](Yh(Yax op))=Some t/\excludes_site set_call(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
assert(Ok:root_ok(Yh(Yax op))=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(YlJz Yb8 _ t h(proj1 Mh)Ok T X _).
intros c x f args b ls rt e d v At Here En Rb Kind In Ru.
pose proof(path_mapped _ _ _ _ Mh Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Root Rb)as Ab.
assert(Tx:lower<=clock x)by(pose proof(Late _ _ Rb)as Q;change(lower<=clock x-1)in Q;lia).
pose proof(Late _ _(reached_trans _ _ _ _ _ _ Rb In))as Te.
assert(Bd:b=bodyof f).
{ exact(Qca.entry_body x _ _ _ _ _(proj1 Mb:code x=Yi)En). }
destruct Kind as[(-> & ->)|([->| ->] & ->)].
- change(bodyof(strlit "warm_address"))with warmb in Bd;subst b.
assert(e=set_locals ls(dec_clock x))as ->by exact(Yor warmb _ e(proj2 warm_self)(proj1 warm_self)(proj1 Mb)In).
refine(YlJq _ v ev rec ev bs pl rows n bo arr tx log builder msg fence first Mb _ Ru).
exact(YlJk s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk c x args _ ls rt At Here En).
- change(bodyof(strlit "ext_code_of"))with extb in Bd;subst b.
refine(YlJs input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YT8 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Here En).
- change(bodyof(strlit "calculate_delegation_cost"))with costb in Bd;subst b.
refine(YlJt input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YT8 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Here En).
Qed.
Definition YlK3(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->YkI(bodyof f)h).
Lemma YlK4 op f k:(op=244 \/op=250) ->bodyof f=Yh(Ygd op) ->YlK3 f k.
Proof.
intros Op B;unfold YlK3,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlK0 input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(YlK1 input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Lemma YlK5 op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->YlK3 f k.
Proof.
intros Op B;unfold YlK3,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlK0 input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(YlK2 input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Definition YMA:list(funname*N):=[(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_staticcall",250)].
Lemma YlK6 a:List.In a YMA ->List.In a YFw.
Proof. cbn;tauto. Qed.
Lemma YlK7:List.Forall(fun c=>YlK3(fst c)(snd c))YMA.
Proof.
repeat constructor;cbn[fst snd].
- apply(YlK5 241);[now left|vm_compute;reflexivity].
- apply(YlK5 242);[now right|vm_compute;reflexivity].
- apply(YlK4 244);[now left|vm_compute;reflexivity].
- apply(YlK4 250);[now right|vm_compute;reflexivity].
Qed.
Theorem YlK8:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YMA ->forall z,reached YR h(bodyof(fst c))z ->YkI(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->YkI(bodyof(fst c))h)_ YlK7)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)(YlK6 _ I))as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Q7c.
Module QdcP.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qcz Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qcz Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcI QlM QnC QM3.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition set_only_row:YbJ:=(strlit "htab_set",([top;top;top],YmN)).
Definition set_plan:list(mlstring*list rng):=[(strlit "get_code",[top;top]);(strlit "warm_address",[top])].
Definition set_table T X P:=fold_live lean_rate T X P 200 set_plan(set_only_row::low_high T X P).
Definition fee_or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition set_fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in(fee_or_zero(Qhf.Ybh R(strlit "get_code") [top;top]),fee_or_zero(Qhf.Ybh R(strlit "warm_address") [top]), (fee_or_zero(Qhf.Ybh(low_high T X P) (strlit "get_code") [top;top]),fee_or_zero(Qhf.Ybh(low_high T X P) (strlit "warm_address") [top])))).
Print set_fees.
Definition set_rows:list YbJ:=Eval vm_compute in[(strlit "get_code",([top;top],fst(fst set_fees)));(strlit "warm_address",([top],snd(fst set_fees)))].
Definition same_rngs(a b:list rng):bool:=Nat.eqb(List.length a) (List.length b) &&List.forallb(fun p:rng*rng=>(fst(fst p)=?fst(snd p)) &&(snd(fst p)=?snd(snd p))) (List.combine a b).
Definition row_in(R:list YbJ) (r:YbJ):bool:=List.existsb(fun a:YbJ=>Ydc(fst a) (fst r) &&(same_rngs(fst(snd a)) (fst(snd r)) &&(snd(snd a)=?snd(snd r))))R.
Lemma same_rngs_eq a b:same_rngs a b=true ->a=b.
Proof.
unfold same_rngs;intro H;apply andb_true_iff in H as[L E];apply Nat.eqb_eq in L.
revert b L E;induction a as[|[x y]a IH];intros[|[z w]b]L E;try discriminate L;[reflexivity|].
cbn[List.combine List.forallb fst snd]in E;apply andb_true_iff in E as[E1 E2];apply andb_true_iff in E1 as[E1 E3].
apply N.eqb_eq in E1,E3;subst;f_equal;apply IH;[injection L as L;exact L|exact E2].
Qed.
Lemma row_in_in R r:row_in R r=true ->List.In r R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);destruct r as[f[k n]];cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(Yc8 g f)as[->|];[|discriminate E1];apply same_rngs_eq in E2;apply N.eqb_eq in E3;subst;exact I.
Qed.
Lemma set_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in List.forallb(row_in R)set_rows)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma set_row_holds:(forall u,reached root start setb u ->QTD.set_ok u) ->Ybs lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(YkbU lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma set_table_hold:(forall u,reached root start setb u ->QTD.set_ok u) ->List.Forall(Ybs lean_rate root start) (set_table T op_loops P).
Proof.
intro Ok;unfold set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(set_row_holds Ok)|exact(low_high_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Q7c.YkI root start ->List.Forall(Ybs lean_rate root start)set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(row_in_in _ _(proj1(List.forallb_forall _ _)set_checked a Ia))as Ra;cbv zeta beta in Ra.
intros ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code \/body=Yh guestFn_warm_address).
{ destruct Ia as[<-|[<-|[]]];cbn[fst]in D.
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "get_code")=Some(ps0,(Yh guestFn_get_code,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);left;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p|None=>body end) (eq_trans(eq_sym D)Dg)).
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "warm_address")=Some(ps0,(Yh guestFn_warm_address,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);right;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p|None=>body end) (eq_trans(eq_sym D)Dg)). }
refine(proj1(List.Forall_forall _ _)(set_table_hold body s _ _ _(fun u Ru=>Rd body s u Eb At Ru))a Ra ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
End QdcP.
Module QdcQ.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QBL QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcI QM3 QlM QgD.
Import QdcP.
  Definition gao:=strlit "get_account_optional".
Definition call_names:list mlstring:=List.map strlit["get_account";"is_account_alive";"ext_code_of";"calculate_delegation_cost";"increment_nonce";"move_ether";"frame_prologue";"frame_start";"start_child";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition op_names:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition call_plan:=Eval vm_compute in List.filter(fun a:mlstring*list rng=>List.existsb(Ydc(fst a))call_names) (List.app later_names(List.app YEG Yyi)).
Definition read_rows T X P:=fold_live lean_rate T X P 200[(strlit "htab_get",[top;top])] (low_high T X P).
Definition or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition read_fees T X P R:=(or_zero(Qhf.Ybh R(strlit "htab_get") [top;top]),or_zero(lwalk lean_rate T X P R 200[]YU8),or_zero(lwalk lean_rate T X P R 200[]YtQ),or_zero(lwalk lean_rate T X P R 200[]YeZ),or_zero(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))).
Definition fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in read_fees T X P(read_rows T X P)).
Definition get_fee:=Eval vm_compute in fst(fst(fst(fst fees))).
Definition zero_fee:=Eval vm_compute in snd(fst(fst(fst fees))).
Definition test_fee:=Eval vm_compute in snd(fst(fst fees)).
Definition witness_fee:=Eval vm_compute in snd(fst fees).
Definition back_fee:=Eval vm_compute in snd fees.
Lemma fees_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_rows T X P in YdF(Qhf.Ybh R(strlit "htab_get") [top;top])get_fee&&(YdF(lwalk lean_rate T X P R 200[]YU8)zero_fee&&(YdF(lwalk lean_rate T X P R 200[]YtQ)test_fee&& (YdF(lwalk lean_rate T X P R 200[]YeZ)witness_fee&&YdF(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))back_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma five a b c d e:a&&(b&&(c&&(d&&e)))=true ->a=true/\b=true/\c=true/\d=true/\e=true.
Proof. destruct a,b,c,d,e;cbn;intro H;try discriminate H;auto 6. Qed.
Definition ready_fee:N:=Eval vm_compute in Yl6 zero_fee test_fee witness_fee back_fee.
Lemma ready_fee_is:Yl6 zero_fee test_fee witness_fee back_fee=ready_fee.
Proof. vm_compute;reflexivity. Qed.
Print ready_fee.
Definition call_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],ready_fee))::read_rows T X P).
Definition set_ops:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall"].
Definition set_call_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],ready_fee))::read_rows T X P)).
Definition plain_fee(R:list YbJ)f:N:=or_zero(Qhf.Ybh R f[]).
Definition call_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(Ydc f)set_ops then Q else R)f)))op_names).
Print call_rows.
Definition has_row(R:list YbJ)f n:bool:=List.existsb(fun a:YbJ=>Ydc(fst a)f&&(match fst(snd a)with[]=>true|_=>false end&&(snd(snd a)=?n)))R.
Lemma has_row_in R f n:has_row R f n=true ->List.In(f,([],n))R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(Yc8 g f)as[->|];[|discriminate E1];destruct l;[|discriminate E2];apply N.eqb_eq in E3;subst m;exact I.
Qed.
Lemma call_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(Ydc(fst a))set_ops then Q else R) (fst a) (snd(snd a))))call_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_rows_hold:List.Forall(Ybs lean_rate root start) (read_rows T op_loops P).
Proof. unfold read_rows;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_high_hold root start Given Pre Hot)]. Qed.
Lemma account_row:Yod root start ->Ybs lean_rate root start(gao,([top],ready_fee)).
Proof.
intros Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K).
destruct(five _ _ _ _ _ fees_checked)as(Q1&Q2&Q3&Q4&Q5).
rewrite<-ready_fee_is.
exact(account_alive lean_rate ltac:(vm_compute;discriminate)root start bs pl rows n bo arr tx log builder msg fence first key T op_loops P(read_rows T op_loops P) (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot)read_rows_hold zero_fee(YdT _ _ Q2)test_fee witness_fee back_fee(YdT _ _ Q3) (YdT _ _ Q4) (YdT _ _ Q5)s K At M H).
Qed.
Lemma call_table_hold:Yod root start ->List.Forall(Ybs lean_rate root start) (call_table T op_loops P).
Proof.
intro Rd;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(account_row Rd)|exact read_rows_hold].
Qed.
End Under.
End QdcQ.
Module QdcR.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem Qak.
Import Qfl Qj2 Qyl QaP QbM QY.
Import Qcz QJ QY QvJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import QAt Qhf Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum QbM Qab.
Import QhT QU QIm Qsp.
Import Qcz Qds Qfo Qcg QEz QF2 Qnv Qxq QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QaS QJ QY QeQ Qao Qg2 QaP Qm0 Qag Qcz Qme Qav.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ QY Qav Qag QaS.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker Qae.
Import Basic.
Import Qak Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl QDN Qa2 QFR QGU QHQ QjS Qjq QDA Qdx Qcz Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ Qnv QhT Qsp QGP QKa QeW Qak Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdcG QdcH QdcI QM3 QlM QgD.
Import QdcP.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab QKp Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qak Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe Qan Qae QQ.
Import Parameters.
Import HostMemory.
Import Qc7 Qas QT QU QQ Qkt QJ QgY Qab Qnu QN QaT QaJ Qat QiA QlQ QpZ Qae QM3 QRV QVC QyD QnC Qhf QeC QdH Qak Qvg.
Import QcK Qav QSs Qoj QAM Qut QaD Qau Qag QlM QdcQ QJe Q9R QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live.
  Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition leaf_name:=strlit "ws_account_leaf".
Definition witness_new T X P:=fold_live lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] ((leaf_name,([top],leaf_price))::read_rows T X P).
Definition slab_fee:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in or_zero(lwalk lean_rate T X P(witness_new T X P)200[]YeZ)).
Lemma slab_fee_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in YdF(lwalk lean_rate T X P(witness_new T X P)200[]YeZ)slab_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition start_step(l:list funname):list funname:=List.map fst(List.filter(fun it=>negb(List.forallb(fun k=>keeps_key k(fun f=>negb(in_list l f))(fst(snd(snd it))))YiO))(functions guestAst)).
Definition start_writers:list funname:=Eval vm_compute in Nat.iter 12 start_step[].
Print start_writers.
Definition past_start(f:funname):bool:=negb(in_list start_writers f).
Lemma pins_closed:List.forallb(fun k=>List.forallb(entry_ok k past_start)(functions guestAst))YiO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma keys_run {F} (p:prog 64) (x y:state 64 F)r:code x=Yi ->List.forallb(fun k=>keeps_key k past_start p)YiO=true ->evaluate(p,x)=(r,y) ->forall k,List.In k YiO ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Proof.
intros Cx Ok E k I;pose proof(proj1(List.forallb_forall _ _)Ok k I)as Kp.
exact(Yao k past_start(proj1(List.forallb_forall _ _)pins_closed k I)(p,x)Cx Kp _ _ E).
Qed.
  Definition leaf_mark(p:prog 64):bool:=Yj2 p leafb.
Definition leaf_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[leaf_name].
Definition leaf_safe f:=negb(in_list leaf_users f).
Lemma leaf_closed:forallb(YaD leaf_mark leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition ask_body:prog 64:=Yh guestFn_ws_get_account_optional.
Definition ask_rest:prog 64:=match ask_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma ask_shape:ask_body=DecCall(strlit "leaf")(Comb[One;One;One])leaf_name[Var Local(strlit "addr")]ask_rest/\ excludes_site leaf_mark leaf_safe ask_rest=true/\leaf_mark ask_body=false/\leaf_mark YeZ=false/\ excludes_site leaf_mark leaf_safe(panLang.Return(Var Local(strlit "a")))=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma leaf_root:forallb(YaD leaf_mark(in_list(YjQ leafb)))(functions guestAst)=true/\ forallb(excludes_site leaf_mark(in_list(YjQ leafb)))(YBP leafb)=true/\forallb(in_list(YjQ leafb))(ep_callees leafb)=true/\leaf_mark leafb=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma marks_keep:List.forallb(fun k=>keeps_key k past_start(mark_at "ts" 8))YiO=true/\ List.forallb(fun k=>keeps_key k past_start(Yh guestFn_record_pre_state_read))YiO=true.
Proof. split;vm_compute;reflexivity. Qed.
Section Read.
Context {F:Type}.
Local Abbreviation C:=lean_rate.
Lemma Rate:12<=C.
Proof. vm_compute;discriminate. Qed.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first key:word 64.
Local Abbreviation marks:=(@QlM.marks F bs pl rows n bo arr tx log builder msg fence first key).
Local Abbreviation get_fee:=QdUs.get_60.
Variables ws child nib:word 64.
Variable kinds:word 64 ->trie_block_kind.
Variable live:word 64 ->Prop.
Local Abbreviation slab:=(fun x:state 64 F=>slab_forest x ws bs child nib kinds live).
Variables(root:prog 64)(start:state 64 F).
Lemma get_frame_passes i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->Yj en=Yj s ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)(YA(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply YuU;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlI4 bs pl rows n bo arr tx log builder msg fence first d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(YTB d))=Some(ValWord(YSm bs tx d)))by(destruct(YUe bs pl rows n bo arr tx log builder msg fence first key i s K);destruct d;assumption).
pose proof(YZf s(strlit(YTB d)) (YSm bs tx d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold Yoa in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(QdUs.YP1 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yv5 s en hp row E Ready).
- intros en Cr Me He Keep;assert(Fr:Yj en=Yj s).
2:{ refine(Q en(marks_frame bs pl rows n bo arr tx log builder msg fence first key i s en K Fr _)Fr(reached_child _ _ _ _ _ _ At Cr)Me He).
unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K)). }
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(Ysl st u v(proj1 M)E)end.
Qed.
  Lemma region_low(x:state 64 F)a:Yak x bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n ws ->w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88) /\YD(n2w 88)(w2n bs+80-88)a.
Proof.
intros _ Low L U;split;[left;left;right;right;right;right;right;split;reflexivity|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Low;lia.
Qed.
Lemma slab_frame(x y:state 64 F):slab x ->Yj y=Yj x ->slab y.
Proof.
intros S E;refine(slab_move x y _ _ _ _ _ _ S(fun k _=>f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E)(fun a _ _=>f_equal(fun st:state 64 F=>memory st a)E)).
Qed.
Lemma kept_slab(x y:state 64 F):globals y=globals x \/(forall k,List.In k YiO ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Yak x bs pl rows n bo arr tx log builder msg fence first -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory y a=memory x a) ->slab x ->slab y.
Proof.
intros G Tb Keep Sl;pose proof Sl as(_&_&_&_&_&_&_&_&_&_&Fr&_).
refine(slab_move x y _ _ _ _ _ _ Sl _ _).
- destruct G as[G|G];[intros k _;now rewrite G|exact G].
- intros a L U;destruct(region_low x a Tb Fr L U)as(R&Cell);exact(Keep _ _ a R Cell).
Qed.
Lemma transaction_slab(x y:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Ya x(strlit "addr")key ->evaluate(mark_at "ts" 8,x)=(None,y) ->slab x ->slab y.
Proof.
intros Tb M A E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj1 marks_keep)E))Tb _ Sl).
exact(Y51 x y bs tx msg fence first _(Build_record_table 8 20 24 32)"addr" key Tb(or_introl eq_refl)M A E).
Qed.
Lemma block_slab(x y:state 64 F)rv:Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return rv),y) ->slab x ->slab y.
Proof.
intros Tb M E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj2 marks_keep)E))Tb _ Sl).
exact(YfYm x y bs tx msg fence first _ rv Tb M E).
Qed.
Local Abbreviation deep:=(fun x:state 64 F=>YaJ(w2n bs)(globals x)).
Lemma one_shot f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof. exact(one_argument key f body0 s body ls rt). Qed.
Lemma leaf_entry(u s:state 64 F):mapped u ->Ya u(strlit "addr")key ->reached YeZ u leafb s ->Yj s=Yj u/\Ya s(strlit "addr")key.
Proof.
intros M A At;destruct ask_shape as(Sh&Ex1&N1&N2&Ex2);destruct leaf_root as(L1&L2&L3&L4).
destruct(QhE.step_call _ _ _ _ _ _ leaf_mark leafb s N2 L4 At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Cm.
pose proof(Qav.YaR _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals u)m))=Yi)Ex2 In)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot(strlit "ws_get_account_optional") (ask_body,One)u b ls rt ltac:(vm_compute;reflexivity)M A En)as(-> &Ax);cbn[fst]in In.
set(x:=set_locals ls(dec_clock u))in*.
assert(Mx:mapped x)by exact M.
rewrite Sh in In,N1.
destruct(QhE.step_call _ _ _ _ _ _ leaf_mark leafb s N1 L4 In)as[(b&l1&r1&En1&In1)|(b&l1&r1&val&m&En1&Run&_&_&In1)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mx))as Cm.
pose proof(Qav.YaR _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals x)m))=Yi)Ex1 In1)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot leaf_name(leafb,Comb[One;One;One])x b l1 r1 ltac:(vm_compute;reflexivity)Mx Ax En1)as(-> &Ay);cbn[fst]in In1.
destruct(YmM(YjQ leafb)leafb _ leafb s L1 L2 L3(proj1 Mx:code(set_locals l1(dec_clock x))=Yi)In1 L4)as(_& ->).
split;[reflexivity|exact Ay].
Qed.
Lemma leaf_row(u:state 64 F):mapped u ->Ya u(strlit "addr")key ->slab u ->deep u ->Ybs C YeZ u(leaf_name,([top],leaf_price)).
Proof.
intros M A Sl(hp&Hp&Lo&Hi)ps body sh D s vs At Ms Hs _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi leaf_name=Some([(strlit "addr",One)],(leafb,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(leaf_entry u s M A At)as(Fr&As).
refine(YoA C s leafb leaf_price ltac:(vm_compute;reflexivity)Ms Hs _).
refine(leaf_forest_work s ws bs child nib kinds live hp key Ms(slab_frame u s Sl Fr)As _ Lo Hi).
unfold Yn;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))Fr:FLOOKUP(globals s)(strlit "heap_ptr")=_);exact Hp.
Qed.
Lemma record_step(en u:state 64 F)i:marks i en ->mapped en ->slab en ->evaluate(record_call,en)=(None,u) ->slab u/\deep u/\Ya u(strlit "addr")key.
Proof.
intros(Tb&Ph&A)M Sl E.
pose proof Tb as(hp&_&_&_&H&_&Lim&B1&B2&B3&B4&B5&_).
destruct(Qjy.call_none _ _ _ _ E)as(b&ls&rt&v&z&En&Run& ->).
destruct(one_shot(strlit "record_pre_state_read") (record_body,One)en b ls rt ltac:(vm_compute;reflexivity)M A En)as(Eb&_);cbn[fst]in Eb;subst b.
split;[|split;[|exact A]].
- refine(slab_frame z(set_locals(locals en)z)_ eq_refl).
refine(block_slab(set_locals ls(dec_clock en))z v _ M Run(slab_frame en _ Sl eq_refl)).
exact(Ycu en(set_locals ls(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tb).
- refine(YGM record_call en _(w2n bs)None(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)_ E I).
exists hp;split;[exact H|lia].
Qed.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start YeZ u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->Ycl C u YeZ slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(YaW YeZ u)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate YeZ u(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM witness_rate YeZ u(Qff.Ybh hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold YeZ u more_extras G2)as Ts.
pose proof(few_paid_hold YeZ u G2 P2 H2)as Ps.
refine(walk_alive C YeZ u T X P(witness_new T X P)Ts(op_loops_hold YeZ u)Ps _ YeZ slab_fee u(YdT _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply fold_live_ok;[exact Ts|apply op_loops_hold|exact Ps|constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold YeZ u G2 P2 H2)]].
Qed.
Lemma slab_lookup i d q b(s:state 64 F):marks(Some i)s ->slab s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->slab en ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q))) (1+(mark_fee+(YA(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K Sl At M H Q;destruct(five _ _ _ _ _ fees_checked)as(_&_&Q3&_&_).
apply YiA;[exact(YlI7 C Rate bs pl rows n bo arr tx log builder msg fence first key _ s K M H)|].
intros u E Hu;pose proof(YlI6 C Rate bs pl rows n bo arr tx log builder msg fence first key i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
pose proof(transaction_slab s u(proj1 K)M(proj2(proj2 K))E Sl)as Su.
refine(get_frame_passes(after i)pair_shape d(Seq YtQ q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Fr Ae Me He;apply YiA.
{ exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ en(YdT _ _ Q3) (reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(slab_frame u en Su Fr) (reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Lemma pre_state_slab(s:state 64 F):marks(Some false)s ->slab s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_pre_state_account_optional)(pre_fee zero_fee test_fee slab_fee).
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K Sl At M H;unfold pre_program,pre_fee in*;rewrite Rg in*.
refine(slab_lookup false false(Seq record_call YeZ)_ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&Q2&_&_&_);apply YiA.
{ exact(YlI8 C Rate root start bs pl rows n bo arr tx log builder msg fence first key T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_(YdT _ _ Q2)None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros u E Hu;destruct(record_step en u None Ke Me Se E)as(Su&Du&Au).
exact(witness_alive u(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu Su Du Au).
Qed.
Theorem account_slab(s:state 64 F):marks(Some true)s ->slab s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_account_optional)(Yl6 zero_fee test_fee slab_fee back_fee).
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K Sl At M H;unfold YlIB,Yl6 in*;rewrite Rg in*.
refine(slab_lookup true true YlIA _ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&_&_&_&Q5);apply YuU;[exact Me| |].
- intros body ls rt Enter.
destruct(one_shot(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(pre_state_slab _(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A) (slab_frame en _ Se eq_refl)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ z(YdT _ _ Q5) (reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
  Definition slab_read {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e/\slab_forest e ws bs child nib kinds live.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition slab_reads {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_read e.
Lemma slab_reads_ready {F} root(s:state 64 F):slab_reads root s ->Yod root s.
Proof. intros R e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&ws&c&nib&ki&li&K&_);exact(ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ b(ex_intro _ msg(ex_intro _ fe(ex_intro _ fi(ex_intro _ key K))))))))))))). Qed.
Definition slab_account_fee:N:=Eval vm_compute in Yl6 zero_fee test_fee slab_fee back_fee.
Lemma slab_account_fee_is:Yl6 zero_fee test_fee slab_fee back_fee=slab_account_fee.
Proof. vm_compute;reflexivity. Qed.
Print slab_fee. Print ready_fee. Print slab_account_fee.
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) ->slab_reads root start ->Ybs lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&ws&child&nib&kinds&live&K&Sl).
rewrite<-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End QdcR.
Module QdcS.
Import byte.
Import Qll QDe QpG QpI Qdx Qav QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qan Qap QmG QJ Qab QN QG Qad QFj QH8 QcK Qxd Qaq QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QuF QJC QJu Qf1 QAM Qav QlM Q76 Qoj QhE Qsz QgD.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import Ast.
Import Qbe QT Qap QN Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qad Qm0 Qcz Qav.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker Qad.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qaq Qdx Qcz Qcg.
Import QGP QeW QKA QdbT.
Import Qdc2 QKB Qt1 QlU Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QlU QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QdcB.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdbT QM3 QlM QgD.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj QlU QcB Qc1 Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe Qan QcB.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QM3 QVC QnC Qhf QeC Qad QdH.
Import QcK Qav Qoj QAM QlM Qut QdcR QJe Qhe.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition slab_seen {F}(e:state 64 F):Prop:=exists bs ws child nib kinds live,FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\slab_forest e ws bs child nib kinds live.
Definition sees_slab {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_seen e.
Theorem both_reads {F} root(s:state 64 F):Yod root s ->sees_slab root s ->slab_reads root s.
Proof.
intros R Sl e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&K).
destruct(Sl e At)as(bs' &ws&c&nib&ki&li&G&Fo).
destruct(YUe bs pl rows n bo arr tx log b msg fe fi key(Some true)e K)as(G0&_);rewrite G0 in G;injection G as<-.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi,key,ws,c,nib,ki,li;exact(conj K Fo).
Qed.
Lemma seen_move {F}(x y:state 64 F)bs ws child nib kinds live:FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) ->slab_forest x ws bs child nib kinds live -> (forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->slab_seen y.
Proof.
intros G Fo K Me;exists bs,ws,child,nib,kinds,live;split;[rewrite K by(left;reflexivity);exact G|].
exact(slab_move x y ws bs child nib kinds live Fo(fun k I=>K k(or_intror I))Me).
Qed.
Lemma seen_frame {F}(x y:state 64 F):slab_seen x ->Yj y=Yj x ->slab_seen y.
Proof.
intros(bs&ws&c&nib&ki&li&G&Fo)E;refine(seen_move x y bs ws c nib ki li G Fo _ _).
- intros k _;exact(f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E).
- intros a _ _;exact(f_equal(fun st:state 64 F=>memory st a)E).
Qed.
  Theorem placed_slab {F}(e:state 64 F)ws bs nib:Ycm e ws bs ->FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals e)YaF=Some(ValWord nib) ->Yb5 e YcZ YcY YG ->w2n YG<=w2n ws ->w2n nib+64<=w2n ws ->w2n bs<=w2n Yy ->slab_seen e.
Proof.
intros(lo&hi&_&tab&bound&kinds&live&child&_&_&_&Ch&Top& (Blocks&Graph&_) &Sep&Lc&_)G W N0 K Fr Nw Lim.
exists bs,ws,child,nib,kinds,live;split;[exact G|].
refine(conj W(conj N0(conj K(conj Ch(conj Graph(conj Lc(conj _(conj(proj2 Blocks)(conj _(conj Lim(conj Fr Nw))))))))))).
- intros x Lx;pose proof(proj1 Blocks x Lx)as B;pose proof(Sep x Lx)as Sx;split;[|lia].
destruct Sx as[Sx|Sx];[|exact Sx].
exfalso;assert(0<Yc6(kinds x))by(destruct(kinds x);vm_compute;reflexivity);lia.
- lia.
Qed.
Lemma seen_enter {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->slab_seen s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\slab_seen(set_locals ls(dec_clock s)).
Proof.
intros C D R(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
exact(seen_frame s _ R eq_refl).
Qed.
Lemma head_seen {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->slab_seen z ->sees_slab body0 z) ->slab_seen e ->sees_slab(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(seen_enter e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaR _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem optional_slab {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab optional e.
Proof.
intros C R u At;rewrite(proj2(YmM(YjQ optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem get_account_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem alive_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>get_account_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem cost_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(head_seen _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Local Abbreviation named:=Qf1.named.
Theorem seen_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x))) ->sees_slab root s.
Proof.
intros C O All e At.
destruct(Yh9 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
End QdcS.
Module QdcT.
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
Import QpG Qno Qdl QhH QdM Qap QbJ QbD Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QjV.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR Qbd Qa6 Qlh QaW QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import QkF Qat Qux QiM QtY QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR Qbd Qa6 Qlh QaW QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QkF Qat Qux QiM QtI Qcu Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QVo QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qag Qd3 Qhe Qju QbR QO1 Qcs5.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
  Lemma dispatch_pins:List.forallb(fun k=>keeps_key k past_start Yz)YiO=true/\List.forallb(fun k=>keeps_key k past_start Yev)YiO=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma bs_pin:List.forallb(entry_ok(strlit "bs")past_start)(functions guestAst)=true/\keeps_key(strlit "bs")past_start Yz=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma dispatch_keys {F}(s u:state 64 F)p:code s=Yi ->reached Yz s p u ->forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k.
Proof.
intros C At k[<-|I].
- exact(proj2(Yaf(strlit "bs")past_start(proj1 bs_pin)_ _ _ _ C(proj2 bs_pin)At)).
- exact(proj2(Yaf k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)(proj1 dispatch_pins)k I)At)).
Qed.
Lemma dispatch_ws {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws).
Proof. intros((hp&_&_&_&_&W) &_);exact(proj1 W). Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem dispatch_slab input ctxt s0 k(s:S)ws bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Ya1 start ws ->Ycm s ws bs ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->slab_seen s.
Proof.
intros D start Site Bs Lim(Fr&_&_&nib&Nb&Nw)Place Ws.
pose proof(Y22 input ctxt s0 k s _ s D Site(reached_root _ _))as No.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
assert(Keys:forall k,List.In k YiO ->FLOOKUP(globals s)k=FLOOKUP(globals st)k).
{ intros key I;exact(proj2(Yaf key past_start(proj1(List.forallb_forall _ _)pins_closed key I)_ _ _ _(YN _ _(proj1 M)_ _ Visit) (proj1(List.forallb_forall _ _)(proj2 dispatch_pins)key I)From)). }
refine(placed_slab s ws bs nib Place Bs Ws(eq_trans No Nb)_ Fr Nw Lim).
pose proof(YjHW start st M Base Visit)as(Ka&Kb&Kr).
split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem slab_self_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s YEP h ->Yj h=Yj s ->sees_slab YEP h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YF s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfh bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(seen_lexical[strlit "get_account"]YEP h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlIj in L.
assert(Pick:exists mid,evaluate(YrS,h)=(None,mid) /\lreach YlIi mid c y).
{ destruct(Y8P _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]]; [contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(Yfy _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)]; [|exfalso;exact(Yfj _ _ _ _ _ _ Tail Here N2)].
assert(args=[YF3])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YI _ _ _ _ Fee Mh)as Mm.
assert(b=Yh guestFn_get_account)as ->by(rewrite(Qca.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(Y62 h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Y0p s h en ev(YNf s h ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YF en ev).
{ change(YF mid ev);unfold YF.
rewrite(Yao _ _(proj1 active_writer_table)(YrS,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
pose proof(dispatch_slab input ctxt s0 k s ws bs D Site Bs ltac:(lia)Work Place(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref))as Seen.
destruct Seen as(b2&w2&ch&nb&ki&li&Gb&Fo).
refine(get_account_seen en(proj1(YI _ _ _ _ Fee Mh))_).
refine(seen_move s en b2 w2 ch nb ki li Gb Fo(dispatch_keys s en _(proj1(path_mapped _ _ _ _ M Site)) (Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))Here En))_).
intros a L1 U1;apply Words;left.
pose proof Fo as(_&_&_&_&_&_&_&_&_&Li&_).
change(w2n Yy)with scratchStart in Li;lia.
Qed.
End Heads.
Definition opcode_slab(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->sees_slab(bodyof f)h).
Theorem slab_selfbalance_covered:opcode_slab(strlit "op_selfbalance")71.
Proof.
unfold opcode_slab,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=YEP)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(slab_self_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End QdcT.
Module QdcU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Lia.
Import QG QY Qaw Qah QJ QT QaI Qai Qb6 Qcy QN QQ Qb8 QdG Qgy QkV Qpx QsC.
Import Qhv QBO QdEQ.
Import QdF0 QdFz QdG0.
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
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QxJ Qej Qj2 Qyl QaP Qot Qgy QdG QbM QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG.
Import words.
Import QG QaiF Qag QQ QJ QN QT Qby QaH Qai QY QgW Qhy QaX Qad Qac Qah QaT Qaw QZ Qan QhI QaI QbY Qb8 Qab Qat QfS QaE Qa9 QbX QtT QtV QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QnY Qhe Qas QZ QQf QaE QbR Qat Qby Qai QN QT QJ Qag QG QQ QY QaX Qac Qah QaT Qaw Qan Qab QbX QtT QtV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QaI QNI Qb1F Qhe QZ QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qaw Qas QZ Qan QaM Qgk QbR QfF Qat Qad Qby QiB QcYc QcYd Qhe QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qhe QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QaS QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr Qgy Qot QdG Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qan Qah Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qb8 QaH QT Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qad Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QaS QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 Qtl QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qcy Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT QdG Qk2 Qdx QpI QSu QyS QaE Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Qad Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc QaS.
Import RunInvCont.
Import Qdc QLM QhA QaI QAl QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW Qhy QhI QbY Qb8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QME QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel QIS.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qtl QRk QhD.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l QbRy Qac Qah Qag.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QaI QaE QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh QZ Qab Qac QfW Qfp Ql5 Qan Qa2 QoP Qbp QaP Qjv QbR Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm QdG Qb6 Qgy Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO Qac QaI QdO Qab QaQ QT Qag Qan QQ QJ QN QED Qat QiN QaE QZ Qas QG QY QbR Qhe Qai QaT QH7 QnY Qad QaS QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QaE QG QJ QN QT QQ Qac QY Qaw Qah Qai QaI QbY QZ Qad Qh5.
Import QY9 QcqI Qhy QaX.
Import QaZc QaYF.
Import QQb.
Import QgW.
Import QZ Qa9.
Import QcK QaQ Qah QED QY Qdc Qlc Qot QdO Qqh QJ QaI Qab QQ QG QN QT Qac Qad QaS QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Q4Z Qr5 QaE QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 Qb8 QeN Qan ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF Qai Qaw QdG QaM QrM Qao1 QaoC Qao4 Qao2 Qao3 Qao7 Qgy QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdEy QdFw.
Import QdIb Qj2 QdBz Qaqw Qot Qat QaS QH7 Qap2 Qaqq Qaog QdGC QdG1 QdG0 QdZO QdIc Qys Qej QcR Qcn Qcl Qyj Qq2 QnY Qhe QdbI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlK9(y:S)(top:N)(s:S):=forall a,88<=w2n a ->w2n a+8<=top ->memory s a=memory y a.
Definition YlKA(start en:S):Prop:=exists ws bs upper hi,Ycm en ws bs/\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ Ya1 start ws/\hi<=w2n ws/\w2n bs+80<=w2n upper/\w2n upper<=w2n Yy/\YaJ(w2n bs)(globals en) /\YkLu en upper hi.
Theorem YlKB input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YoL start ->YIO start ->Yhl start -> (forall b,reached QG.entry_call start YaM b ->YlE YaM b(YjA start)Y8g) ->forall en,reached QG.entry_call start replay en ->1<=clock en ->YlKA start en.
Proof.
intros D start Meter Runs Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Pairs))as(U&P).
assert(Lift:forall c,YC QG.entry_call start c/\YB QG.entry_call start c).
{ intro c;split.
- intros p st f args bd ls sh Full R Call Entry Time A0;exact(U p st f args bd ls sh Full R Call Entry ltac:(lia)A0).
- intros tag st scratch frame R Time X Y;exact(P tag st scratch frame R ltac:(lia)X Y). }
destruct(Runs 0(N.le_0_l _)(proj1(Lift(0+1)))(proj2(Lift(0+1))))as(Txs&_).
pose proof(proj2(proj2(Yk4Y input ctxt s0 k 0 D Meter Lift))(N.le_0_l _))as Seeds.
pose proof(YkBB input ctxt s0 k D Meter Runs Lift)as TxLow.
pose proof(YkBt input ctxt s0 k D Pairs Meter Runs)as Lists.
destruct(Lift 1)as(U1&P1).
  destruct(Yds6 start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Yds2 e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaM b site caller)by exact(ProofBatch0064.Qan0.lreach_compose _ _ _ _ _ _(YAH _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(YsW list_mark(strlit "compute_state_root")YaM list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YAH _ _ _ _ _ PathY)as Lb.
pose proof(reached_trans _ _ _ _ _ _ Rb(Y8 _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(Yas _ _ _ _(Y8 _ _ _ _ Ly));lia).
  destruct(YdxL input ctxt s0 k en D Re U P Frames)as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9&_).
  destruct(YlI1 input ctxt s0 k 1 b y D U1 P1 Seeds Txs TxLow Rb Lb Ty)as(bo&arr&pl&rows&n&bs1&cell&log&_&Ws0&Bs0&_&_&Cat&Log&_&_&_& ((_& (hp0&world&item&Hp0&Works&Live&Forest&_) &_) &_)).
destruct location_keys_checked as(_&_&CBs&_).
pose proof(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Lb)(Y8 _ _ _ _ Ly))as Rcaller.
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yaf _ _ QdFw.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YPM))Rcaller)). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yaf _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YPM))Rcaller)). }
assert(E3:FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by exact(proj2(Yaf _ _ QdFw.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YPM))(Y8 _ _ _ _ Lb))).
rewrite Bs,Bs0 in E2;injection E2 as<-.
pose proof Live as(Wy&Slot&_&Above&_).
rewrite Wy,<-E1,Ws in E3;injection E3 as ->.
pose proof Cat as((By&_) & (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&_&_& (Oc&_&_&Fd) &_) &_).
  destruct(YsW Yds0(strlit "compute_state_root")list_site Yds1 y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(reached_trans _ _ _ _ _ _ Ry(Y8 _ _ _ _(YAH _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
set(P0:=YlK9 y(w2n bs+80)).
assert(Frame:forall s t:S,Yj t=Yj s ->P0 s ->P0 t).
{ intros s t E K a A B;refine(eq_trans _(K a A B));exact(f_equal(fun st:S=>memory st a)E). }
assert(Calls:YlE list_site y P0 YkB3).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkB3 in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkB6 y q u xs Lq Hq)as(-> & -> & ->).
apply(Frame z(Yj z)eq_refl).
pose proof(QdF0.YXr y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl.
set(low:=n2w(w2n log+YP):word 64).
assert(Lw:w2n low=w2n log+YP).
{ unfold low;rewrite w2n_n2w;apply N.mod_small.
pose proof Cat as(_& (i2&h2&k2&l2&o2&t2&_&_&J2&_&_&_&LogBo&_) &_).
rewrite Log in J2;injection J2 as<-;pose proof(w2n_lt bo);lia. }
pose proof(Lists y[]ls1 rt1 bs bo arr log low Rl Eq Ty By Oc(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Log Lw)as Ready.
intros a A B;exact(Yk7R start y z ls1 r bo arr pl rows n bs cell low M Base Rl Body Cat Ready a(or_introl(conj A B))).
- exact(Ydrw list_site y P0 _ q u _ xs body ls1 rt1(proj1 My) (YdsI list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yj before)before eq_refl).
refine(Y70 list_site y P0(fun _=>false)Yds0 YkB3 _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yj y)eq_refl(fun a _ _=>eq_refl)). }
rewrite Phrase in End.
destruct(Yds5 before caller site args replay ls rt Mbefore End Here Enter)as(upper0&_&_&_&_&Mem&_).
rewrite<-Een in Mem.
assert(Base88:88<=w2n YG)by(vm_compute;discriminate).
exists ws,bs,upper,hi;split;[|split;[exact Ws|split;[exact Bs|split;[exact Works|split;[exact F4|split;[exact F9|split;[exact F1|split;[exists cache;split;[exact H|lia]|]]]]]]]].
- destruct Forest as(l0&h0&Min&Fr);exists l0,h0;split;[exact Min|].
pose proof Fr as(tab1&bd&ki&li&ch&Slot1&Room1&_).
refine(Yr7 y en ws bs l0 h0 tab1 Fr Slot1 _ _).
+destruct Slot as(_&Sl);unfold Yl in Sl;rewrite Sl in Slot1;injection Slot1 as<-;exact Above.
+pose proof(proj1 Works);intros a A B;rewrite Mem;apply Before;lia.
- exact(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YXh input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout).
Qed.
Theorem YlKC:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->YlKA start en).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei YkLD)))).
intros input ctxt s0 k(D& (_&Sites&_) & (Meter&Runs&_) & (_&_&_&_&Frames&_)).
exact(YlKB input ctxt s0 k D Meter Runs Sites Frames).
Qed.
End QdcU.
Module QdcV.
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
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 Qad QgZ Qbp QT Qq6 QhO.
Import Qad Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qu0.
Import IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QQ Qbu QJ Qab Qvk QfI QN QG Qar.
Import QkF Qat Qux QtI QyF QAO QxZ QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK QFj QH8 Qxd Qaq QoQ.
Import QJu MessageFields.
Import Qax Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qad Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK.
Import Qu0 IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QQ Qbu.
Import QJ Qab Qvk QfI QN QG Qar QkF Qat Qux QtI Qkm.
Import QAM QxZ QlM Qsz Quo.
Import Parameters SourceSemantics.
Import Qap Qfp QQ QbF QJ QN QG Qad Qdl QWL Qsz.
Import SiteTracker.
Import QdcS QdcR QJe.
Import ListNotations.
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
Import Qab QQ QT QN QaS Qe0 QaVX QbTr QHh QJf Qar Qad QAM Qmz Qax Qzy QdbB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition field_of n:exp 64:=RField n(Var Local(strlit "leaf")).
Definition decode_args:list(exp 64):=[field_of 1;field_of 2;Var Local(strlit "a")].
Definition no_leaf:prog 64:=panLang.If(Cmp asm.Equal(field_of 0)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 1)))panLang.Skip.
Example optional_parts:YD8=DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")] (Seq no_leaf(DecCall(strlit "a")One(strlit "alloc")[panLang.Const(n2w 56)](Seq(panLang.Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args)(panLang.Return(Var Local(strlit "a")))))).
Proof. vm_compute;reflexivity. Qed.
Definition YlKD:=strlit "decode_account_from_leaf".
Lemma leaf_table:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YbW1,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma decode_table:FLOOKUP Yi YlKD=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma three_words(v:panSem.v 64):shape_of v=Comb[One;One;One] ->exists a b c,v=panSem.RStruct[ValWord a;ValWord b;ValWord c].
Proof.
intro H;destruct v as[w|fs|nm fs];try discriminate H.
cbn[shape_of]in H.
destruct fs as[|x fs];[discriminate H|].
destruct fs as[|y fs];[discriminate H|].
destruct fs as[|z fs];[discriminate H|].
destruct fs as[|z2 fs];[|discriminate H].
cbn[List.map]in H.
assert(X:shape_of x=One/\shape_of y=One/\shape_of z=One)by(injection H as A B C;auto).
destruct X as(X&Y&Z).
destruct x as[[xw]| |],y as[[yw]| |],z as[[zw]| |];try discriminate X;try discriminate Y;try discriminate Z.
exists xw,yw,zw;reflexivity.
Qed.
Lemma YlKE {F}(m t:state 64 F)present ptr len:FLOOKUP(locals m)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len]) ->evaluate(no_leaf,m)=(None,t) ->t=m/\present<>n2w 0.
Proof.
intros L E;unfold no_leaf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
assert(G:eval m(Cmp asm.Equal(field_of 0)(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold field_of;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. }
rewrite G in E;cbn[ValWord]in E.
destruct(bool_decide(present=n2w 0))eqn:P.
- assert(X:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(apply Bool.negb_true_iff,Bool.not_true_iff_false;intro B;pose proof(f_equal w2n(proj1(bool_decide_spec _)B))as Bad;vm_compute in Bad;discriminate Bad).
rewrite X in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)in E;discriminate E.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|intro B;pose proof(proj2(bool_decide_spec _)B)as Q;rewrite Q in P;discriminate P].
Qed.
Theorem YlKF {F}(e c0:state 64 F)c x args b ls rt lo hi n:mapped e ->YgGl e lo hi ->YaJ n(globals e) ->hi<=n ->lreach YD8 e c x ->YJ c YlKD args ->QJ.entry_call x YlKD args b ls rt ->YZ(set_locals ls(dec_clock x)) ->YlHU(set_locals ls(dec_clock x)).
Proof.
intros M Span(hp&Hp&Grow&Lim)Hi L Here En Ar.
rewrite optional_parts in L.
destruct(YmD _ _ _ _ _ _ _ _ L)as[(-> &_)|(lb&ll&lt&leaf&z&Enter&Run&Sh&Rest)];[destruct Here as(Bad&_);discriminate Bad|].
assert(Lb:lb=YbW1).
{ destruct Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk;unfold lookup_code in Lk;rewrite leaf_table in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- _ _;reflexivity|discriminate Lk]. }
subst lb;destruct(three_words leaf Sh)as(present&ptr&len& ->).
set(m:=set_var(strlit "leaf")_ _)in Rest.
pose proof(YI _ _ _ _ Run M)as Mz.
destruct(QdDo.Yza _ _ _ _ _ _ _ Rest Here eq_refl)as(t&Skip1&Rest1).
assert(Lf:FLOOKUP(locals m)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlKE m t present ptr len Lf Skip1)as(-> &Present).
destruct(Span(set_locals ll(dec_clock e))z present ptr len eq_refl Run Present)as(_&Fit).
pose proof(YbW7 _ _ hp _(proj1 M:code(set_locals ll(dec_clock e))=Yi)Hp Run)as Hz.
destruct(YmD _ _ _ _ _ _ _ _ Rest1)as[(-> &_)|(ab&al&at0&cell&w&Enter2&Alloc&_&Rest2)];[destruct Here as(Bad&_);discriminate Bad|].
destruct(Yo1 m _ _ _ _ _ _ _ _[ValWord(n2w 56)](proj1 Mz)Yey Enter2 eq_refl)as(-> & ->).
assert(N56:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 56)]))(dec_clock m))(strlit "n")(n2w 56)).
{ unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Alloc with evaluate(_,?y)=_=>set(ae:=y)in*end.
destruct(Yd8 ae w _ _(proj1 Mz)N56 Alloc)as(q&Q&Space&Top& -> &_&Gw).
assert(q=hp)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord q))in Q;rewrite Hz in Q;injection Q as<-;reflexivity);subst q.
set(m2:=set_var(strlit "a")_ _)in Rest2.
assert(X:x=m2/\args=decode_args).
{ destruct(QdDo.lreach_seq _ _ _ _ _ _ _ Rest2 Here)as[A|(r&_&A)].
- destruct(YGb _ _ _ _ _ _ A)as(-> & ->);destruct Here as(_& <-);split;reflexivity.
- exfalso;pose proof(QdDo.Y5N _ _ _ _ _ _ A Here)as Bad;vm_compute in Bad;discriminate Bad. }
destruct X as(-> & ->).
pose proof(YI _ _ _ _ Alloc Mz)as Mw.
assert(Args:extra.OPT_MMAP(eval m2)decode_args=Some[ValWord ptr;ValWord len;ValWord hp]).
{ assert(A1:FLOOKUP(locals m2)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len])).
{ unfold m2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lf. }
assert(A2:FLOOKUP(locals m2)(strlit "a")=Some(ValWord hp))by(unfold m2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold decode_args,field_of;cbn[extra.OPT_MMAP eval];rewrite A1,A2;reflexivity. }
destruct(Yo1 m2 _ _ _ _ _ _ _ _ _(proj1 Mw)decode_table En Args)as(_& ->).
destruct Ar as(h1&fp&sp&Ap&Oa).
exists h1,fp,sp,ptr,len;split;[exact Ap|split;[exact Oa|split;[|split]]].
- unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (strlit "acct_out",ValWord hp))(strlit "p")=Some(ValWord ptr));rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (strlit "acct_out",ValWord hp))(strlit "n")=Some(ValWord len));rewrite !FLOOKUP_UPDATE;reflexivity.
- pose proof(proj1 Ap)as H1;change(FLOOKUP(globals w)(strlit "heap_ptr")=Some(ValWord h1))in H1.
rewrite Gw,FLOOKUP_UPDATE in H1;destruct(decide _)in H1;[|contradiction];injection H1 as<-;specialize(Space Lim);lia.
Qed.
End QdcV.
Module QdcW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Lia.
Import QG QY Qaw Qah Qaf QJ QT QaI Qai Qb6 Qcy QN QQ Qb8.
Import QBO.
Import QdF0 QdFz QdG0.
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
Import QG Qgr Qay QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem Qar.
Import Qcl Qcn Qfl QcR Qj2 Qyl QaP QbM QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG.
Import words.
Import QG QaiF Qag QQ Qaf QJ QN QT Qby QaH Qai QY QaW QgW QaX Qac Qah QaT Qaw Qan QhI QaI Qar QbY Qb8 Qab Qat QfS Qa9 QbX QtT QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Qas Qt5.
Import SiteTracker Qann.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI Qdb QgM QzZ Qww.
Import QUk Qc1 QgV.
Import ffi.
Import Qwt QcB Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas Qav QbR Qat Qby Qai QN QT QJ Qag QG QQ QY QaX Qac Qah QaT Qaw Qan Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QaI QNI QYN Qb1F QQ QaH Qgk Qac QJ Qab Qaj QfF QY QN Qby.
Import Base.
Import Qaw Qas Qan QaM Qgk Qaf QbR QfF Qat Qay Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QaS QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qdb Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import Qaj.
Import QgM.
Import ProtectedGlobal.
Import QaM Qan QcB Qah Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf Qav QG2 QaW QHj QG Qb8 Qbd QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qar Qcc Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import Qcc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QaS QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qcy Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qan.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qaf Qa3 Qay QaP Qab.
Import Qap FrameIterationWork Qaj.
Import QY QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc QaS.
Import RunInvCont.
Import Qdc QLM QhA QH5 QaI Qc1 QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA Qbd QFD QdO QEC QMa QaM QgW QhI QbY Qb8 Qa9 QnM QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qcc QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR Qdb QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import QcB Qan Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qar Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD QaW Qav.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l QbRy Qac Qah Qag.
Import QPP QQh Qow Quj QbX QCu Qaj.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb Qaf QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng Qpd Qgs QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qar Qcc QY QmW Qkh Qab Qac QfW Qfp Ql5 Qan Qa2 QmB Qbp Qay QaP Qjv QbR Qbd QaW Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qb6 Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q4Z Q7Y.
Import QcII Qh5.
Import Qcpy Qq5.
Import Qcpk.
Import QeN Qef Qaj QaM Qdc ProtectedGlobal QgW QaX QhI Qar Qb8 QfS Qbe QlT QCf QlO Qdb QiF Qnj Qha QgV Qkb QiP.
Import QaW Qah Qaw.
Import Qc1.
Import QXL QX6.
Import QYm.
Import QYB QYO Qac QaI QdO Qab QaQ QT Qag Qan QQ Qaf QJ QN QED Qat QiN Qas QG QY QbR Qai QaT Qav QaS QnM Qbd Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r QSB QbY QXq QPz QcqK Qsj.
Import QQb QcqP QG QJ QN QT QQ Qac QY Qaw Qah Qaf Qai QaI QbY Qav Qh5.
Import QY9 QcqI Qaj QaX.
Import QaZc QaYF.
Import QQb.
Import QgW Qbd QaW.
Import Qa9.
Import QcK QaQ Qah QED Qav QY QcB Qdc Qlc QdO Qqh QlY QJ QaI Qab QQ QG QN QT Qaf Qac QaS QaT QcvS QcvU Qctd Qat QdE8 Q4Z Qr5 QcqK QPz QcqJ QcJ QdEE QcvM QdDs QdDt QdDu.
Import Qh5 Qb8 QeN Qan Qc1 QnM ProtectedGlobal.
Import SiteTracker Qq2 QXq.
Import Qyj Qsj QdDo QdEF Qar Qcc Qai Qaw QaM QrM Qao4 Qao2 Qao3 Qao7 QdE7 QdEB QdEC QdEG QdEH Qag QdEe QdF0 QdEy QdFw.
Import Qj2 QdBz Qaqw Qat QaS Qap2 Qaqq Qaog QdG0 QdZO QdIc Qys QcR Qcn Qcl Qyj Qq2 QdbI.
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
Import QpG Qdl Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qan FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import Qa3 Qcc QmW Qkh QfW Qfp Ql5 Qan Qa2 QmB Qbp QaP Qjv QbR Qbd QaW QgZ.
Import QT Qag Qil QiK QnN QmD Qn2 QbF QaH Qac Qay QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX Qb6 QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QcR Qcy Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qqv Qll QrK QrJ QrB QrO QuQ QrQ Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI Qa3 Qcc QmW Qkh QfW Qfp Ql5 Qan Qa2 QmB Qbp QaP Qjv QbR Qbd QaW QgZ QT Qag Qil QiK QnN QmD Qn2 QbF QaH Qac Qay QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX Qb6 QsG QeW Qmz QcK QkQ Qcl Qcn QcR Qcy.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar QkF Qat Qux QiM QtI QuF Qkm QuX.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Parameters SourceSemantics.
Import Qan Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdcS QdcR QJe Qag QbR Qcs5.
Import ListNotations.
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
Import Qag Qab QQ QT QN QaS Qe0 QaVX QbTr QJf Qar Qoj QAM QuF Qmz Qzy QdbB.
Import QaOL QalV QdIc QdSn Qcc QnM QaXC QaXB QbTt Qdb Qaj QdcR QdcT QdZH QdZI Qdb3 QdbB QdcU QdcV QcK QSs Qzy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation cacheb:=(Yh guestFn_cache_get_root).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition decode_mark(p:prog 64):=match p with Dec a _ _(Dec b _ _ _)=>bool_decide(a=strlit "it")&&bool_decide(b=strlit "e")&&QdDo.mentions(strlit "memzero")p|_=>false end.
Definition YlKG:list funname:=Eval vm_compute in Nat.iter 24 more_users[YlKD].
Definition Y7p f:=negb(in_list YlKG f).
Definition YlKH:list funname:=Eval vm_compute in List.filter Y7p(List.map fst(functions guestAst)).
Definition three:=List.map strlit["cache_get_root";"ws_storage_root_of";"ws_get_account_optional"].
Example mark_closed:forallb(YaD decode_mark Y7p)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_scopes:decode_mark leaf_body=true/\excludes_site decode_mark(fun f=>in_list three f||Y7p f)replay=true/\ excludes_site decode_mark(fun f=>in_list[strlit "ws_storage_root_of"]f||Y7p f)cacheb=true/\ excludes_site decode_mark(fun f=>in_list[strlit "ws_get_account_optional"]f||Y7p f)rootb=true/\ excludes_site decode_mark(fun f=>in_list[YlKD]f||Y7p f)YD8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_once:forallb(YaD(fun p=>Yj2 p leaf_body)(Qoj.in_list YlKH))(functions guestAst)=true/\ forallb(excludes_site(fun p=>Yj2 p leaf_body)(Qoj.in_list YlKH))(YBP leaf_body)=true/\forallb(Qoj.in_list YlKH)(ep_callees leaf_body)=true/\Yj2 leaf_body leaf_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Itself.
Local Opaque leaf_body functions YlKH Yj2 excludes_site YaD ep_callees YBP.
Lemma YlKI {F}(y u:state 64 F):code y=Yi ->reached leaf_body y leaf_body u ->u=y.
Proof.
intros C At;destruct decode_once as(O1&O2&O3&O4).
pose proof(YmM YlKH leaf_body y leaf_body u O1 O2 O3 C At O4)as X;exact(proj2 X).
Qed.
End Itself.
Theorem decoder_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start leaf_body u ->YZ u.
Proof.
intros M B U P Site.
refine(Yld decode_mark start u leaf_body 0 _ _ eq_refl eq_refl _ _ _ M B U P(proj1 mark_scopes)Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma one_name x f:in_list[x]f=true ->f=x.
Proof. unfold in_list;cbn[existsb];rewrite Bool.orb_false_r;intro H;symmetry;exact(proj1(bool_decide_spec _)H). Qed.
Lemma table_body {F}(x:state 64 F)f args b ls rt ps b0 r0:code x=Yi ->FLOOKUP Yi f=Some(ps,(b0,r0)) ->QJ.entry_call x f args b ls rt ->b=b0.
Proof. intros C D(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
  Lemma YlKJ F:@Y58 F(strlit "htab_has").
Proof.
assert(A0:@read_env F(fun _=>false))by(intros f H;discriminate H).
assert(A1:@Y58 F(strlit "memeq"))by(eapply Ya8h;[vm_compute;reflexivity|exact A0|vm_compute;reflexivity]).
assert(A2:@Y58 F(strlit "htab_find_leaf")).
{ intros vs p ls sh Lk x y r C E.
assert(D:exists ps r0,FLOOKUP Yi(strlit "htab_find_leaf")=Some(ps,(Yh guestFn_htab_find_leaf,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);unfold lookup_code in Lk;rewrite D in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- _ _|discriminate Lk].
pose proof(QsX.Yzz x y r C E)as Q;exact(f_equal Yx Q). }
refine(Ya8h(in_list[strlit "memeq";strlit "htab_find_leaf"])_ _ _ _ _ _ _);[vm_compute;reflexivity| |vm_compute;reflexivity].
intros f H;unfold in_list in H;cbn[existsb]in H;apply Bool.orb_true_iff in H as[H|H];[apply(proj1(bool_decide_spec _))in H;subst f;exact A1|].
rewrite Bool.orb_false_r in H;apply(proj1(bool_decide_spec _))in H;subst f;exact A2.
Qed.
  Lemma YlKK:List.forallb(fun k=>keeps_key k past_start replay)YiO=true/\YfA Yeg YcW2 YcW3 YaM=false.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YlKL {F}p(s u:state 64 F)q:List.forallb(fun k=>keeps_key k past_start p)YiO=true ->code s=Yi ->reached p s q u ->forall k,List.In k YiO ->FLOOKUP(globals u)k=FLOOKUP(globals s)k.
Proof. intros Ok C At k I;exact(proj2(Yaf k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)Ok k I)At)). Qed.
Theorem YlKM input ctxt s0 k(en:S)ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start replay en ->Ya1 start ws ->Yb5 en YcZ YcY YG/\w2n YG<=w2n ws/\ exists nib,FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n nib+64<=w2n ws.
Proof.
intros D start Re(Fr&_&_&nib&Nb&Nw).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(Yds6 start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Yds2 e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&_&Prefix0&End0).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Rb.
assert(L:reached YaM b site caller)by exact(Y8 _ _ _ _(ProofBatch0064.Qan0.lreach_compose _ _ _ _ _ _(YAH _ _ _ _ _ Prefix0)End0)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ L Here Enter)as Ren;rewrite<-Een in Ren.
destruct index_row_after_init_checks as(Closed&Init&_).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init(proj2 YlKK)Rb)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YlKL _ _ _ _(proj2 dispatch_pins)(YN _ _(proj1 M)_ _ Visit)(reached_trans _ _ _ _ _ _ From Ren))as Keys.
pose proof(YjHW start st M Base Visit)as(Ka&Kb&Kr).
split;[split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]]|split;[exact Fr|]].
exists nib;split;[rewrite Keys by(right;left;reflexivity);exact(eq_trans(Y3s input ctxt s0 k st D Visit)Nb)|exact Nw].
Qed.
Section Inside.
Variables start en:S.
Variables ws bs nib:word 64.
Variables lo hi:N.
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Re:reached QG.entry_call start replay en.
Hypothesis Forest:YHj en ws bs lo hi.
Hypothesis Low:hi<=w2n ws.
Hypothesis Room:w2n ws<=w2n bs.
Hypothesis Sponge:Yb5 en YcZ YcY YG.
Hypothesis Older:w2n YG<=w2n ws.
Hypothesis Nib:FLOOKUP(globals en)YaF=Some(ValWord nib).
Hypothesis NibLow:w2n nib+64<=w2n ws.
Definition intact(t:S):Prop:=YaJ(w2n bs)(globals t) /\(forall k,List.In k YiO ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) /\ forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory en a.
Lemma intact_same(s t:S):Yx t=Yx s ->intact s ->intact t.
Proof.
intros E(A&B&C);pose proof(f_equal fst E:memory t=memory s)as Em;pose proof(f_equal snd E:globals t=globals s)as Eg.
unfold intact;rewrite Em,Eg;auto.
Qed.
Lemma YlKN(t:S):mapped t ->intact t ->YgGl t lo hi.
Proof.
intros Mt(A&Keys&Keep);pose proof A as(hp&Hp&Grow&Lim).
refine(YgGt t hp ws nib lo hi Mt Hp Lim _(Forest t A(Keys(strlit "ws")(or_introl eq_refl))Keep)Older _ NibLow).
- destruct Sponge as(Ka&Kb&Kr);split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]].
- exact(eq_trans(Keys YaF(or_intror(or_introl eq_refl)))Nib).
Qed.
Lemma ready_optional(e u:S):reached replay en YD8 e ->intact e ->reached YD8 e leaf_body u ->YlHU u.
Proof.
intros Ae I At;pose proof(reached_trans _ _ _ _ _ _ Re Ae)as Se;pose proof(path_mapped _ _ _ _ M Se)as Me.
destruct mark_scopes as(Mk&_&_&_&Ok).
destruct(Yh9 decode_mark(in_list[YlKD])Y7p mark_closed YD8 e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ L))as Mx.
pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)decode_table En)as ->.
pose proof(YlKI(set_locals ls(dec_clock x))u(proj1 Mx)In)as ->.
refine(YlKF e e c x args leaf_body ls rt lo hi(w2n bs)Me(YlKN e Me I)(proj1 I)_ L Here En _);[lia|].
exact(decoder_arenas start _ M Base U P(reached_trans _ _ _ _ _ _ Se At)).
Qed.
Lemma ready_root(e u:S):reached replay en rootb e ->intact e ->reached rootb e leaf_body u ->YlHU u.
Proof.
intros Ae I At;pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Re Ae))as Me.
destruct mark_scopes as(Mk&_&_&Ok&_).
destruct(Yh9 decode_mark(in_list[strlit "ws_get_account_optional"])Y7p mark_closed rootb e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ L))as Mx.
assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_get_account_optional")=Some(ps,(YD8,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ae(Y8 _ _ _ _ L))Here En)as Ao.
assert(X:x=e).
{ assert(Sh:exists ds sh ar tl,rootb=DecCall ds sh(strlit "ws_get_account_optional")ar tl/\QdDo.mentions(strlit "ws_get_account_optional")tl=false)by(do 4 eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(ds&sh&ar&tl&Sh&No);rewrite Sh in L.
destruct(YmD _ _ _ _ _ _ _ _ L)as[(_&E)|(b1&l1&r1&v1&z1&_&_&_&Rest)];[exact E|exfalso].
rewrite(QdDo.Y5N _ _ _ _ _ _ Rest Here)in No;discriminate No. }
subst x;exact(ready_optional _ u Ao(intact_same e _ eq_refl I)In).
Qed.
Lemma ready_cache(e u:S):reached replay en cacheb e ->intact e ->reached cacheb e leaf_body u ->YlHU u.
Proof.
intros Ae I At;pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Re Ae))as Me.
destruct mark_scopes as(Mk&_&Ok&_&_).
destruct(Yh9 decode_mark(in_list[strlit "ws_storage_root_of"])Y7p mark_closed cacheb e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ L))as Mx.
assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(rootb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ae(Y8 _ _ _ _ L))Here En)as Ao.
assert(X:Yx x=Yx e).
{ assert(Sh:exists d1 s1 a1 g d2 s2 a2 tl,cacheb=DecCall d1 s1(strlit "htab_has")a1(Seq g(DecCall d2 s2(strlit "ws_storage_root_of")a2 tl)) /\YmY(fun _=>false)g=true/\ QdDo.mentions(strlit "ws_storage_root_of")g=false/\QdDo.mentions(strlit "ws_storage_root_of")tl=false)by(do 8 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]).
destruct Sh as(d1&s1&a1&g&d2&s2&a2&tl&Sh&Rg&N1&N2);rewrite Sh in L.
destruct(YmD _ _ _ _ _ _ _ _ L)as[(-> &_)|(b1&l1&r1&v1&z&Enter&Run&_&Rest)];[destruct Here as(Bad&_);discriminate Bad|].
assert(Kz:Yx z=Yx e).
{ destruct Enter as(vs&_&Lk&_);rewrite(proj1 Me)in Lk;exact(YlKJ _ vs b1 l1 r1 Lk(set_locals l1(dec_clock e))z _(proj1 Me)Run). }
destruct(QdDo.Yza _ _ _ _ _ _ _ Rest Here N1)as(t&Guard&Rest1).
pose proof(YI _ _ _ _ Run Me)as Mz.
assert(Kt:Yx t=Yx z).
{ refine(YgH(fun _=>false)_ g Rg(set_var d1 v1(set_locals(locals e)z))t _(proj1 Mz)Guard);intros f H;discriminate H. }
destruct(YmD _ _ _ _ _ _ _ _ Rest1)as[(_& ->)|(b2&l2&r2&v2&z2&_&_&_&Rest2)];[congruence|exfalso].
rewrite(QdDo.Y5N _ _ _ _ _ _ Rest2 Here)in N2;discriminate N2. }
exact(ready_root _ u Ao(intact_same e _ X I)In).
Qed.
Variable upper:word 64.
Variable floor:N.
Hypothesis Floor:floor<=w2n ws.
Hypothesis Above:w2n bs+80<=w2n upper.
Hypothesis Quiet:YkLu en upper floor.
Theorem ready_replay(u:S):reached replay en leaf_body u ->YlHU u.
Proof.
intros At;pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct mark_scopes as(Mk&Ok&_).
destruct(Yh9 decode_mark(in_list three)Y7p mark_closed replay en _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ L))as Mx.
assert(Out:in_list three f=true ->c<>replay/\c<>YCu).
{ intro T;assert(H1:exists d1 s1 g1 a1 t1,replay=DecCall d1 s1 g1 a1 t1/\in_list three g1=false)by(do 5 eexists;split;[reflexivity|vm_compute;reflexivity]).
assert(H2:exists d1 s1 g1 a1 t1,YCu=DecCall d1 s1 g1 a1 t1/\in_list three g1=false)by(do 5 eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct H1 as(d1&s1&g1&a1&t1&H1&F1),H2 as(d2&s2&g2&a2&t2&H2&F2).
split;intros ->;[rewrite H1 in Here|rewrite H2 in Here];destruct Here as(Bad&_);congruence. }
destruct(Out N0)as(Q1&Q2).
assert(I:intact(set_locals ls(dec_clock x))).
{ destruct(Quiet c x Q1 Q2 L)as((hx&Hx&Gx&Lx) &Keep).
apply(intact_same x);[reflexivity|].
split;[exists hx;split;[exact Hx|lia]|split].
- exact(YlKL _ _ _ _(proj1 YlKK)(proj1 Me)(Y8 _ _ _ _ L)).
- intros a A B;apply Keep;lia. }
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En)as Ae.
assert(Find:forall g d r0 ps,f=g ->FLOOKUP Yi g=Some(ps,(d,r0)) ->b=d)by(intros g d r0 ps ->D;exact(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)).
unfold in_list,three in N0;cbn[existsb List.map]in N0.
apply Bool.orb_true_iff in N0 as[N0|N0];[|apply Bool.orb_true_iff in N0 as[N0|N0];[|rewrite Bool.orb_false_r in N0]];apply(proj1(bool_decide_spec _))in N0;symmetry in N0.
- assert(D:exists ps r0,FLOOKUP Yi(strlit "cache_get_root")=Some(ps,(cacheb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(ready_cache _ u Ae I In).
- assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(rootb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(ready_root _ u Ae I In).
- assert(D:exists ps r0,FLOOKUP Yi(strlit "ws_get_account_optional")=Some(ps,(YD8,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(ready_optional _ u Ae I In).
Qed.
End Inside.
  Theorem YlKO:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en u,reached QG.entry_call start replay en ->reached replay en leaf_body u ->YlHU u).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn YlKC))).
intros input ctxt s0 k(D& (M&Sites&_) &Entry)start en u Re At.
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Sites))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Alive:1<=clock en).
{ destruct mark_scopes as(Mk&Ok&_).
destruct(Yh9 decode_mark(in_list three)Y7p mark_closed replay en _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&_&L&_& (vs&_&_&T) &_).
pose proof(Yas _ _ _ _(Y8 _ _ _ _ L));lia. }
destruct(Entry en Re Alive)as(ws&bs&upper&hi0&Placed&Ws&Bs&Works&Hi0&Above&_&Backed&Quiet).
destruct(YlKM input ctxt s0 k en ws D Re Works)as(Sponge&Older&nib&Nib&NibLow).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&child&_&_&_&Cell&Extent&Fr&Sep&Live&InputEnd).
pose proof(YcoQ en ws bs bound kinds live child lo hi Bs Backed Ws Cell Extent Fr Sep Live InputEnd)as(_&_&Pro&_).
exact(ready_replay start en ws bs nib lo hi M Base U P Re Pro InputEnd ltac:(lia)Sponge Older Nib NibLow upper hi0 Hi0 Above Quiet u At).
Qed.
End QdcW.
Module QdcX.
Import Qlp.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QQ QaH Qb7 Qai Qb4 QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QaR QN QG Qa2 Qaz Qcp.
Import QpX Qn4 QcJ QfI Qik Qn8 Qah QgZ QeD Qbp QT QaE Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QjX QaX QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs Qik QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qiq Qkh QfW Qfp Ql5 QfY Qa2 Qb4 Qbp Qb7 QaP Qjv Qbd Qlh QaW QgZ.
Import QT Qag Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna Qaf QJ Qab Qng Qaw Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qjo Qqg QeD.
Import panSem.
Import QtX Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QuX QpQ QcvK Qd7J Qek QaR QcG Qau.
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
Import SourceSemantics.
Import alignment.
Import QeA Qag Qaw QaW Qah Qlh QaE Qcd Qbd QQ Qdf Qaf QJ QN QG Qaz Qbz.
  Definition Y9c(owns:word 64->N->Prop)(bs b:word 64)(len:N):Prop:=owns b len \/(88<=w2n b/\24<=len/\w2n b+len<=w2n bs+80).
Lemma YlKP {F}(s:state 64 F)bs tx msg fence first owns:owns(n2w 88:word 64)(w2n bs+80-88) ->Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first(Y9c owns bs).
Proof.
intros Area(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|(Lo0&Wd&Hi)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(Away _ _ c k Area Piece)as Gap.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Gap;destruct Gap;[left;lia|right;lia].
- intros b len[O|(Lo0&Wd&Hi)];[exact(Bounds b len O)|pose proof(Bounds _ _ Area)as(_&_&End);change(w2n(n2w 88:word 64))with 88 in End;lia].
Qed.
Lemma YlKQ k owns bs key:Ycg k owns key ->Ycg k(Y9c owns bs)key.
Proof. intros(Fit&Own);split;[exact Fit|intros a Q;destruct(Own a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. Qed.
Example driver_after_init_checked:YfA Yeg YeWq YeWp driver=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YlKR input ctxt s0 k(s:state 64 HostMemory.HostMemory)bs log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n(YE bs)+64<=w2n log.
Proof.
intros D start Site Bs Jn.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&_).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init driver_after_init_checked Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Visit)as(buf&log0&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct journal_globals_fixed as[J0 _];destruct J0 as[Stable All].
rewrite(proj2(Yaf _ _ All _ _ _ _ Cs Stable From)),J in Jn;injection Jn as<-;exact Pre.
Qed.
Theorem YlKS input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbI start c ->Ypb start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~Yl3 s ->Yrj s c ->exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ forall W:word 64->N->Prop,(forall b len,W b len ->Yc1 start b/\88<=w2n b/\24<=len/\w2n b+len<=w2n bs) ->Yga W s ->forall x,Qbp.driver_prefix s x ->Yam Yap x=true ->c<clock x ->forall b len a,W b len ->YD b len a ->memory x a=memory s a.
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
pose proof H10 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
exists bs;split;[exact Bs|];intros W Reg ClearW.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply H6;left;left;right;right;right;right;right;auto).
assert(KeyBo:w2n(YE bs)+64<=w2n log+QaE.YP).
{ pose proof(proj1(H9 _(Qb7.Yaxn s)))as Jn;change(FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))in Jn.
pose proof(YlKR input ctxt s0 k s bs log D At Bs Jn);lia. }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
destruct Init as((Heap&Links) &Placed).
pose proof(YXc s c(fun s:state 64 HostMemory.HostMemory=>(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first(Y9c owns bs)packet(w2n stop-w2n packet) /\Yav s) /\Ycs s)Meter)as Fuel.
refine(YjlW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Y9c owns bs)sel W input ctxt s0 k s c D U P Seeds Code At H1 H2 H3 H4 H5 _ H7 H8 H9(YlKP s bs tx msg fence first owns Area H10)_ H12 H13 H14 H15(or_introl H16)H17 _ H19 Fuel Nib Under _ _ Cover ClearSel _ Sizes KeyBo _ ClearW).
- intros x len M;left;exact(H6 x len M).
- intros key K;exact(YlKQ 20 owns bs key(H11 key K)).
- intros ev Ev;destruct(H18 ev Ev)as(cu&ta&A1&A2&A3&A4);exists cu,ta;exact(conj A1(conj A2(conj A3(YlKQ 20 owns bs ta A4)))).
- intros b len M;left;exact(SubR b len M).
- exact(conj(conj(conj(YlKP s bs tx msg fence first owns Area(proj1 Heap))(proj2 Heap))Links)Placed).
- intros p len M;left;exact(Incl p len M).
- intros b len M;destruct(Reg b len M)as(R1&R2&R3&R4);split;[right;repeat split;[exact R2|exact R3|lia]|split;[exact R3|right;exact(conj R1 R4)]].
Qed.
End QdcX.
Module QdcY.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa QN QT Qa7 QaZ Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab Q6C QFG Qdr QiP Qaa QZ QaEZ QaEa Qbe QaQ QaEc.
  Definition YlKT(order:word 64)(cap:N):N:=w2n order+(cap+1)*8.
Lemma YlKU {F}(s t:state 64 F)tab keys nodes order cap rows(top:word 64):YKJ s tab keys nodes order cap rows ->YlKT order cap<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YKJ t tab keys nodes order cap rows.
Proof.
unfold YlKT;intros Index Top Dom Endian Keep.
set(u:=set_memory(fun a=>if w2n a+8<=?w2n top then memory t a else memory s a)s).
assert(Low:forall a,w2n a+8<=w2n top ->memory u a=memory t a).
{ intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory t a).
rewrite(proj2(N.leb_le _ _)La);reflexivity. }
assert(Iu:YKJ u tab keys nodes order cap rows).
{ apply(Ybni s u tab keys nodes order cap rows Index eq_refl eq_refl).
intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory s a).
destruct(N.leb_spec(w2n a+8)(w2n top));[apply Keep;assumption|reflexivity]. }
assert(U1:memaddrs t=memaddrs u)by exact Dom;assert(U2:be t=be u)by exact Endian.
clearbody u.
assert(Du:memaddrs t=memaddrs u/\be t=be u ->YKJ t tab keys nodes order cap rows).
{ intros(Dom' &En');destruct Iu as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
pose proof(proj1(proj2(proj1 Lay)))as K1;pose proof(proj1(proj2(proj2(proj1 Lay))))as K2.
assert(Header:forall off,off<88 ->Yl t tab off=Yl u tab off).
{ intros off O;unfold Yl;symmetry;apply Low;rewrite Yq by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold YeB;rewrite Header by lia;exact Empty|].
apply(Ybcx u t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom';exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(Ybna u t tab keys nodes order 32 32 cap pos next top 18446744073709551616 Ready);[left;unfold YbZq;lia| |exact Dom'|exact En'].
intros a[Good|Bad];[symmetry;apply Low;exact Good|exfalso;pose proof(w2n_lt a)as B;change(w2n a<18446744073709551616)in B;lia]. }
apply Du;split;assumption.
Qed.
End QdcY.
Module QdcZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QxB Qa0N Qa0K QU QA8 Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qqb QU QT QN.
Import QaO QaC QA8 QQ Qa0O Qa0N QxB Qa0F Qdb Qaj Qbn Qao Qay QbM Qa8 Qa0K.
Import QtK Qa0H Qa0P Qa0Q Qa0R QeL Qlw QbT.
Import list.
Import Qds Qg3 QrN Q8A.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition walk_rank base limit pos(ends:list(word 64)):=47+484*YiW(w2n base) (YkF base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Yq2 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YoB pos ->YkF base pos<x ->x<=limit ->1+YiW(w2n base)x limit<=YiW(w2n base) (YkF base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNs base(pos-base)%w B)as S0;fold(YkF base pos)in S0.
pose proof(YkNr(w2n base) (YkF base pos) (YkF base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n base)x limit(YkF base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya75,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya77 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Yq2;subst t.
assert(Hfloor:Ya78 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->evaluate(Y9G,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3u _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Yq2;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Yq2 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YQG h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YAo(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8a,s)=(None,t) ->exists pos' finish' top' floor' ends',Yq2 t base limit pos' finish' top' floor' ends' /\ YkF base pos<YkF base pos' /\ YkF base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5e _ _ _ _ _ _ _ stack)as U.
destruct(Ya5g _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5d _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8a)in E;cbn[Ya8a evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y4T,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMR _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YAo in fit;split;[lia|split;lia]].
unfold Yq2,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y4T,s)=(None,t))in E.
destruct(Ya8Z s t base limit pos finish top floor ends _ _ M ltac:(unfold Yq2;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YAo in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YoB p.
Proof.
intros M L ->E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
destruct(Yaz YA(Yh guestFn_rlp_item_header) (set_locals(FEMPTY|++ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YoB p)M(YB4 F _)eq_refl eq_refl(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w&_&B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends:mapped s ->Yq2 s base limit pos finish top floor ends ->evaluate(Ya8p,s)=(None,t) ->exists n,n+437<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8s in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8P _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
assert(Read:YoB pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(Ya8o _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YQG h len flag) (set_locals(locals s)z))in*.
destruct(Yd3 _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8q local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(Yd3 _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8r local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Yq2 s3 base limit pos finish top floor ends).
{ unfold Yq2,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya78 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7E;[repeat split;discriminate|]);exact post.
Qed.
Import QaP.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdY2.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Yq2 s base limit pos pos top floor ends ->evaluate(snd YnS,s)=(r,t) ->r<>Some TimeOut ->source_work YA(snd YnS)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8v,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8v,YaO in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Y9G,s)=(r,t))in Run.
change(Yix 4(work_layer YA(source_work YA)Y9G s)=Some k)in W.
rewrite<-YaO in W.
destruct(Yaz YA Y9G s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Yda((fun _=>None))Y9G=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YdY(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb1 F YA(snd YnS)433 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YnS) (snd YnS),s)=(r,t) ->r<>Some TimeOut ->source_work YA(While(fst YnS) (snd YnS))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YA(fst YnS) (snd YnS) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YA(While(fst YnS) (snd YnS)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya8y in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YoB pos))as[In|Bad].
+assert(L:YkF base pos<YkF base finish).
{ assert(N:YkF base pos<>YkF base finish).
{ unfold YkF;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5e _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8u(snd YnS)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Yq2(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8v,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+484*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb1 F YA(snd YnS)433 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybq s(Yh guestFn__rlp_validate_items_body) (walk_cost 433(YiW(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9P in E,W.
unfold walk_cost;set(size:=YiW(w2n p0)0(w2n len0)).
replace(17+(47+484*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+484*size))))))by(change(2+(2+(4+(2+(7+(47+484*size)))))=17+(47+484*size));lia).
eapply Ypt;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Ypt _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YB5 _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YkF base(base+len)%w).
assert(off:YkF base base=0)by(unfold YkF;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Yq2,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaO in Work;cbn[work_layer]in Work.
set(loop:=While(fst YnS) (snd YnS))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+484*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,YkF;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaO in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(47+484*size)) ||change(1+(q+2)<=7+(47+484*size));nia.
Qed.
End QdcZ.
Module Qdca.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
Import Qk7 QxB Qo4 QnS Qbx Qa8 Qlw QrN QdIx Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz QdcZ QdY4.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybq:=(@QbT.Ybq F).
Definition validate_steps size:N:=144+484*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybq s(Yh guestFn_rlp_validate_items) (validate_steps(YiW(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YiW(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybq _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybq s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YA(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YA c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YdY(YaI Y39)Y8B(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGO p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YdY(YaI Y39)Y8B(YaKf(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YdY(YaI Y39)Y8B _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YA in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhsp.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=484.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YiW(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YoB p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*YiW(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YAo _ ?h ?b,In:YoB _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlAi p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YAo _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YoB _,Fit:YAo _ ?h ?b|- _=>pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(YUZ(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=504.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YiW(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=YiW(w2n p)0(w2n len) ->k<=count_steps(YiW(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=YiW(w2n p)0(w2n o) /\a<=20+count_rate*YiW(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YoB(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YiW(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ YiW(w2n p)0(w2n o)+1<=YiW(w2n p)0(w2n o+w2n t) /\ YiW(w2n p)0(w2n o)+YiW(w2n(p+o)%w)0(w2n t)<=YiW(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Yi8 len);pose proof(Yi8 p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNs p o B);pose proof(Y6E p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNr(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhwD c(n2w 1))as S1;rewrite Y1J in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye2(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YUZ(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YoB _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YUZ(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Y6E p o(w2n(len-o)%w))as R;pose proof(Yi8 p);pose proof(Yi8 len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNr(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End Qdca.
Module Qdcb.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx Qa8 QrN Q8A QdXz Qdca QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb1 F YA(Yh guestFn_rlp_list_count) (count_steps YgD).
Proof.
refine(Ypa F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YgD in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydq F(YaI decode_table).
Proof.
apply set_price;[exact(YSt 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Yda(YaI decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb1 F YA(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Yda _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YgD,item_cost,decode_cost).
End Qdcb.
Module Qdcc.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz Qdca QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=300.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps YgD+400*YgD.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps YgD+400*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End Qdcc.
Module Qdcd.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 QrN Q8A QdXz Qdca QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import Qdcc Qad QcJj.
Lemma slice_cap(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=YgD ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YhwE _ D)as[L U];unfold YgD in N.
unfold YNL,Yct in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Yhxk);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Yhxl F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Definition slices_cost:N:=1000+count_steps YgD+400*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps YgD+400*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Yhxk in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End Qdcd.
Module Qdce.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbx Qa5X Qsy Qa3I Qa5Y Qa5W Qa8 Qar QT QN QQ Qao Qf0 Q7F Qbn QJ Q7t.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpk QdXz Qdca QdY4 Q8A QrN.
Definition quick_read:=Q7t.capped_prices|+ (strlit "rlp_item",Qdcc.item_cost) |+ (strlit "rlp_list_count",count_steps YgD) |+ (strlit "rlp_list_to_slices",Qdcd.slices_cost) |+ (strlit "rlp_decode_fully",Qdcb.decode_cost).
Definition capped_prices:=List.fold_left YkO1 YkO2 quick_read.
Lemma capped_prices_sound F:@Ydq F(YaI capped_prices).
Proof.
unfold capped_prices;apply YkO4;unfold quick_read.
refine(YlX _ _ _ _ _ _ _ _(Qdcb.decode_price F)).
refine(YlX _ _ _ _ _ _ _ _(Qdcd.slices_price F)).
refine(YlX _ _ _ _ _ _ _ _(Qdcb.count_price F)).
refine(YlX _ _ _ _ _ _(Q7t.capped_prices_sound F)_(Qdcc.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Yda(YaI capped_prices) (snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Yda(YaI capped_prices) (snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat5(YaI capped_prices) (Y31(YYJ decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat5(YaI capped_prices) (Y31(YYJ decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaI YYJ Y31 decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YafX F(strlit "_decode_witness_node") (Y31(YYJ decoder_row))).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F(YYJ decoder_row) (fun s hp fp sp=>Yasx decoder_row s hp fp sp Row)). }
exact(Yaff _ _ _(capped_prices_sound F) (Yafn _ _ _(capped_prices_sound F)Node)YafW _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End Qdce.
Module Qdcf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qbx Qcg.
Import Q7t Qdce QbM.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeL with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeL)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd YhK with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=Eval vm_compute in match Yda(YaI capped_prices)other with Some k=>k|None=>0 end.
Print other_price.
Lemma other_quote:Yda(YaI capped_prices)other=Some other_price.
Proof. vm_compute;reflexivity. Qed.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End Qdcf.
Module Qdcg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 QdKg QdKf QdKh Qcg Qcz QdXv QdXy Qdcf.
Import QdXs QdYC QdYD Q7t Qdce QdYA QbM.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(res,t) ->res<>Some TimeOut ->source_work YA(snd YhK)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdXs QdYC QdYD.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=54400000000000/\ 2600000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+26)/26.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k+owed C r t<=YA witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykd8 C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=100000000000*due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Ytr z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+171)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHq _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YA witness_scan<=100000000000*QdXv.due mode u).
{ unfold QdXv.due;unfold due in Bill;destruct(mode=?1);[exact Bill|].
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeL(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlAh(dec_clock z)u j Md U Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YA witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+26))26 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(QdXv.due mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End Qdcg.
Module Qdch.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 Qk7 QrN Q8A QdXz Qdca QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qdcc.
Definition string_item:spec:=fun _ _ kx kr=> (forall k,k<=item_cost ->kx k) /\ (forall v w' k,k<=1000 ->kr v w' k) /\ (forall p n t w' k,k<=item_cost ->kr(panSem.RStruct[ValWord(n2w 1);p;n;t])w' k).
Lemma item_decl:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem string_ok F:@spec_ok F(strlit "rlp_item")string_item.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl).
intros vs w kx kr L(Fail&Short&Long).
destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end.
all:try solve[first[apply Fail|apply Long|apply Short];unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
End Qdch.
Module Qdci.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz Qdca QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qdcc Qdch QdTu Qdce.
Definition pair_piece:prog 64:=match Yh guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ q _)_))))))=>q|_=>Skip end.
Definition fee f:=match YaI capped_prices(strlit f)with Some n=>n|None=>0 end.
Definition nib:=Eval vm_compute in fee "compact_to_nibbles".
Definition leaf:=Eval vm_compute in fee "node_new_leaf".
Definition scratch:=Eval vm_compute in fee "scratch_alloc".
Print nib. Print leaf. Print scratch.
Definition charges:specs:=[(strlit "rlp_item",string_item);(strlit "mpt_fail",fails 10); (strlit "compact_to_nibbles",Ye4 nib);(strlit "node_new_leaf",Ye4 leaf);(strlit "scratch_alloc",Ye4 scratch)].
Theorem charges_ok F:@specs_ok F charges.
Proof.
apply specs_cons;[exact(string_ok F)|apply specs_cons;[exact(mpt_fail_ok F)|]].
assert(Dcompact_to_nibbles:exists ps sh,FLOOKUP Yi(strlit "compact_to_nibbles")=Some(ps,(Yh guestFn_compact_to_nibbles,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dcompact_to_nibbles as(pscompact_to_nibbles&shcompact_to_nibbles&Dcompact_to_nibbles).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dcompact_to_nibbles(capped_prices_sound F _ _ _ _ _ Dcompact_to_nibbles _));vm_compute;reflexivity|].
assert(Dnode_new_leaf:exists ps sh,FLOOKUP Yi(strlit "node_new_leaf")=Some(ps,(Yh guestFn_node_new_leaf,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dnode_new_leaf as(psnode_new_leaf&shnode_new_leaf&Dnode_new_leaf).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dnode_new_leaf(capped_prices_sound F _ _ _ _ _ Dnode_new_leaf _));vm_compute;reflexivity|].
assert(Dscratch_alloc:exists ps sh,FLOOKUP Yi(strlit "scratch_alloc")=Some(ps,(Yh guestFn_scratch_alloc,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dscratch_alloc as(psscratch_alloc&shscratch_alloc&Dscratch_alloc).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dscratch_alloc(capped_prices_sound F _ _ _ _ _ Dscratch_alloc _));vm_compute;reflexivity|].
apply specs_nil.
Qed.
Definition pair_fee:=item_cost+nib+leaf+scratch+10000.
Ltac field_case:=match goal with|-context[EL ?i ?xs]=>is_var xs;destruct(EL i xs)as[[?]|?|? ?]end.
Theorem pair_budget F:@Yb1 F YA pair_piece pair_fee.
Proof.
refine(Ypa F charges 40 _[]_(charges_ok F)_).
intros vs w L;destruct vs;[|discriminate].
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Ye4,priced|field_case].
all:unfold after,pair_fee in*;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;lia|intro Bad;vm_compute in Bad;discriminate].
Qed.
End Qdci.
Module Qdcj.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qk7 Qbx QrN Q8A QdXz Qdca QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qdcc Qdch Qdci QkT QJ Q7t Qdce.
Definition at_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some pair_fee else None|_=>None end.
Definition no_loop(_:exp 64)(_:prog 64):option N:=None.
Definition step_fee:N:=Eval vm_compute in match region_quote at_pair no_loop(YaI Qdce.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print step_fee.
Lemma step_checked:region_quote at_pair no_loop(YaI Qdce.capped_prices) (Yh guestFn__decode_step)=Some step_fee/\ marked_regions at_pair(Yh guestFn__decode_step)=[(pair_piece,pair_fee)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem step_work F:@Yb1 F YA(Yh guestFn__decode_step)step_fee.
Proof.
destruct step_checked as(Q&Mark).
intros s r t k M.
refine(Y2d at_pair no_loop(YaI Qdce.capped_prices) (fun _(_:state 64 F)=>True) (fun _=>true)_ _ _ _ _ _ Q s r t k I M).
- intros;exact I.
- intros f ps b sh n D P u v w j _;exact(Qdce.capped_prices_sound F _ _ _ _ _ D P u v w j).
- apply YS4;intros q n In;rewrite Mark in In;destruct In as[Eq|[]];injection Eq as<- <-.
intros u v w j _;exact(pair_budget F u v w j).
- vm_compute;repeat split.
Qed.
End Qdcj.
Module Qdck.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 Qbx QdKg QdKf Qcg Qcz.
Import panProps.
Import QdXs QdYC QdYD Qdcg QbM.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->YdR C(set_var key v s)q n) ->YdR C s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:YdR C s p a ->YdR C s(Seq p(panLang.Return e)) (1+(a+YA(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YA(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YA(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YA(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QsE Q7t Qdce Qdcj Qpk.
Definition pair_table:=Qdce.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Ydq F(YaI pair_table).
Proof.
unfold pair_table;refine(YlX _ _ _ _ _ _(Qdce.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Yda(YaI pair_table)(snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Yda(YaI pair_table)(snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=2600000000000.
Definition body_allowance C:=YA witness_scan+28*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=54400000000000/\ 2600000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,YdR C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- YdR _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 545 in L;nia.
- exact(fun R=>proj2(YdS witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End Qdck.
Module Qdcl.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcc Qar Qcg Qdck Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End Qdcl.
Module Qdcm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t Qdck.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import Qdcl Qcl Qcn QJ QG.
Definition from_base:N:=78970446031453.
Definition decode_base:N:=78970446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",72800000000158);(strlit "_decode_witness_node_mpt",72800000000125); (core_name,72800000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh funded_prices)).
Proof.
refine(Ya8 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Y53 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End Qdcm.
Module Qdcn.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QvJ QzQ Qzt Qwh Qzw QzP Qff Qwc Qdcm Qdck.
Definition ws_prices:=paid_table(over YkdY)funded_prices Ykda.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh ws_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkdZ funded_environment)).
intros input ctxt s0 k(E&R).
exact(Y53 witness_rate _ _ _ Ykda E _ _ R ws_checked).
Qed.
Import Qcg QeC FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJu QdIy.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over YkdY)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh hot_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkdZ ws_environment)).
intros input ctxt s0 k(E&R).
refine(Y53 witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply Ywp;[exact R|].
intros ps p sh L;rewrite QdIy.alloc_lookup in L;injection L as _<- _;apply QdJu.alloc_paid.
Qed.
Definition sstore:=Eval vm_compute in match Ybh hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ybh hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Print sstore. Print sload.
Lemma hot_prices_checked:Ybh hot_layers(strlit "op_sstore")=Some sstore/\ Ybh hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import Qhf.
Definition hot_rows:list YbJ:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
End Qdcn.
Module Qdco.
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
Import Qgr Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU QdMJ Qhc Q7h QdMN.
  Import QdaG QdaI QdaJ QmP QmY QdJd QaM Qa68 Qbl Qa6X.
Definition fee_rate:N:=67000000000000.
Definition pair_plan:=QdaJ.take_cost trial_text(YyL,Yzt) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdaJ.cost_good F trial_text(trial_text_ok F)).
split;[exact YGu|exact YG6].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YyL Yzt 400(before_mark charge_cut blue_pair) [].
Import QdbL.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbn.Yb1 F YA(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YyL Yzt 400(before_mark charge_cut blue_pair) []2329 s YGu YG6 front_ok M(knows_none F s)r t k).
Qed.
Import Qhf QdPt.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->YdR fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YGu|exact YG6]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(YU2 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(YdR fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qhf.at_seq _ _ _ _ _ _ _ _).
+exact(YU2 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End Qdco.
Module Qdcp.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3V QQ QaM.
Import extra.
Import Qa3V Qa2X QkO Qa7.
Import lemmas.
Import Qa7 QaA.
Import alignment.
Import Qr7 Qbe Qa5A Qa2i.
Import QaM QJ Qam QN.
Import Qa6l QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbM QT QN QQ QJ QSS QaM Qa2i Qa5n Qa5A QU Qa5m Qpo.
Import Qc9 Qap QmZ QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaA QaM QfQ Qa1 QJ Qpo Qc9 Qac Qa6o.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdco QdaI QdbQ QdaH QeC Qds QdbP.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,Y73 in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YMf entry(YfP(strlit "ev")64)_ v(YdQ entry _ ev 64 V)Loaded)as DM;pose proof(Yfl entry ev 64 gas V DM G)as Gas;destruct(YWQ entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YMf s(YfP(strlit "ev")112)_ v(YdQ s _ ev _ Ev)Read).
pose proof(Yfl s ev 112 msg Ev DM Msg)as M.
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Y7o _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YMf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybj st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybj st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YOt _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJ7 _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb5a _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdbQ.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJ7 _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YOt _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YJm _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yl in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Yc8 x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdcp.
Module Qdcq.
Import Qac.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h Qa6o.
  Import QdaG QdaI QmY QSS QaM Qbl Qa6X Qdcp Qdco QdaH QbM Qay.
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
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->YdR fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3x _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(Yyv fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(Yaz YA charge_tail u)as(j&J).
destruct(YaoY _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YJm _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qcz.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End Qdcq.
Module Qdcr.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG Qoj QD3 QFj QH8 QcK Qxd QCp Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QAM Qa6o Qa2i Qaci Qbs QbN QdaH.
Local Opaque evaluate Yi guestAst.
  Definition blue_pair:=YzE.
Definition pair_mark(p:prog 64):bool:=match p with|Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "pre_ecrecover") |_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaD pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yh9 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Example wrapper_inside:match blue_pair with Seq a b=>excludes_site pair_mark apart a&&excludes_site pair_mark apart b|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfE _ _ _ _ C Edge)as Cu.
assert(Inside:excludes_site pair_mark apart q=true).
{ revert Edge In;generalize blue_pair;intros p Edge In;destruct p;try discriminate In.
apply andb_true_iff in In as[A B];inversion Edge;subst;assumption. }
pose proof(YaR pair_mark apart apart_closed _ _ _ _ Cu Inside Tail)as Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YzE s.
Proof. intros C V e At;rewrite(wrapper_once _ _ C At);exact V. Qed.
End Qdcr.
Module Qdcs.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav Qbf QaV QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG QD3 QFj QH8 Qag Qca QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdI Qaf Qaq QJ QN.
Import QAM Qa2i QaA4 Qaci.
Local Opaque evaluate Yi guestAst.
Import Qdcr Qj9 QjF QaV Qaci Qbf QdaH.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile").
Example YkgE:forallb(YaD run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkgE as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdJ _(@Yb3 F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Y8 _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YzE)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yl in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached YfO entry prologue p ->Yj p=Yj entry ->pairs_ok prologue p) ->pairs_ok YfO entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YfO entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qca.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qdcs.
Module Qdct.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx QdI QkF QiM Qat QAL Qco Qc8 Qg5 QjY Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas QcS Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN Qc5 QG Qae Qbb QD3 QFj QH8 Qag Qca QcK Qxd QbZ QCp Qhw QzN Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QbF.
Import QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdI Qaj Qaq QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import Qdcr QjF Qaci Qaj.
Local Opaque evaluate Yi guestAst.
Import Qdcs QYW QbgU QbgV Q3h Q0S Qdl.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YfO entry ->late_run lower YfO entry ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yz1 entry child cr msg ->reached YfO entry prologue en ->Yj en=Yj entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YfO,entry)))).
{ destruct(evaluate(YfO,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y0C input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhy en child(cr+n2w 103)%w).
{ apply(YuF entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->Yhy x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YuF en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YZn input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfRy input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached YeQ z YfO entry/\reached YfO entry prologue p/\Yj p=Yj entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\YeK(w2n cr)(globals entry) /\Yhy entry child(cr+n2w 103)%w/\ Yl p child 64=Yl z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached YeQ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YeQ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YfO)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
  assert(Gas:Yl x child 64=Yl z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yrz op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YH7 op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybx op m 120)Open)as Length.
destruct(YaxC op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybx op m 120)Length(Ybx op m 40)(Ybx op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl at 1;rewrite Keep.
- change(Yl opened child 64=Yl z m 40);rewrite G64,<-(Ybx op m 40);unfold Yl;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(YuF x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yl at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeQ z ->late_run lower YeQ z ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Ycp bs tx msg fence first z sender ->Ycp bs tx msg fence first z recipient ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YeQ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfr z op p _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:YcU cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YGn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yd0 p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycp bs tx msg fence first z key ->Ycp bs tx msg fence first entry key).
{ intros key K0;apply(YgB p entry);[intros Ow;apply YhE;exact(eq_sym Ep)|exact(YgB z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yl;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End Qdct.
Module Qdcu.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import Qaf Qaq SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC QpT Qm9 Qlk QaN Qlt Qos Qkm QjJ Quk QsU Qtj QB7 QzN QIw QAM.
Import Quk QsU Qtj QB7 QzN QIw QS4 QdNU Qbtg Qbtf Qa58 QAM QxZ Qdcr Qdcs Qdct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybn s c x ->YJ c(strlit "start_child")a ->exists v,reached Ybn s message_site v/\lreach message_site v c x/\YCO call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(Ymr _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdW _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Ymr _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YVy(snd YxW))u c x)in L3.
destruct(YdW _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ Bad Here N1)|].
destruct(YapU _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxW)u)in Dr;rewrite S1 in L4,Dr.
destruct(Ymr _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YE0=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybg key YE0 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YJ c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yl x m 40=panSem.Word g0/\Yl x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Y8 _ _ _ _ L)as Visit.
unfold Qt9.child_msg_site,Ybn in L;rewrite YapS in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YI3(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YPx en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YdW _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yfj(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh9U v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YklK v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh9T en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YapP en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->pairs_ok YeQ(YhZ e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->Yl z m 40=panSem.Word gas ->Yl z m 96=panSem.Word size ->pairs_ok YeQ z) ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qdcu.
Module Qdcv.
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
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QtI QyF QLQ.
Open Scope N_scope.
Import ListNotations.
Import QWj QcZ9 QcZ1 Qee Qge QAO Qdcr Qdba.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx ->YdU s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yidy input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiVc o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdcv.
Module Qdcw.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtI Qft Qq7 Qc5 QyF QAO QxZ.
Open Scope N_scope.
Import Qee Qge QPL Qdcr Qdcu Qdcv.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdcw.
Module Qdcx.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QdI QkF QiM Qat QGm QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QJd QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QJu QhE.
Import QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QHw QC1 QHr QJj QbF Qw7 QJ Qab Qzi Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa Qlk Qkm QjJ QzN Qhw Qq8 QiX QAM.
Import QzN Qhw Qq8 QiX QS4 QdNg Qdcu QAM QxZ Qdcr Qdcs Qdct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Y6f en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yklk en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiP z m ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg07 p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdcx.
Module Qdcy.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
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
Import QpG Qqv Qll QrK QrJ QrB QrO QuQ QrQ Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qag Qca Qil QiK QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QaF FrameIterationWork Qah QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QkF Qat Qux QiM QtI QNA QEt QlI Qcu Qkc Qb1 Qkm.
Import QAM QxZ.
Open Scope N_scope.
Import ListNotations.
Import QRW Qdcr Qdcx Qdba.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Ykkf b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdcy.
Module Qdcz.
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
Import QpG Qdl QhH Qb1 QdM Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QhH QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtI Qft Qq7 Qc5 QyF QAO QxZ.
Open Scope N_scope.
Import Qee Qge QPL Qdcr Qdcu Qdcv QaF QcYy QRW Qdba Qdcy.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdU s ev/\spendable s ev<=30000002) ->eval s Yar=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yj h=Yj s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(YeG x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(Yidg input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdcz.
Module Qdd0.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import Qaq SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu QhE.
Import QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ Qkq QHw QC1 QHr QJj QbF Qac Qw7 Qai QJ Qab Qzi QY QG.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QJC Qos Qkm QjJ QAM.
Import QS4 QAM QxZ Qdcr Qdcs Qdct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaI QiZ Qf7 Qmo Qbl Qav Qcc Qkq Qyi QIU QuF QdMl Qdcu QdNk.
  Local Abbreviation creation_calls:=(YjC[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcK=Some Y46/\ excludes_site(YjC[strlit "start_child"])(fun _=>true)(before_mark message_mark YcK)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaD message_mark Ynx)(functions guestAst)=true/\ forallb(YaD message_mark Ykd)(functions guestAst)=true/\excludes_site message_mark Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->exists m,reached Yby g YcK m/\lreach YcK m c x.
Proof.
intros L Here.
pose proof(YrK[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(YrK[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YdW _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YSR _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygg gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(YdW _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YSR _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yggf=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yggf extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yby g0 ->lower<=clock x ->lreach Yby g0 c x ->YJ c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yl x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(YjC[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcK _ g c x Cut Free(YrK[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y46 in Lv.
destruct(Yfy _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YI3(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yas _ _ _ _(Y8 _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:YZ v).
{ refine(Yld message_mark start v Y46 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Ykln en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YYG in Tail.
destruct(YdW _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yfj(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdd0.
Module Qdd1.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav Qbf QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QY QN QD3 QFj QH8 QcK Qxd QCp Qaf QjJ Qkm Qam.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdI Qaf QJ QN.
Import QAM Qa2i Qaci.
Local Opaque evaluate Yi guestAst.
Import Qdcr QjF Qaci Qbf.
Local Opaque evaluate Yi guestAst.
Import Qdcs QU Qam QuF Qf1 QdNZ QaM Qbl.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Ywq Yly.
Definition ca_body:=match Yly with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YjC[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybc(strlit "ev")112)after_msg) /\ Yly=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yly/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaD dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdJ _(@Yb3 F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(Yfj _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ymr _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdQ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(YrK[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yly s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YklQ _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yly(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Ymr _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybj v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YdW _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YEw _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(Yfj _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yfj _ _ _ _ _ _ In Here No).
Qed.
End Qdd1.
Module Qdd2.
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
Import Qbfn Qma QcOk QB7 QxP QcNL.
Import QCi QGk QGl QDs Qdl QbZ QT Qag Qca Qil QbQ Qbk QbF QlZ QIC QID QIz QIK Qfb Qsv Qae.
Import Qra QfZ Qvv Qbg3 QeA Qas QZ Qhw QU QC1 QcLv QwB QaF Qaa Qap Qah QaE Qs4 QrE QQ QcOl Qac Qai QJ QbR Qab QGL QcRP QcRQ Qy3 Q1j QcW9 QcOm Qzi QY QN Qkc QG Qaz Qar QkF QiM Qat QcWA.
Import QbfZ Qbfa SiteTracker QjJ Qkm QuF QdMl QJC QdN1 QdN2 QJu QdN3 QdN4 QdN5 QdN6 QdN7 Qf1 QhE QCp QcK Qzv QoQ QH8.
Open Scope N_scope.
Import ListNotations.
Import QbgU QdN8 Qdcr Qdcs Qdct Qdd1.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->QJ.entry_call w(strlit "start_child")YZq p ls rt -> (exists m,Ya w(strlit "cm")m/\Yl w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhP w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6m w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbfn.create_args=Some vs)in A.
cbn[Qbfn.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YhZ en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:YiA5 s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ym7 w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yca w s _ _ _ _ _ _(Ya0 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YhZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiE3 w s msg Frame Seed Launch)as Start.
destruct(YRP s bs pl rows n bo arr tx log builder msg fence first Start(Yfg w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(YrK _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(Yfj _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a Yf5 s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y7k en0 z).
{ apply Yggl;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yf5,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:Yiz z(strlit "csnap"::YfL)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfL ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi5A s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykkb input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(Yho e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykkc bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ykke bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1(Yho e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Ykkd cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YWY input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ Lz))as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ym7 z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Y8 _ _ _ _ Lz)).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycp bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(Yfr z op entry _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:YcU cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YGn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YhZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yl entry m 104=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya7 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End Qdd2.
Module Qdd3.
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
Import Qra QXZ QfZ Qyi QEF QHf QZ Q8V Qfp Qs4 QrE Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QiM Qat QpG Qno Qan Qa3 Qap QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG QpF Qar.
Import QdB Qaf QGR Qy3 QcP QkF Qkg Qa0 Qko QcOa Qkq QwB Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdMz QdN0 QdN8 QkQ Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Import QbF QtI Qdcr Qdd0 Qdd2 Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:YfQ).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfB d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfB d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qca.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YVN d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YkkO root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YkkX input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YkkK cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yej a pre en bs tx Eq Spre))].
refine(conj(Yho e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfg pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiS a pre en _ _ _ _ _ _ Pass(Ypf pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Y8 _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YZq)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End Qdd3.
Module Qdd4.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QZ QT Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qd6 Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QkB QaR QN QG QkK QpF.
Import QkF Qat Qux Qko Qqi QdE QiM QtI.
Open Scope N_scope.
Import Qdcr Qdd3.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfB d)h ->Yj h=Yj s ->pairs_ok(YfB d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjZ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyC s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnF s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdd4.
Module Qdd5.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx Qav QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap Qw7 QJ Qab Qzi QN QG Qoj QD3 QFj QH8 Qca QcK Qxd QCp Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QuF QJC QJu Qf1 QhE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QAM Qa6o Qa2i QaA4 QfQ Qaci Qbs QbN QdaH.
Local Opaque evaluate Yi guestAst.
  Module G1.
Definition msm_body:=Yh guestFn_pre_bls_g1_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g1_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g1_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaD pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yh9 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_g1_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykv name,s)=(None,t) ->False.
Proof.
unfold Ykv;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykv name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykv name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold Ykv in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YSR _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Yfj _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yfj _ _ _ _ _ _ L Here Free).
- unfold YaVT in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YSR _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yfj _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVU=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaR pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YzE s.
Proof.
intros C V;refine(pairs_lexical[check_name]YzE s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVU route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as ->by(rewrite(Qca.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End G1.
Module G2.
Definition msm_body:=Yh guestFn_pre_bls_g2_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g2_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g2_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaD pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yh9 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_g2_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykv name,s)=(None,t) ->False.
Proof.
unfold Ykv;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykv name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykv name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold Ykv in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YSR _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Yfj _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yfj _ _ _ _ _ _ L Here Free).
- unfold YaVT in L;destruct(YdW _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YSR _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yfj _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVU=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaR pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YzE s.
Proof.
intros C V;refine(pairs_lexical[check_name]YzE s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVU route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as ->by(rewrite(Qca.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End G2.
End Qdd5.
Module Qdd6.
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
Import Qjl Qa6i QT QU Qa1a QbC Qa0g QGy.
Open Scope N_scope.
Import Qa6j QaZ.
Local Opaque evaluate.
Import QdbN.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<1000 ->eval s Yb5J=Some(ValWord(n2w(Yb5F(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb5N _ _ _ A I Small)as Bit.
unfold Yb5J;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLM;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb5L,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya5 _ _ _ _ Run)as(u&Dec&Tail).
destruct(Yc5 _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya5 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(Yc5 _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb5J=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb5F(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb5F;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb5K,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb5K evaluate_body eval QGy.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya5 _ _ _ _ Branch)as(y&Sub&Write).
destruct(Yc5 _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QGy.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(Yc5 _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4o=Some val)in V.
rewrite(Yb5P y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4s;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End Qdd6.
Module Qdd7.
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
Import Qjl Qa6i QT QU QCq QGy.
Open Scope N_scope.
Import Qa6j Qa6k Qiv Qa1.
Local Opaque evaluate.
Import Qa6l QdbN Qdd6.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb5M,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb5M evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2P eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb5L,dec_clock s))as[res u]eqn:Body.
destruct(Yb4w Yb5L eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb5R,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb5M Yb5Q,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb5M,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YPp(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb5M eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb5Q evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb5S,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5S Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb5T s)in E.
change Yb5T with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb5R,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb5R,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End Qdd7.
Module Qdd8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QN QU.
Open Scope N_scope.
Import Qa6l QU QT.
Import extra.
Import Qdd7 QeC Qds Qdb.
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj Qdb.
Lemma division_preserves_frame {F} (s t:state 64 F)r d: (d=160 \/d=288 \/d=1000) ->code s=Yi ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Width C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb5S,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5S Yh guestFn_udivmod body evaluate_body eval];rewrite B.
destruct Width as[-> | [-> | ->]];change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(YgH no_reads Yh3(Seq Yb5T Yb5R)ltac:(reflexivity)s t r C E).
Qed.
Lemma YlKV {F}(s mid:state 64 F)d n pc ls rt v: (d=160 \/d=288 \/d=1000) ->code s=Yi ->lookup_code(code s)(strlit "udivmod")[ValWord n;ValWord(n2w d)]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=Qdd7.quotient_result d n/\Yx mid=Yx s.
Proof.
intros Width C Look Run.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width d ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ d Width C eq_refl Run)]end.
Qed.
Definition bytes(g:bool):N:=if g then 160 else 288.
Definition multiplier(g:bool):N:=if g then 12000 else 22500.
Definition discount(g:bool):N:=if g then 519 else 524.
Definition limit(g:bool):N:=if g then 4817 else 2544.
Lemma YlKW g n:n<=2^32 ->let k:=n/bytes g in(128<k ->w2n(n2w(w2n(n2w(k*multiplier g*discount g):word 64)/1000):word 64)<=30002500) ->k<=limit g.
Proof.
intros Size k Paid;destruct(N.le_gt_cases k 128)as[H|H];[destruct g;cbn[limit];lia|].
specialize(Paid ltac:(lia)).
assert(Small:k<=2^32)by(unfold k;destruct g;cbn[bytes];lia).
destruct g;cbn[multiplier discount limit]in*;rewrite !w2n_n2w in Paid;change(dimword 64)with 18446744073709551616 in Paid;rewrite !N.mod_small in Paid by lia;lia.
Qed.
End Qdd8.
Module Qdd9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QN QU.
Open Scope N_scope.
Import Qa6l QU QT.
Import extra.
Import Qdd7 QeC Qds Qaj Qdd8.
Import lemmas.
Import ListNotations.
Definition YlKX(g:bool):list(exp 64):= [Panop Mul[Panop Mul[Var Local(strlit "k");panLang.Const(n2w(multiplier g))];Var Local(strlit "discount")];panLang.Const(n2w 1000)].
Lemma YlKY {F} g(s mid:state 64 F)k pc ls rt v:code s=Yi ->Ya s(strlit "k")(n2w k) ->Ya s(strlit "discount")(n2w(discount g)) ->QJ.entry_call s(strlit "udivmod")(YlKX g)pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=Qdd7.quotient_result 1000(n2w(k*multiplier g*discount g)) /\Yx mid=Yx s.
Proof.
intros C K D(vs&Args&Look&_)Run.
cbn[YlKX extra.OPT_MMAP eval]in Args;rewrite K,D in Args.
change(Some[ValWord(((n2w k:word 64)*n2w(multiplier g))*n2w(discount g))%w;ValWord(n2w 1000)]=Some vs)in Args.
rewrite !word_mul_n2w in Args;injection Args as<-.
exact(YlKV s mid 1000 _ pc ls rt v ltac:(lia)C Look Run).
Qed.
End Qdd9.
Module QddA.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QN QU.
Open Scope N_scope.
Import Qa6l QU QT.
Import extra.
Import Qdd7 QeC Qds Qdb.
Import asm.
Import lemmas.
Import Qdd8 Qaj Qdb.
Local Opaque evaluate Yi.
Definition YlKZ(g:bool):prog 64:=Yh(if g then guestFn_bls_g1_msm_discount else guestFn_bls_g2_msm_discount).
Definition YlKa(g:bool):=if g then strlit "bls_g1_msm_discount" else strlit "bls_g2_msm_discount".
Lemma YlKb {F} g(s t:state 64 F)k v:Ya s(strlit "k")k ->128<w2n k ->evaluate(YlKZ g,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w(discount g)).
Proof.
intros K Big E.
assert(Test:eval s(Cmp Lower(panLang.Const(n2w 128)) (Var Local(strlit "k")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 128:word 64))with 128;rewrite(proj2(N.ltb_lt _ _)Big);reflexivity. }
destruct g;unfold YlKZ,Yh in E;cbn[guestFn_bls_g1_msm_discount guestFn_bls_g2_msm_discount body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;cbn[ValWord]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate;injection E as<- _;reflexivity.
Qed.
Lemma YlKc {F} g(s mid:state 64 F)k p ls rt v:code s=Yi ->Ya s(strlit "k")k ->entry_call s(YlKa g) [Var Local(strlit "k")]p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->Yx mid=Yx s/\(128<w2n k ->v=ValWord(n2w(discount g))).
Proof.
intros C K(vs&Args&Look&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(YlKa g)=Some([(strlit "k",One)],(YlKZ g,One)))by(destruct g;vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>split;[exact(YgH no_reads Yh3(YlKZ g)ltac:(destruct g;reflexivity)en mid _ C Run)|intro H;exact(YlKb g en mid k v eq_refl H Run)]end.
Qed.
End QddA.
Module QddB.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qa3V QaM.
Import extra.
Import Qa3V Qa2X QkO Qa7.
Import lemmas.
Import Qa7 QaA.
Import alignment.
Import Qr7 Qbe Qa5A Qa2i.
Import QaM QJ Qam QN.
Import Qa6l QT.
Import Classical.
Import Base Classical.
Import QbM QT QN QJ QaM Qa2i Qa5n Qa5A Qa5m.
Import Qc9 Qap QmZ QZ Qam MessageFields.
Import panSem.
Import QN QT Qam QZ QaA QaM QfQ Qa1 QJ Qc9 Qa6o.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeC Qds QdbP.
Import ListNotations.
Definition YlKd:exp 64:=RField 0(Var Local(strlit "gasq")).
Definition YlKe:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[YlKd].
Lemma YlKf {F}(s t:state 64 F)ev gas q:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 64=panSem.Word gas ->w2n gas<=30002500 ->eval s YlKd=Some(ValWord q) ->evaluate(YlKe,s)=(None,t) ->w2n q<=30002500.
Proof.
intros C V G Cap A Run.
unfold YlKe in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,Y73 in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YMf entry(YfP(strlit "ev")64)_ v(YdQ entry _ ev 64 V)Loaded)as DM;pose proof(Yfl entry ev 64 gas V DM G)as Gas;destruct(YWQ entry mid ev gas q ret V eq_refl Gas Call0)as(after&_&Paid)end.
lia.
Qed.
End QddB.
Module QddC.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QU QQ.
Open Scope N_scope.
Import Qa6l QU QT QQ.
Import extra.
Import Qdd7 QeC Qds Qaj Qdd8.
Import lemmas.
Import ListNotations.
Import QZ Qdd9 QddA QddB Qpo QSS Qac.
Definition YlKg(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition YlKh g(q:prog 64):prog 64:=DecCall(strlit "discount")One(YlKa g)[Var Local(strlit "k")] (DecCall(strlit "gasq")(Comb[One;One])(strlit "udivmod")(YlKX g)(Seq YlKe q)).
Lemma YlKi {F} g n(s u t:state 64 F)ev gas q:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 64=panSem.Word gas ->w2n gas<=30002500 ->n<=2^32 ->Ya s(strlit "k")(n2w(n/bytes g)) ->caller_path YlKg(Seq YlKe q)u(YlKh g q)s ->evaluate(YlKe,u)=(None,t) ->Ya u(strlit "k")(n2w(n/bytes g)) /\n/bytes g<=limit g.
Proof.
intros M Ev Gas Cap Fit K P Paid.
pose proof(path_mapped _ _ _ _ M(YJm _ _ _ _ _ P _ _(reached_root _ _)))as Mu.
unfold YlKh in P.
destruct(Yb5a _ _ _ _ _ _ _ _ _ eq_refl P)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(Yb5a _ _ _ _ _ _ _ _ _ eq_refl Next)as(pc' &ls' &rt' &v&fin&En' &Run' &Hit).
assert(Here:forall z:state 64 F,caller_path YlKg(Seq YlKe q)u(Seq YlKe q)z->u=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit)in Paid,Mu|-*.
split;[exact K|].
refine(YlKW g n Fit _);intro Large.
assert(Keq:w2n(n2w(n/bytes g):word 64)=n/bytes g).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;destruct g;cbn[bytes];lia]. }
destruct(YlKc g s mid _ pc ls rt val(proj1 M)K En Run)as[Keep D].
specialize(D ltac:(rewrite Keq;exact Large));subst val.
pose proof(YI _ _ _ _ Run ltac:(exact M))as Mm.
destruct(YlKY g(set_var(strlit "discount")(ValWord(n2w(discount g)))(set_locals(locals s)mid))fin(n/bytes g)pc' ls' rt' v(proj1 Mm)K eq_refl En' Run')as[Ans Keep'].
subst v.
unfold Yx in Keep,Keep';injection Keep as Mem Gl;injection Keep' as Mem' Gl'.
change(memory fin=memory mid)in Mem';change(globals fin=globals mid)in Gl'.
rewrite<-Gl,<-Gl' in Ev;unfold Yl in Gas;rewrite<-Mem,<-Mem' in Gas.
exact(YlKf _ t ev gas _(proj1 Mu)Ev Gas Cap eq_refl Paid).
Qed.
End QddC.
