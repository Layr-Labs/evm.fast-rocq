From Candidate Require Import ProofBatch0169 ProofBatch0165 ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0041 ProofBatch0043 ProofBatch0004 ProofBatch0015 ProofBatch0001 ProofBatch0014 ProofBatch0017 ProofBatch0034 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0006 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0020 ProofBatch0011 ProofBatch0044 ProofBatch0021 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0155 ProofBatch0005 ProofBatch0156 ProofBatch0002 ProofBatch0010 ProofBatch0012 ProofBatch0009 ProofBatch0157 ProofBatch0160 ProofBatch0164 ProofBatch0161 ProofBatch0008 ProofBatch0068 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0038 ProofBatch0076 ProofBatch0082 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0058 ProofBatch0054 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0145 ProofBatch0134 ProofBatch0129 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0028 ProofBatch0077 ProofBatch0139 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0053 ProofBatch0039 ProofBatch0089 ProofBatch0128 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0047 ProofBatch0087 ProofBatch0086 ProofBatch0131 ProofBatch0146 ProofBatch0061 ProofBatch0025 ProofBatch0158 ProofBatch0144 ProofBatch0159 ProofBatch0029 ProofBatch0037 ProofBatch0162 ProofBatch0172 ProofBatch0064 ProofBatch0163 ProofBatch0040 ProofBatch0046 ProofBatch0056 ProofBatch0097 ProofBatch0073 ProofBatch0055 ProofBatch0062 ProofBatch0079 ProofBatch0143 ProofBatch0060 ProofBatch0085 ProofBatch0072 ProofBatch0051 ProofBatch0104 ProofBatch0069 ProofBatch0070 ProofBatch0049 ProofBatch0050 ProofBatch0074 ProofBatch0071 ProofBatch0075 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0078 ProofBatch0118 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0132 ProofBatch0124 ProofBatch0135 ProofBatch0101 ProofBatch0117 ProofBatch0127 ProofBatch0111 ProofBatch0113 ProofBatch0137 ProofBatch0130 ProofBatch0141 ProofBatch0112 ProofBatch0096 ProofBatch0168 ProofBatch0171 ProofBatch0103 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0167 ProofBatch0166 ProofBatch0170 ProofBatch0136 ProofBatch0107 ProofBatch0108 ProofBatch0102 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Lia Relations ZArith Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From InitE Require Parameters.
Module Qdre.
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
Import QG QgV Qaz QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR Qpg QbZ.
Import Qc6 QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qaa Qao QN QQ Qaz QaL QZ Qa6 QuX QbZ Qab.
Import QLX QtK.
Import Qc6 QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QT QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QZ QJ Qe7 Qhz QaR Qad Qpu Qc6.
Import Classical.
Import QcM Qad QDw.
Import List.
Import words alignment.
Import QaR Qe7 Qaz QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 QZ Qgz Qcu QAx Qaa Qao QaX Qbq Qbz Qab QuC QJ6.
Import QjJ SiteTracker Qae Qad.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qex Qa4 QaP Qos QQ QdL QHs QBb QBE Qgk Qac Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN Qay QaH Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qaq Qdu Qc6 QcM Qmi.
Import QtK QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QQ QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Import QdkS QZR Q0C Q2y Q2N.
Import Qkz Qnf QAW.
Import QdkF QdqH QdqI QSF QmS.
Import QdqJ.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qae Qbb.
Import Qaa Qad QbIV Qbb QAn Q78 QdYP QOB Qae QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QQ Qac QJ Qab QnN QN QaT QaK Qau Qkz Qnf QpS QaL QZ Qae QSF Qa0 QW0 Qbl QbC QAW QnJ QiX Qfb Qad QdL.
Import QcF QBw Qat QmS QdqK QOB.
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
Import QG QgV Qaz QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR Qpg QbZ.
Import Qc6 QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qaa Qao QN QQ Qaz QaL QZ Qa6 QuX QbZ Qab.
Import QLX QtK.
Import Qc6 QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QT QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QZ QJ Qe7 Qhz QaR Qad Qpu Qc6.
Import Classical.
Import QcM Qad QDw.
Import List.
Import words alignment.
Import QaR Qe7 Qaz QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 QZ Qgz Qcu QAx Qaa Qao QaX Qbq Qbz Qab QuC QJ6.
Import QjJ SiteTracker Qae Qad.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qex Qa4 QaP Qos QQ QdL QHs QBb QBE Qgk Qac Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN Qay QaH Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qaq Qdu Qc6 QcM Qmi.
Import QtK QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QQ QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Import QdkS QZR Q0C Q2y Q2N.
Import Qkz Qnf QAW.
Import QdkF QdqH QdqI QSF QmS.
Import QdqJ QdqK QdqM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdqN QdqW Qkz Qnf QAW QJ Qfb Qga.
Import QaK Qbl Qa0 Qg7 QW3 QnJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QeL QJ QN QT SiteTracker QrD QQu QQ Qbb.
Import QqD QbLO Qau QpS QbIe Qaq Qae QnJ QaK QbC Qaa Qat QZ QaL Qac Qad Qas Qcq QhV Qbs Qbh QW3 Qa9 QoL QcA Qbl Qa0 QaT QdrW.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
  Definition Ylfz {F}(e:state 64 F)hp base c bytes r:Prop:=Yao e base c(Yq r) /\Yau r=bytes/\Ybi e hp r.
Definition Ylg0 {F}(e:state 64 F):Prop:=exists hp bs tx mark tcode bcode,Yn e hp/\w2n hp<=w2n Yy/\w2n tx+72<=w2n hp/\FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ Yal bs tx/\FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YD bs)) /\ Ylfz e hp tx 40 52 mark/\(forall c k,YV mark c k ->YU(YD bs)64 c k) /\ Ylfz e hp tx 48 32 tcode/\Ylfz e hp bs 48 32 bcode.
Lemma Ylg1 {F}(s t:state 64 F)hp r:Ybi s hp r ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ybi t hp r.
Proof.
intros(R1&R2&R3&R4)M D B;split;[exact R1|split;[exact R2|split;[exact R3|]]].
exact(Yma s t hp hp _ _ _(table_lanes r)_ R4(N.le_refl _)R2 eq_refl D B(fun b n a _ _=>f_equal(fun m=>m a)M)).
Qed.
Lemma Ylg2 {F}(s t:state 64 F)hp base c bytes r:Ylfz s hp base c bytes r ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ylfz t hp base c bytes r.
Proof.
intros((Dm&Cl) &W&R)M D B;split;[split;[now rewrite D|unfold Yl in*;now rewrite M]|split;[exact W|exact(Ylg1 s t hp r R M D B)]].
Qed.
Lemma Ylg3 {F}(s t:state 64 F):Ylg0 s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Ylg0 t.
Proof.
intros(hp&bs&tx&mark&tc&bc&H&Cap&Room&Bs&Ts&O&Sk&T1&Aw&T2&T3)M G D B.
exists hp,bs,tx,mark,tc,bc;split;[unfold Yn in*;now rewrite G|split;[exact Cap|split;[exact Room|]]].
split;[now rewrite G|split;[now rewrite G|split;[exact O|split;[now rewrite G|]]]].
split;[exact(Ylg2 s t _ _ _ _ _ T1 M D B)|split;[exact Aw|split;[exact(Ylg2 s t _ _ _ _ _ T2 M D B)|exact(Ylg2 s t _ _ _ _ _ T3 M D B)]]].
Qed.
Theorem Ylg4 {F}(e:state 64 F)bs pl rows n bo arr tx log builder:Ya3 e bs pl rows n bo arr tx log builder ->Yal bs tx ->FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YD bs)) ->Ylg0 e.
Proof.
intros(hp&old&fresh&H&Al&Cap&_&Room&Bs&Ts&Bl&Tx&_& (Rd&_) &_)O Sk.
destruct(Ybq e tx tx_rows fresh(Build_record_table 40 52 56 8)Tx ltac:(cbn;tauto))as(p1&mark&q1&W1& (S1&B1&_)).
destruct(Ybq e tx tx_rows fresh(Build_record_table 48 32 32 8)Tx ltac:(cbn;tauto))as(p2&tc&q2&W2& (S2&B2&_)).
destruct(Ybq e bs(block_rows++[YaJ])old(Build_record_table 48 32 32 32)Bl ltac:(cbn;tauto))as(p3&bc&q3&W3& (S3&B3&_)).
assert(I1:List.In mark(old++fresh))by(apply List.in_or_app;right;rewrite W1;apply List.in_or_app;right;now left).
assert(I2:List.In tc(old++fresh))by(apply List.in_or_app;right;rewrite W2;apply List.in_or_app;right;now left).
assert(I3:List.In bc(old++fresh))by(apply List.in_or_app;left;rewrite W3;apply List.in_or_app;right;now left).
exists hp,bs,tx,mark,tc,bc;split;[exact H|split;[exact Cap|split;[exact Room|split;[exact Bs|split;[exact Ts|split;[exact O|split;[exact Sk|]]]]]]].
split;[exact(conj S1(conj B1(YaQ e hp mark(proj1(Rd mark I1)))))|split;[|split;[exact(conj S2(conj B2(YaQ e hp tc(proj1(Rd tc I2)))))|exact(conj S3(conj B3(YaQ e hp bc(proj1(Rd bc I3)))))]]].
intros c k J;exact(proj2(Rd mark I1)_ _ c k(active_key_region bs pl rows n bo arr tx log builder)J).
Qed.
Theorem Ylg5 {F}(s u:state 64 F)q args b ls rt:mapped s ->Ylg0 s ->lreach getc s q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YGs(set_locals ls(dec_clock u))hp r.
Proof.
intros M(hp&bs&tx&target&tc&bc&H&Cap&Room&Bs&Ts&O&Sk& (Slot&Bt& (Base&Width&Wide&Live)) &Away&_)At Here Enter.
set(buf:=YD bs)in*;pose proof(proj2 O)as Gap;change(YD bs)with buf in Gap.
destruct(Yfq1 s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
assert(SlotU:Yao u tx 40(Yq target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yl;rewrite Write;[exact Cell|right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
destruct(Ydv u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcQ1(strlit "ts")40) (proj1 Mu)Enter YfhS eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(Y4B u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yn u hp);unfold Yn;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away c n Seg);unfold YC in Cell;unfold YU in Away;lia.
Qed.
Lemma Ylg6 {F}(e u:state 64 F):mapped e ->Ylg0 e ->reached getc e setb u ->set_ok u.
Proof.
intros M R At.
destruct(YlKO getc e u(proj1 M)(proj1 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
exact(Ylg5 e x c args b ls rt M R L Here En).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbW walk awalk lwalk fold_live op_rows op_loops YeL Ygn grow low_base low_mid low_high few_paid Ynk.
Local Opaque call_table.
Lemma Ylg7 {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->Ylg0 u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcD lean_rate(set_locals ls(dec_clock u))b QdUj.get_60.
Proof.
intros M H(hp&bs&tx&mark&tc&bc&Hp&Cap&_&Bs&Ts&_&_&_&_&T2&T3)Kk En.
assert(Sel:exists base target,FLOOKUP(globals u)k=Some(ValWord base) /\Ylfz u hp base 48 32 target)by(destruct Kk as[->| ->];[exists tx,tc|exists bs,bc];(split;assumption)).
destruct Sel as(base&target&Gk& ((_&Cl) &Wd&Rd)).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
rewrite Cl in Cell;injection Cell as<-.
set(en:=set_locals ls(dec_clock u)).
refine(QdUj.YXh lean_rate en hp target _(H:has_heap en)).
split;[exact M|split;[exact T|split;[exact Hp|split;[exact Cap|exact(Ylg1 u en hp target Rd eq_refl eq_refl eq_refl)]]]].
Qed.
Theorem Ylg8 {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->Ylg0 e) ->Yby lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcD lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(Yjx _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcD _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Yd0 _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YDi lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGk root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(Ylg3 s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YjP;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUj.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxp;[exact Me|intros b ls rt En;exact(Ylg7 en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(Ylg3 en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YjP;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUj.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YjP.
- apply alive_call;[exact M2|intros b ls rt En;exact(Ylg7 en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YjP;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Theorem Ylg9 {F}(e:state 64 F):mapped e ->has_heap e ->Ylg0 e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcD lean_rate e getc code_fee.
Proof.
intros M H R(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
refine(Ylg8 getc e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(Ylg6 e u M R Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(YpG getc e e2(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
End Qdre.
Module Qdrf.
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
Import QN QT Qa6 Qmk QQ Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QQ Qac Qag.
Import list.
Import QN QT Qbb QfR Qab QaP QQ QJ Qeg.
Import panSem.
Import Qfy QbL QJ QaX QQ Qaz QT QN QdL QaR Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaH QaX Qac QaT Qhf QbY Qab Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import alist.
Import Qcf QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qev Qbr.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qjq Qh7.
Import QNp QLe Qas QQw Qau Qbs QN QT QJ Qag QQ QaX Qac QaT Qab QbL.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbL QaX.
Import QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qaz Qbs QhS QcYL QcYM QT QQ QaH Qac QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Q8M Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko Qcf QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV Qpg.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QpK QSV QvO Qzk QaR QfR Qa3.
Import Qev Qbr.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb Qag QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI Qwf.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M Qbr.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QR5 QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM Qcf QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qag Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QR5 QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz Qbr QLU Qev Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qjq Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ Qac Qag.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ Qcf QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QN QgU QkT.
Import Qag Qcf QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qpe Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QsT QgU Qpy QmJ QSN.
Import QuC.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qaz Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB Q8f.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6g QUT.
Import Qcpi QsN Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qjq Qh7.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 Qac QdB Qab QaP QT Qag QQ QJ QN QEL Qau Qit Qas QaT QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH.
Import QrT Q9k Q6Q Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QJ QN QT QQ Qac QbY Qiz.
Import Q0S Qcq2 QaX.
Import QaZQ QaY3.
Import QQG.
Import Qa8.
Import QcF QaP QEL QbQ3 Qc7 QkC Qpg Qany QdB Qq7 QJ Qab QQ QN QT Qac QaT QcvB QcvD QctM QF0 Q6Q Q2P Qau QdDs Qc3V QqP QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QrT QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz QaM QdDr QdDv QdDw QdE0 QdE1 QdDu Qag QdEO QdEk QdFg.
Import QdFk QdBi Qpg Qau.
Import QaR Qe7 QT QN QQ QdX Qgf QzV Qaz QJ QbZ QaT Qau Qjq QcIv QcIz QdEk QcJZ.
Import QdDY QdFk QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH.
Import QAX QuK Qqo Qi2 Qe4 Qev Qe7 Qbr Qhz.
Import QDw QbZ QaR.
Import IRPreSettled.
Import Qpu Qbb QfR.
Import QN Qgb QZ0.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QmM Qhl Qgv Qj7 Qh7.
Import Qcf SiteTracker Qi7.
Import QJ Qac Qeg Qab QaM Qjq Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import Q0d QUi Qa8 Qau QQ QdVQ Qc6 QcM QEp QdVL QdVM QdVR QdVT.
Import extra.
Import QdB QBR Qdq8 Qdq9 QdqA QdqB Qkz QdkF QdqX.
Import Qjq SiteTracker QdqY.
Import Qag QdqZ QEp IRPreSettled QdrS.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdrX QdrY QdrZ.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=Ycz.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Import QdrX Qdra Qdre.
  Definition YlgA {F}(y:state 64 F):Prop:=(exists acc records,row_tables y acc records) /\Ylg0 y/\YzQ(globals y).
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YlgA y.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,row_tables y acc records) /\Ylg0 y/\YzQ(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Yaa _ _ _ _ L))as Mz;destruct(Facts c z L)as((acc&records&T) &Cr&Al).
split;[exact Mz|split;[exact Mz|split;[|split]]].
- exists acc,records;exact(Yldp z y acc records eq_refl T).
- exact(Ylg3 z y Cr eq_refl eq_refl eq_refl eq_refl).
- exact Al.
Qed.
Local Abbreviation rate:=YIT.
Local Opaque list_quote YIT one_rate short_ok arena_check Yldv.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YzQ(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlfL p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlfN asb x one_rate YIT p n b 8(list_quote_ok asb x p n Qq)Ylfn Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance Ylde.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(Yldg _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change Ylde.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(Yldg _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(Yldj _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(Yew drop s t r ltac:(vm_compute;reflexivity)M H E(YOZ r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yo8;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlfC(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlfI c args(Qcf.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(Yldo _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc QdrW.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlfC(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylg9 _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
  Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(QdrW.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl7A;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact(Ylfl asb x) |assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Local Opaque QdrV.site_quote QdrT.scan_quote YIT row_fee Ycz row_site.
Theorem YlgB {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->YlgA y) ->settled asb x 0 YIT asb row_fee.
Proof.
intros Mx Facts.
exact(QdrV.YlfA asb x 0 YIT QdrT.scan_quote row_open(QdrT.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx Facts)60 asb row_fee row_cost_ok).
Qed.
End Qdrf.
Module Qdrg.
Import QXg Qwo QWN QXJ Qg7 QXp QaBb QYD Qc8 QmM Qhl Qgv QjA Qj7 Qh7 Ql0 Qnx Qoi Qoj QnE Qd6 Qpc Qqz Qzl Qyr.
Import SiteTracker Qi7.
Import QJ Qaf Qeg Qab QaM QT.
Import QaP ProtectedGlobal Qfk.
Import QlP QaT.
Import Q0d QoL Qa0 Qbl Qa8 Qau QayT QdVQ QcM QdVL QdVM QdVR QdVT.
Import extra.
Import QdB QCh QBR Qdq9 QdqA QdqB Qkz QdkF Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qb6U QazL Qas Qkn Qfy QqP QT QAG Qauu Qc4B Qc4O Qc4C Qd6 Qb8F Qaf QJ Qab QN Qau Qay QaT Qeg Qmk.
Import SiteTracker.
Import QbZt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QJ Qaf Qab QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEL.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYj QX3 QcX QXj Qeg Qkn QEL QUq QGx Qfy Qas QeX QZK QCN QZh QZL.
Import alignment.
Import QZb QZY QUf QZZ QWZ Qay QdB QjQ.
Import Qj7 QN QT QJ Qaf Qeg QWU QaT Qa0 QEL Qfy QaM Qkn Qab QZh QGx Qsz QeX QCN Qe3 QdIZ QdQj.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root(s:state 64 F)P:code s=Yi ->YkNk lower root s P(YuJ YPi) ->YkNk lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold YuJ in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yj fin=Yj en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YGh(Yh guestFn_htab_item)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YZx en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YGh(Yh guestFn_u256_eq)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
Qed.
Import SiteTracker QbZt QdqA Qdq7 Qqz QdVM QsK.
Open Scope N_scope.
  Example writers_checked:checked_frame_control(fun _=>false)account_scan_writer Ycz=true.
Proof. vm_compute;reflexivity. Qed.
End Qdrg.
Module Qdrh.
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
Import QT QN QJ QbY Qai Qc7 Qbg QY QG.
Import alignment.
Import QVe QaR QaJ QaX QaW Q4l QaM Qaq.
Import words alignment.
Import SourceSemantics.
Import QaJ QbY Qrg Qiz Qcq Qas Qe3 QHm QaM QG QT QN QJ QbV Qaf Qai Qoz QTO QaP Qhl Qeg Qcz Qkn Qhx Qj7 QY QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qan Qq7 Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qf4 Qab Qxb Qiz Qaf QaM QbM QJ QN QG Q1f Qtu QC9 Qms QzX QF0 QY QNr QL1 QaJ Qbg QaW QfQ QAF QIw Qfy QXC QaT Qau QdIW QCC QdIi QcO Qic Qai Qcz QbV QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qai Qf4 Qe4 QaJ Qfy QcK QcL Qgf QuH Qxp QdJ2.
Import panSem.
Import panProps.
Import QT QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QXC QcM Qcz QbV QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qxp QdJ2 QdJ0 QdIz QdIw QcL QcK QeT Qdk QdQ1 QdTc QdTd Qdkn.
Import SiteTracker QuH.
Import Qdq7 Qdrb Qdrc QY Qaq Qbg QG QbV Qcz Qf4 Qkn Qfy QXC QaW Qab QdIW QdJ1 QdPn QdQ0 Qai QN QT QJ Qaf.
Import Parameters.
Import Qbg QG QY QaW Qan.
Import option.
Import Qas Qt8.
Import alist.
Import QcY.
Import ffi.
Import QLe.
Import QYL QSB.
Import QZl SiteTracker QdEO.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qrg QbY QN QT Qaf QJ QaJ QdB Qab QaP QEL Qau Qcq Qit Qas QG QY Qa8 Qai QaT QDz Qq7 Qbg.
Import Qe3 Qt8 QPS QZ2 QVi QdFv QdEP Qic QY QcO Qkn QdFj Qaq QdEk QOZ QdQm QdQn QdQl QdQo QdIi QdIW QaW Qbg Qat1 Qaf Qcz QbV QdSI QdSJ QdSK QdSM Qab QMw Qcq QdPn QXC Qfy.
Import SiteTracker QuH.
Import Qrg QEL QdQi Qdrb Qdq7 QdqY Qdre Qdrf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Example wd_start_cut:forallb(cut_entry merge_mark start_mark Yti)(functions guestAst)=true/\ Yfu merge_mark start_mark Yti wb=true/\ Yfu merge_mark start_mark Yti YjD=false/\ forallb(fun p=>true)(YeM merge_mark wb)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_start_sites:exists n,YeM merge_mark wb=List.repeat Yba n.
Proof. exists 4%nat;vm_compute;reflexivity. Qed.
Theorem YlgC {F}(sys st:state 64 F):code sys=Yi ->reached wb sys YjD st ->exists inc b,reached wb sys Yba inc/\reached Yba inc Ybs b/\ Yj b=Yj inc/\reached Ybs b YjD st/\Yj st=Yj b.
Proof.
intros C R;destruct wd_start_cut as(Closed&Root&Bad&_);destruct wd_start_sites as(many&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yba)as ->by(exact(List.repeat_spec _ _ _ In1)).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct(YNB _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YjD=Yba)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(Ylfp t st q(Ylfo _ _ _ Cb Et)Xq Later). }
destruct(YNB _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YjD=Ybs)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybs b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YjD in In4,Enter2.
pose proof(Ylfq c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
Theorem YlgD input ctxt s0 k high u inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yfx start(high+1) ->reached QG.entry_call start wb u ->reached wb u Yba inc ->high+1<=clock inc ->exists s idx w buf pins directory floor bo arr pl rows n nibu cell,reached QG.entry_call start wb s/\reached wb s withdrawal_merge inc/\w2n YG<=w2n cell/\w2n cell+8<=w2n(w_bs w) /\w2n nibu+64<=w2n cell/\ withdrawal_tables inc bo arr idx w/\system_builder_geometry inc(w_bs w)(w_ts w)arr buf floor/\ Ya3 inc(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Ywf inc(w_ts w)pins/\map fst pins=[24;32;48] /\ withdrawal_scan_catalog inc(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\ FLOOKUP(globals inc)YaG=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U0 P0 Seeds Txs At Path Cut.
pose proof(Yay _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBo start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(Yk7d bb(strlit "process_withdrawals")YiM caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ R1))as T5.
destruct(Yk5f input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5n input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiM caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached YiM caller wb(set_locals ls(dec_clock caller))).
{ unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(Ykzf input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs(reached_trans _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&Facts).
exists s,idx,w,buf,pins,directory,floor,bo,arr,pl,rows,n,nib,cell.
split;[exact Root|split;[exact To|split;[exact Sw|split;[rewrite Eq;exact Low|split;[exact NibC|exact Facts]]]]].
Qed.
Definition YlgE {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard Ycz first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(Ycz,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach Ycz(dec_clock hd)q y ->YlgA y.
Definition YlgF {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YjD s(While outer_guard Ycz)u ->Yj u=Yj s ->YlgE lower u.
Lemma YlgG {F} c(y:state 64 F):YlgA(YdT c y) ->YlgA y.
Proof. intros((acc&records&T) &R&A);split;[exists acc,records;exact(Yldp(YdT c y)y acc records eq_refl T)|split;[exact(Ylg3(YdT c y)y R eq_refl eq_refl eq_refl eq_refl)|exact A]]. Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
End Facts.
End Qdrh.
Module Qdri.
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
Import QU QT Qap QQ QN QcW QbZ Qaz.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 Qdx.
Import QJ Qe7 Qap QaO Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn.
Import HostMemory.
Import Qgf IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdq7 Qdrc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Theorem YlgH {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Ybv C root start body terminal -> (forall s n v r t k,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(body,dec_clock s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YE body(dec_clock s)=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yd8 C s(While g body) (terminal+YE(While g body)+(YE(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaB YE body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j Re M H I G Nz K B ltac:(auto)J)as Stay;destruct next as(m&smaller&next);destruct(YaB YE(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
Lemma YlgI {F}(C terminal:N)root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->Ybv C root start body terminal ->(forall st v r t k,rows_from(Y4V i upper)body s st ->mapped st ->has_heap st ->eval st(Y4V i upper)=Some(ValWord v) ->v<>n2w 0 ->clock st<>0 ->evaluate(body,dec_clock st)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YE body(dec_clock st)=Some k ->k+C*room t<=price+C*room st) ->reached root start(While(Y4V i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->Yd8 C s(While(Y4V i upper)body)(terminal+YE(While(Y4V i upper)body)+(YE(While(Y4V i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Back Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>rows_from(Y4V i upper)body s st/\exists v,Ya st i v/\Ya st upper bound/\n=YeQ bound-YeQ v).
eapply YZk;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye5h bound)].
refine(YlgH C root start(Y4V i upper)body inv price terminal Pay _ _ _ s Re M H(conj(rows_none _ _ _)(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl))))).
{ intros st n v r t k _ Mt Ht(Rows&_);exact(Back st v r t k Rows Mt Ht). }
intros st n v r u Here Map(Rows&idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye5g _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(Yhx _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(Yhx _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YeQ(idx+n2w 1)%w=YeQ idx+1).
{ apply(YO0 _ 1(YeQ bound));[exact Lt|].
assert(YeQ bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YeQ bound-YeQ(idx+n2w 1)%w);split;[rewrite Step;lia|split;[refine(rows_next _ _ _ _ _ _ _ Rows Test NZ _ Run _);[lia|auto]|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))]].
Qed.
  End Qdri.
Module Qdrj.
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
Import QU QT Qap QQ QN QbZ.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QxN.
Import Qll QJ QY Qe7 Qap Qbr Qar Qhz QaR Qpu.
Import Classical.
Import Qva QTU Qasa QaM Qfy QB8 QXC QcM Qac QdPi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKh QdPn.
Import HostMemory.
Import Qgf IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QGF Qdrf Qdrh Qdq7.
Local Abbreviation row_fee:=Qdra.row_fee.
Local Abbreviation YIT:=QdrZ.YIT.
Definition counted_price m tail:N:=YE YjD+(YE YTR+(YE YOb+(YE Y9w+ (1+((account_row_price+YE account_loop+(YE account_loop+row_fee)*m)+tail))))).
Import Qa5h QyP QxN Qbr Qhz QdoQ.
Lemma loop_arena {F}:@YaD2 F account_loop.
Proof. exact(Yv0 _ YauG account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition YlgJ:=Eval vm_compute in counted_price(YCw 24)wd_tail_cost.
Print YlgJ.
Local Opaque Qdra.row_fee QdrZ.YIT account_row_price.
Theorem builder_paid {F} root(start s:state 64 F):count_at_site root start YOb(strlit "aw") (YCw 24) ->YkMu root start 0 ->reached root start YjD s ->mapped s ->has_heap s ->YZ s ->YlgF 0 s ->Yd8 YIT s YjD YlgJ.
Proof.
intros Ac Out At M H A Known.
change YlgJ with(counted_price(YCw 24)wd_tail_cost);unfold counted_price.
pose proof(reached_root YjD s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YE YjD)with(YE(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTR))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTR in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(reached_trans _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YE YOb)with(YE(Dec(strlit "cap")One(Ye5y(strlit "aw"))Y9w))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YKc z _ acc m c Az Cz Vc)as ->.
rewrite YkwK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YZk YIT u _ _ _(Qdri.YlgI YIT account_row_price YjD s u(strlit "i")(strlit "cap")Ycz row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (YrG YIT _ _ _ _ YkwJ(Ydy _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(YlgB(dec_clock st)Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(reached_trans _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbB)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(loop_arena u q None Mu A Eq I)as Aq.
refine(QiX.Yz9 _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(Y0h _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkN4 root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End Qdrj.
Module Qdrk.
Import QaX QaCn.
Import Qe4 Qfy QVt QdJ5 Qgf QbY QdJ4 QdJ6 Qi2.
Import ProtectedGlobal Qaz QbZ.
Import Qa8 Qau QT QQ QN Qhl Qab QaT QJ Qaf QY Qeg.
Import SiteTracker.
Import Qit QaP.
Import Qac.
Import QG QbL QaM Qb4 Qti QuA QAt QD7 Q2f Qbq QhQ QfY.
Import Qa4 Qao FrameIterationWork QaH QaR.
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
Import Qaf Qab QaM QaX QaP Qau QaCn Qac.
Import QN QT QJ Qe4 Qfy QVt QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 QY FrameIterationWork QG.
Import QQ ProtectedGlobal Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QQ QN Qhl Qab QaT QJ Qaf QY.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import Qac.
Import QG QbL QaM.
Import Qb4.
  Import Qasa.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau QJ Qaf QQ Qac QY QbY Qab Qiz QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QaT Qau QJ Qeg.
Import alignment.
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
Import QN QT QQ QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7.
Import QaZ Qj7 Qa8 Qau QaT QaX QJ.
Import QeL Qb9M Qw1 QXO QdL4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL QdL9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXf QdPE QdL4 QdL9 QdXc QdXd QdXh QdQq QdQs QMw Qcq.
  Theorem YlgK {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->outer_entries x 0 ->YbY merge_program x union_code(union_allowance inner_limit).
Proof.
intros M At T Empty;pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Ykj7 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkjB x u L)|].
assert(Ns:YkjC site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|(y&Ry&_&Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Empty _ _(reached_trans _ _ _ _ _ _ Ry Re)Ev)as(n& -> &Le).
destruct(QeL.lreach_first _ _ _ _ Lw)as[(-> &_)|(p6&u6&E6&_)];[contradiction|].
assert(Z:n=n2w 0)by(rewrite<-(n2w_w2n n);f_equal;lia);subst n.
inversion E6;subst;match goal with H:eval _(Cmp _ _ _)=Some(ValWord ?w),W:?w<>_|-_=>apply W;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;injection H as<-;reflexivity end.
Qed.
Definition YlgL:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Lemma YlgM:priced_merge(union_allowance inner_limit)0=YlgL.
Proof. vm_compute;reflexivity. Qed.
Print YlgL.
Theorem YlgN {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya3 x bs pl rows n bo arr tx log builder ->Yql x ->Qb4.Ybr x merge_program YlgL.
Proof.
intros M A Tables Empty.
destruct(Ykzr x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykzy initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
rewrite<-YlgM.
exact(priced_merge_work x(union_allowance inner_limit)0(path_mapped _ _ _ _ M A) (YlgK initial x hp _ bs tx _ old fresh M A Top Zero)Zero).
Qed.
End Qdrk.
Module Qdrl.
Import Qcmm Qcin Qcml Qcmn QnI Qms QC9 QT2 Qcmo QM7 Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ Qat.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag.
Import QWd QYs.
Import QdB QFr.
Import Qcb QqU QRR QYa QQX Qnq QBv Qln QWW QVZ QBB Qsg QAN Qb2 QXX Qa8.
Import QMJ QUZ.
Import QeD Qas Qfy QG QJ4 Qau QaT Qae QYQ QN QT Qaf QJ QaP Qcz QbV Qao QY Qab Qeg Qcmm Qcin Qcml Qcmn QnI Qms QC9 QT2 Qcmo QM7 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg Qat.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qcb Qb2 QeD Qas Qfy QT QJ Qab QqU Qsg QQX QBv QRR QBB QJ4 QN Qau QG QAN Qcz QbV Qae QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QdB.
Import QFr QWd QUZ QYs QaT QUU Qtu Qsg QuC Qag Qaf QY Qab Qae Qau Qb2 QO2 QIw Qcoh Qd0a QJ4 QYQ QEX Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qfy Qdkh Qdke.
Import Qdq7 SiteTracker QJ4.
  Import Qc4E Qdq8 QuH Qb5x Qb2 Qat.
  Definition index_site {F}(y:state 64 F):Prop:=exists hp r buf,Yn y hp/\FLOOKUP(globals y)Ybw=Some(ValWord buf) /\w2n buf+64<=dimword 64/\ FLOOKUP(globals y)(Yag false)=Some(ValWord(Yq r)) /\Yau r=28/\YaD y hp r/\ forall c n,YV r c n ->YU c n buf 64.
Definition YlgO {F}(y:state 64 F):Prop:=YldN y/\index_site y.
Definition YlgP {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard Ycz first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(Ycz,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach Ycz(dec_clock hd)q y ->YlgO y.
Lemma YlgQ input ctxt s0 k(out en b first_head hd y:state 64 HostMemory.HostMemory)reserve bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X q w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybs b ->reached Ybs b(While outer_guard Ycz)first_head ->reached(While outer_guard Ycz)first_head(While outer_guard Ycz)hd ->eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->lreach Ycz(dec_clock hd)q y ->FLOOKUP(globals b)Ybw=Some(ValWord buf) ->w2n buf+64<=w2n tx ->YqO reserve y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->index_site y.
Proof.
intros D start Root Sys Build Visit Rh G Nz Ck Ly KB Hi Rx.
pose proof(reached_child _ _ _ _ _ _ Rh(while_body_run _ _ _ _ G Nz Ck))as It.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit It)(SiteTracker.Yaa _ _ _ _ Ly))as Path.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as Cb.
assert(Ky:FLOOKUP(globals y)Ybw=Some(ValWord buf)).
{ rewrite(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope Path));exact KB. }
destruct Rx as((_& (hp&segments&records&zones&old&fresh&index&H&_&_&_&_&_&_&Nm&Sz&_&Rd&_&Ap&_)) &_).
exists hp,index,buf;split;[exact H|split;[exact Ky|split;[pose proof(w2n_lt tx);lia|split;[exact Nm|split;[exact Sz|split;[exact Rd|]]]]]].
intros c n0 Seg;apply or_comm;exact(Ap buf 64 c n0(conj eq_refl eq_refl)Seg).
Qed.
Lemma YlgR {F} c(y:state 64 F):index_site(YdT c y) ->index_site y.
Proof.
intros(hp&r&buf&H&K&Fit&Nm&Sz&Rd&Ap);exists hp,r,buf.
split;[exact H|split;[exact K|split;[exact Fit|split;[exact Nm|split;[exact Sz|split;[|exact Ap]]]]]].
exact(YeuP(YdT c y)y eq_refl eq_refl eq_refl hp r Rd).
Qed.
End Qdrl.
Module Qdrm.
Import QXg Qwo QWN QXJ Qg7 QXp QaBb QYD Qc8 QmM Qai Qhl Qgv Qcz QY QjA Qj7 Qh7 Ql0 Qnx Qoi Qoj QnE Qd6 Qpc Qqz Qzl Qyr.
Import SiteTracker Qi7.
Import QJ Qaf Qac QeD Qeg Qab QaM Qag QT QU.
Import QaP ProtectedGlobal Qfk.
Import QcA QlP QaT.
Import Q0d Qcy QoL QUi Qa0 Qbl QaL QZ Qa8 Qau Qae QQ QayT QdVQ Qc6 QcM QdVL QdVM QdVR QdVT.
Import extra.
Import QdB QCh QBR Qdq9 QdqA QdqB Qkz QdkF Qay.
Import Qc49.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qc4G QW0 Qb6U QazL Qh1 QeD Qas Qkn Qfy QqP QZ QT Qag Qc4D Qb7X Qc4F QU Qan Qah QAG Qauu Qc4B Qc4O Qc4C Qc4A QdP QQ QcY Qac Qai Qd6 Qb8F Qaf QJ QaV Qab QcTO Qawh QY Qau QG Qay QaT QfQ Qcz QbV Qae QQd Qeg Qmk.
Import SiteTracker.
Import QbZt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 QaL Qae Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab Qac QU QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEL.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX Qai Qan QcY Qah QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QYj QX3 QcX QXj QVL QVv QeD Qeg QbV Qcz Qkn QEL Qai Qag QUq QGx Qfy QZX Qas QUS QZK QCN QZh QMw QZL.
Import alignment.
Import Qxu QZb QZY QUf QZZ QQd Qcy QcA QWZ Qay QdB Qf5 Qiy Qeu QjQ.
Import Qj7 QT QJ Qaf QU QY QZ Qar4 QaL Qarv QMw Qeg QWU QaT Qa0 QEL Qag Qfy QaM Qkn Qcz Qab QZh QGx QCN Qf9 Qe3 QdIZ QdQj.
Open Scope N_scope.
Import SiteTracker QbZt QdP Qh1 QaV Qdre QdqA Qdq7 QC1 Qqz QdVM QsK QVv.
Import Qc4E QeD Qdrg Qdrf Qdrl.
Open Scope N_scope.
  Definition YlgS {F}(y:state 64 F):Prop:=YlgA y/\index_site y.
Theorem YlgT input ctxt s0 k body en b first hd w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first ->Yj first=Yj b ->rows_from outer_guard Ycz first hd ->Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->forall wg r0 v0,eval hd outer_guard=Some(ValWord wg) ->wg<>n2w 0 ->clock hd<>0 ->evaluate(Ycz,dec_clock hd)=(r0,v0) ->(r0=None \/r0=Some panSem.Continue) ->lower<=clock v0 ->forall q y,lreach Ycz(dec_clock hd)q y ->YlgS y.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Rows Group Pin Catalog NibFloor SpongeFloor wg r0 v0 Gg Nzg Ckg Evg Contg Late qz yz Lb.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YJ _ _ C _ _ B)as Cb.
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybq en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yj b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YSq en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y9p en bo arr idx w W(YMH input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya3 y bs pl rows n bo arr tx log builder/\Ywf y tx pins/\ YSq y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Writers:forall x,reached Ybs b Ycz x ->Q(Yj x) ->YkNk lower Ycz x Q(YuJ YPi)).
{ intros x It Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBC b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold YuJ in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Yp2 h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymr result top bs pl rows n bo arr tx log builder more rs zs/\ Ya3 result bs pl rows n bo arr tx log builder/\ Yrr result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFE tx cell pins a ->memory result a=memory u a) /\YMa u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMH input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeBo u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBP input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBe u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(Ykzg input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YPi map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yst).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yst List.In];tauto. }
refine(YeCp start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yac _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDO start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9r x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya9 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4V u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9e h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDP h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
assert(Step:forall x out r,reached Ybs b Ycz x ->evaluate(Ycz,x)=(r,out) ->YYG r ->lower<=clock out ->Q(Yj x) ->Q(Yj out)).
{ intros x out r It Body Good Time Init;pose proof(YJ _ _ Cb _ _ It)as Cx.
exact(checked_timed_frame lower Ycz x Q Cx(fun _=>false)account_scan_writer(timed_account_calls lower _ x Q Cx(Writers x It Init))ltac:(intros q0 X;discriminate X)Ycz writers_checked x out r(reached_root _ _)Body Good Time Init). }
set(scan_loop:=While outer_guard Ycz)in*.
assert(Prefix:forall a c,rows_from a c first hd ->lower<=clock hd ->a=outer_guard ->c=Ycz ->Q(Yj hd) /\reached scan_loop first scan_loop hd).
{ clear Rows Gg Ckg Evg Late Lb;intros a c Rs;induction Rs as[|x y' r w1 Rs IH G Nz Ck B1 Cont];intros Cut -> ->;[exact(conj Start(reached_root _ _))|].
pose proof(evaluate_clock _ _ _ _ B1)as Tick;change(clock(dec_clock x))with(clock x-1)in Tick.
destruct(IH ltac:(lia)eq_refl eq_refl)as(Ix&Rx).
assert(It:reached scan_loop first Ycz(dec_clock x))by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
split;[|eapply reached_child;[exact Rx|exact(while_next_run _ _ _ _ _ _ G Nz Ck B1 Cont)]].
exact(Step(dec_clock x)y' r(reached_trans _ _ _ _ _ _ Here It)B1 ltac:(destruct Cont as[-> | ->];exact Logic.I)Cut Ix). }
pose proof(evaluate_clock _ _ _ _ Evg)as Tick;change(clock(dec_clock hd))with(clock hd-1)in Tick.
destruct(Prefix _ _ Rows ltac:(lia)eq_refl eq_refl)as(Ih&Rh).
set(x:=dec_clock hd)in*.
assert(It:reached scan_loop first Ycz x)by(eapply reached_child;[exact Rh|exact(while_body_run _ _ _ _ Gg Nzg Ckg)]).
pose proof(reached_trans _ _ _ _ _ _ Here It)as Ax.
pose proof(YJ _ _ Cb _ _ Ax)as Cx.
assert(TimeAll:forall p u,reached Ycz x p u ->lower<=clock(snd(evaluate(p,u)))).
{ intros p u R;pose proof(YaP _ _ _ _ R)as T;rewrite Evg in T;cbn[snd]in T;lia. }
pose proof(timed_account_calls lower _ x Q Cx(Writers x Ax Ih))as Timed.
assert(Calls:YlF Ycz x Q account_scan_writer).
{ intros site caller f args cmd ls rt At0 Call Allowed Enter z v Run Prev.
pose proof(YeX Ycz x site caller f args cmd ls rt(Yaa _ _ _ _ At0)Call Enter)as In0.
destruct Enter as(vs&_&Look&_);rewrite(Ydb _ _ _ _ Cx At0)in Look.
pose proof(TimeAll _ _ In0)as T;rewrite Run in T;cbn[snd]in T.
exact(Timed f vs cmd ls rt Allowed Look _ z v In0 Run T Prev). }
assert(Qy:Q(Yj yz)).
{ destruct(YgTg Ycz x Q Cx(fun _=>false)account_scan_writer Calls(fun p Bad=>ltac:(discriminate Bad))writers_checked Ih qz yz Lb)as[(Py&_)|(p' &y' &Bad&_)];[exact Py|discriminate Bad]. }
pose proof(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ Ax(Yaa _ _ _ _ Lb)))as Ay.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ ToMerge Ay))as My.
destruct Qy as(Gy&_&_&_&Catalogy).
change(Ya3 yz bs pl rows n bo arr tx log builder)in Gy.
destruct(withdrawal_scan_catalog_frame(Yj yz)yz bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId yz))Catalogy)as(hp&segments&records&zones&Dir&_).
split;[split;[|split]|].
- destruct Dir as(_&Acc&_&_&Index&Lists).
assert(Ix:YZg yz hp directory segments records).
{ destruct Index as[Empty|(Owned&Rws)];[left;exact Empty|right;split;[exact Owned|]].
refine(Ybn7 yz directory _ _ _ _ Rws).
intros v Fv;exact(Fv yz(fun _ _ _ _ _=>eq_refl)). }
exists directory,records;split;[exact Acc|split;[exact(Yl7c yz hp directory _ _ My Ix)|split]].
+destruct Ix as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rws)];[left;exact Empty|exact(Ybn5 yz directory hp 20 24 _ _ Owned Rws)].
+intros ad Rad k1.
destruct(catalog_lists _ _ _ _ _ Lists ad Rad k1)as(l&data&used&cap&Fld&Vec&Used&_&_&_&Before1&Span&_).
exists l,used;split;[exact Fld|exists data,cap;exact(conj Vec(conj Used(conj Before1 Span)))].
- destruct(YMH input ctxt s0 k body _ yz D Root(reached_trans _ _ _ _ _ _ At Ay))as(bs' &Name&Key).
pose proof Gy as(hq&_&_&_&_&_&_&_&BsU&_).
change(FLOOKUP(globals yz)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
exact(Ylg4 yz bs pl rows n bo arr tx log builder Gy(conj KeyLow KeyEnd)Key).
- destruct Gy as(hq&_&_&Hq&Al&_);exact(ex_intro _ hq(conj Hq Al)).
- destruct(withdrawal_scan_catalog_frame(Yj yz)yz bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId yz))Catalogy)as(hr&sg&rc&zn&Dr&_&Ix&_).
destruct Gy as(hq&old1&fresh1&Hq&_&_&_&_&_&_&Bl1&Tx1&_&Gr1&_).
destruct(Ix hq old1 fresh1 Hq Bl1 Tx1 Gr1)as(r1&Nm1&Sz1&_&Rd1&_&Ap1&_).
assert(Ky:FLOOKUP(globals yz)Ybw=Some(ValWord buf)).
{ assert(KBb:FLOOKUP(globals b)Ybw=Some(ValWord buf))by(change(FLOOKUP(globals(Yj b))Ybw=Some(ValWord buf));rewrite B0;exact KB).
rewrite(proj2(Yai _ _(proj1 builder_key_checks)Ybs b _ _ Cb account_scan_key_scope(reached_trans _ _ _ _ _ _ Ax(Yaa _ _ _ _ Lb))));exact KBb. }
exists hq,r1,buf;split;[exact Hq|split;[exact Ky|split;[pose proof(w2n_lt tx);lia|split;[exact Nm1|split;[exact Sz1|split;[exact Rd1|]]]]]].
intros c0 n0 Seg;apply or_comm;exact(Ap1 buf 64 c0 n0(conj eq_refl eq_refl)Seg).
Qed.
End Qdrm.
Module Qdrn.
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
Import QT QN QJ QbY Qc7 QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QaJ QbY Qiz Qas QHm QaM QG QT QN QJ Qaf Qoz QTO QaP QcE Qhl Qeg Qhx Qj7 QY QBa QaH Qab Qaw Qao Qfv.
Import finite_map alist.
Import QT Qq7 Qaf QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz Qaf QaM QbM QJ QN QG Q1f Qtu QC9 Qms QzX QF0 Qaw QY QNr QL1 QaJ QfQ QAF Qfy QXC QaT Qau QdIW QCC QdIi QcO Qic QbS QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qaw QcE Qb7 Qe4 QaJ QbS Qfy QcK QcL Qgf QuH Qxp QdJ2.
Import panSem.
Import panProps.
Import QT QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QXC QcM QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qxp QdJ2 QdJ0 QdIz QdIw QcL QcK QeT Qdk QdQ1 QdTc QdTd Qdkn.
Import SiteTracker QuH.
Import Qdq7 Qdrc Qdrd QY QG Qfy QXC Qab QdIW QdJ1 QdPn QdQ0 QN QT QJ Qaf.
Import Parameters.
Import QG QY Qaw.
Import option.
Import Qas Qt8.
Import alist.
Import ffi.
Import QLe.
Import QYL.
Import QZl SiteTracker QdEO.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG QbY QN QT Qaf QJ QaJ QdB Qab QaP QEL Qau Qit Qas QG QY Qa8 QaT QDz Qq7.
Import Qt8 QPS QZ2 QVi QdFv QdEP Qic QY QcO QdFj QdEk QOZ QdQm QdQn QdQl QdQo QdIi QdIW Qaf QdSI QdSJ QdSK QdSM Qab QMw QdPn QXC Qfy.
Import SiteTracker QuH.
Import QEL QdQi Qdrd Qdq7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Import Qdrh Qdrl Qdrm.
  Definition YlgU {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard Ycz first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(Ycz,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach Ycz(dec_clock hd)q y ->YlgS y.
Definition YlgV {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YjD s(While outer_guard Ycz)u ->Yj u=Yj s ->YlgU lower u.
Lemma YlgW {F} c(y:state 64 F):YlgS(YdT c y) ->YlgS y.
Proof. intros(A&B);exact(conj(YlgG c y A)(YlgR c y B)). Qed.
Lemma YlgX {F} c(s:state 64 F):YlgV c(YdT c s) ->YlgV 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(YlgW c).
refine(H(YdT c u)(Yi4 c _ _ _ _ R)E(YdT c hd)(more_rows c _ _ _ _ Rows)w r(YdT c v)_ Nz _ _ Cont _ q _ _).
- unfold YdT;rewrite eval_set_clock;exact G.
- unfold YdT;cbn;lia.
- rewrite YkN8 by exact Ck;apply YZ6;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold YdT;cbn;lia.
- rewrite YkN8 by exact Ck;exact(Ylfu c _ _ _ _ L).
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem YlgY:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)wb sys ->reached wb sys YjD s ->YlgV 0 s).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R1;pose proof(Yi4 2 _ _ _ _ At)as R2.
apply(YlgX 2 s);change(YdT 2(set_clock k s0))with(set_clock(k+2)s0)in R1.
set(sys1:=YdT 2 sys)in*;set(s1:=YdT 2 s)in*.
intros fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:2<=clock fh)by(pose proof(YldK _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
destruct(YlgC sys1 s1(YJ _ _(proj1 M)_ _ R1)R2)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YlgD input ctxt s0(k+2)(0+1)sys1 inc D U1 P1 Seeds Txs R1 Route ltac:(lia))as(body&idx&w&buf&pins&directory&floor&bo&arr&pl&rows&n&nib&cell&Rb&To&Low&Sp&NibC&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
exact(YlgT input ctxt s0(k+2)body inc b fh hd w pl rows n bo arr idx buf cell pins nib(0+1)directory floor D Rb To W KB Arr Al Hi Low Sp Nib NibC Off U1 P1 Build Frame Visit Entry Rs Group Pin Catalog NibFloor SpongeFloor ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End Facts.
End Qdrn.
Module Qdro.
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
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR Qpg QbZ.
Import Qc6 QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap Qaz QZ Qa6 QuX QbZ Qab.
Import QU QLX QtK.
Import Qc6 QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QZ QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 QU Qaz QbZ Qap QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 QZ Qgz Qcu QAx Qao QaX Qbq Qbz Qab QuC QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx QT Qkt QU Qex Qa4 QaP QQ QdL QHs QI6 QBb QBE Qgk Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN QaH Qap Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qdu Qc6 QcM Qmi.
Import QtK QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import Qap QN QT QU QQ QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Import QdkS QZR Q0C Q2y Q2N.
Import Qkz Qnf QAW.
Import QdkF QdqH QdqI QSF QmS.
Import QdqJ.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QU QQ QJ Qab QnN QN QaT QaK Qau Qkz Qnf QZ QSF QW0 QAW QnJ QiX Qfb QdL.
Import QcF QBw QaC Qat QmS QdqK QOB.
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
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR Qpg QbZ.
Import Qc6 QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap Qaz QZ Qa6 QuX QbZ Qab.
Import QU QLX QtK.
Import Qc6 QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QZ QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 QU Qaz QbZ Qap QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 QZ Qgz Qcu QAx Qao QaX Qbq Qbz Qab QuC QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx QT Qkt QU Qex Qa4 QaP QQ QdL QHs QI6 QBb QBE Qgk Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN QaH Qap Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qdu Qc6 QcM Qmi.
Import QtK QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import Qap QN QT QU QQ QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Import QdkS QZR Q0C Q2y Q2N.
Import Qkz Qnf QAW.
Import QdkF QdqH QdqI QSF QmS.
Import QdqJ QdqK QdqM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdqN QdqW Qkz Qnf QAW QJ Qfb Qga.
Import QaK QaC Qg7 QW3 QnJ.
  Definition lean_rate:N:=1600000000000.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition call_plan:list(mlstring*list rng):=[(strlit "sk_make",[top;top]);(strlit "ws_get_code",[top])].
Definition call_table:list YbP:=fold_live lean_rate(op_rows decoder_rows)op_loops[]200 call_plan[set_only_row].
Definition part_walk p:option N:=lwalk lean_rate(op_rows decoder_rows)op_loops[]call_table 200[]p.
Definition eq_walk:option N:=option_map fst(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YE getc+(eq_fee+((1+(if1_fee+ (YE(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUj.get_60+ (1+(if2_fee+(1+((YE block_get+(QdUj.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbP:=(strlit "get_code",([top;top],code_fee)).
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yam e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.Yhb s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(QgY.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QCO.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcD lean_rate(set_locals ls(dec_clock u))b QdUj.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.Yhb u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,QbU.Yaj;right;split;reflexivity).
assert(In0:YC fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qayq.YeV6 en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUj.YXh lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbW walk awalk lwalk fold_live op_rows op_loops YeL Ygn grow low_base low_mid low_high few_paid Ynk.
Lemma low_set_row {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->Yby lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(QSF.YkcP lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma call_table_hold {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->List.Forall(Yby lean_rate root start)call_table.
Proof.
intro Sets;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start decoder_rows(decoder_given root start))|apply op_loops_hold|constructor|].
constructor;[exact(low_set_row root start Sets)|constructor].
Qed.
Local Opaque call_table.
Theorem code_call_alive {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Yby lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcD lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(Yjx _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcD _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Yd0 _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YDi lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGk root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YjP;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUj.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxp;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YjP;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUj.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YjP.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YjP;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Import IRPreSettled.
Local Opaque op_rows.
  Lemma memeq_three {F}(root:prog 64)(start:state 64 F)a b w:w2n w=32 ->returned root start 0 lean_rate(strlit "memeq")[Var Local a;Var Local b;panLang.Const w]eq_fee.
Proof.
intros Wd s body ls rt z v j R M H En B J.
assert(w=n2w 32)as ->by(rewrite<-Wd,n2w_w2n;reflexivity).
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
assert(Tq:exists ret,op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]=Some(eq_fee,ret)).
{ pose proof parts_checked as K;apply andb_true_iff in K as(K&_);apply same_as_eq in K;unfold eq_walk in K.
destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|];[|discriminate K];cbn in K;injection K as ->;exists ret;reflexivity. }
destruct Tq as(ret&Tq).
assert(Le:j<=eq_fee).
{ refine(proj1(YGk root start(op_rows decoder_rows)(op_rows_hold root start decoder_rows(decoder_given root start))(strlit "memeq")_ eq_fee ret _ vs body ls rt s[]_ z j _ R M(knows_none _ s)eq_refl V L B _ J));[|discriminate].
exact Tq. }
assert(body=Yh guestFn_memeq)as ->.
{ assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "memeq"))=Some(Yh guestFn_memeq))by(vm_compute;reflexivity).
unfold lookup_code in L;destruct(FLOOKUP Yi(strlit "memeq"))as[[ps[b0 r0]]|];[|discriminate L];cbn in D;injection D as ->.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _;reflexivity. }
destruct(Yew(Yh guestFn_memeq)(set_locals ls(dec_clock s))z _ ltac:(vm_compute;reflexivity)M H B eq_refl)as(Rz&Hz).
split;[change(room(set_locals ls(dec_clock s)))with(room s)in Rz;nia|exact Hz].
Qed.
End Qdro.
Module Qdrp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR Qbt Qap Qbf QbQ QcM Qc6.
Import panProps.
Import QbZ QdIm QdKb QdY1.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some YkeL.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaN capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=YkeA) ->@Yb7 F YE p 150.
Proof.
intros D.
assert(Q:exists n,Ydp(YaN capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(Yeg _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb7 F YE leaf_body leaf_cost.
Proof.
refine(YBK _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply YkeM with(p:=nonce_step);[exact YkeJ|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply YkeM with(p:=YkeA);[exact YkeK|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End Qdrp.
Module Qdrq.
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
Import Qau Qa8 QaP QaM QJ Qab Qxb Qiz.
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
Import Qtu Qms QzX QL1 QSO QuD.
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
Import QN QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QN QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP Qr0 QaR.
Import QaX Q4l QVe Qb11 QdOi QdOj QJ Qaz QcM Qw3 QDw QdOk QbZ.
Import finite_map alist.
Import QcM QDw QdVt.
Import QdhG Qkz QiX Qnf Qfb.
Import Qdiw Qdix Qlx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition erase_given:=[set_row].
Definition erase_table:=known(Qdhn.wd_map erase_given)sharp_rows.
Definition erase_loops:=QdbC.op_loops.
Definition erase_rows:=Eval vm_compute in Ygn 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdiu.ds_row].
Print erase_rows.
Definition walk_fee p:N:=match awalk 12 erase_table erase_loops[]erase_rows 200[]p with Some n=>n|None=>0 end.
Definition call_fee:N:=Eval vm_compute in walk_fee Qdix.YlTL.
Definition rest_fee:N:=Eval vm_compute in walk_fee Qdix.YlTM.
Print call_fee.
Print rest_fee.
Definition miss_rows:=(strlit "record_pre_state_read",record_fee)::(strlit "decode_account_from_leaf",Qdrp.leaf_cost)::set_row::Qdhf.decoder_rows.
Definition miss_fee:N:=Eval vm_compute in match Qdhn.wd_cost miss_rows Yl9K with Some n=>n|None=>0 end.
Print miss_fee.
Lemma call_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Qdix.YlTL=Some call_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Qdix.YlTM=Some rest_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_checked:Ygn 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdiu.ds_row]=erase_rows.
Proof. vm_compute;reflexivity. Qed.
Lemma miss_checked:Qdhn.wd_cost miss_rows Yl9K=Some miss_fee.
Proof. vm_compute;reflexivity. Qed.
Definition spare:N:=10^12.
Definition least_rate:N:=1500000000000.
Lemma YlgZ:call_fee+YlTB+rest_fee+30+spare+12*56<=least_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma Ylga:call_fee+miss_fee+rest_fee+30+spare+12*112<=least_rate*112.
Proof. vm_compute;discriminate. Qed.
End Qdrq.
Module Qdrr.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qxb Qiz.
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
Import Qic Qtu QC9 Qms QzX QF0 QL1 QfQ QAF Qp9 QOY Qt9 QSO QuD QkT.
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
Import QN QQ QaM Qp9 QcO QJ Qab QV6 Qt9 QOY Qic Qtu QfQ Q7K Q45 QIg QCd QuD QkT Qd3i Qd3h Qd3Z QSY QUJ QdC7 Qfa.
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
Import Q7v Q2P QK4 Qc3c QkT QUT Q6g QcvA QSY.
Import Qbs QFk QaP QdB QQ QN QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 Qic QUJ QdOe QdOi QdOj QJ Qap Qaz Qc6 QcM Qw3 QDw QdOk QbZ.
Import finite_map alist.
Import Qbt Qap QQ Qc6 QcM QDw QdVt.
Import QdhG Qkz QiX Qnf Qfb Qkw.
Import Qdiw Qdix Qdiy Qlx Qn1 Qga.
Import Qdrq QkI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation Erase:=Yl9L.
Lemma Ylgb {F}:@Yb7 F YE(Yh guestFn_record_pre_state_read)record_fee.
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(ps,(Yh guestFn_record_pre_state_read,sh)))by(eexists _,_;vm_compute;reflexivity).
destruct D as(ps&sh&D);refine(YlSN F _ _ _ _ _ D _);vm_compute;reflexivity.
Qed.
Section Swept.
Context(s:state 64 HostMemory.HostMemory).
Hypothesis M:mapped s.
Hypothesis H:has_heap s.
Hypothesis Quick:QdTs.cheap_destroys Erase s.
Lemma given_rows:List.Forall(Ya0 Erase s)erase_given.
Proof.
constructor;[|constructor].
refine(YdM Erase s "htab_set" _ _ _(Ydy _ _ _ _(QdVI.YUT _)));vm_compute;reflexivity.
Qed.
Lemma Ylgc:forall f args out,erase_table f args=Some out ->YvU Erase s f args out.
Proof. exact(YkVC Erase s YoV(Qdhn.wd_map erase_given)sharp_rows YGd(Qdhn.wd_env_ok Erase s erase_given given_rows) (YP8 _)). Qed.
Lemma rows_alive:List.Forall(Yby 12 Erase s)erase_rows.
Proof.
rewrite<-rows_checked;apply YOv;[exact Ylgc|exact(QdbC.op_loops_hold Erase s)|constructor|].
constructor;[|constructor];exact(Qdiu.ds_row_alive 12 Erase s ltac:(discriminate)Quick).
Qed.
Lemma walked p n(u:state 64 HostMemory.HostMemory):awalk 12 erase_table erase_loops[]erase_rows 200[]p=Some n ->reached Erase s p u ->mapped u ->has_heap u ->YcD 12 u p n.
Proof.
intros Q R Mu Hu.
exact(YkaC 12 erase_table erase_loops[]erase_rows Erase s Ylgc(QdbC.op_loops_hold Erase s) (List.Forall_nil _)rows_alive 200 p[]n u Q R Mu Hu(knows_none _ u)).
Qed.
Lemma miss_reached:YbY Erase s Yl9K miss_fee.
Proof.
refine(Qdhn.wd_cost_sound Erase s miss_rows Yl9K miss_fee _ miss_checked).
constructor;[|constructor;[|constructor;[|apply Qdhf.decoder_given]]].
- refine(YdM Erase s "record_pre_state_read" _ _ _(Ydy _ _ _ _ Ylgb));vm_compute;reflexivity.
- refine(YdM Erase s "decode_account_from_leaf" _ _ _(Ydy _ _ _ _(@Qdrp.account_price _)));vm_compute;reflexivity.
- refine(YdM Erase s "htab_set" _ _ _(Ydy _ _ _ _(QdVI.YUT _)));vm_compute;reflexivity.
Qed.
End Swept.
Theorem Ylgd(s z:state 64 HostMemory.HostMemory)v k:mapped s ->has_heap s ->QdTs.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YE Erase s=Some k ->k+spare+least_rate*room z<=least_rate*room s/\room z<=room s.
Proof.
intros M H Quick E W.
assert(Shape:exists a2,Erase=Seq YlTL(DecCall(strlit "a")One(strlit "get_account")a2 YlTM) /\ (forall q,YE(DecCall(strlit "a")One(strlit "get_account")a2 q:prog 64)<=20) /\(exists a1,YlTL=panLang.Call(Some(None,None)) (strlit "destroy_storage")a1))by(eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|eexists;vm_compute;reflexivity]]).
destruct Shape as(a2&Shape&Sa& (a1&Call1)).
pose proof(reached_root Erase s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
set(tail:=DecCall _ _ _ a2 YlTM)in*.
destruct(seq_split _ _ _ _ _ _ E W)as[(u&j1&j2&E1&J1&E2&J2& ->)|(E1&_)].
2:{ exfalso;rewrite Call1 in E1;destruct(Yl9E _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
clear E W;rename E2 into E.
pose proof(walked s Quick YlTL call_fee s call_checked(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ s))M H _ _ _ E1 ltac:(discriminate)J1 eq_refl)as(P1&Hu).
pose proof(YI _ _ _ _ E1 M)as Mu.
assert(Rt:reached Erase s tail u)by exact(reached_child _ _ _ _ _ _ Root(seq_right_run _ _ s u E1)).
unfold tail in E,J2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work j2 J2)as(jg&jr&Jg&Jr& ->).
pose proof(Yl9J u _ _ body ls rt Yl9K Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
assert(Rg:reached Erase s Yl9K(set_locals ls(dec_clock u)))by exact(reached_child _ _ _ _ _ _ Rt(bound_run _ _ _ _ _ u _ ls rt En)).
pose proof(miss_reached s _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(YlTK _ x w jg Me Hu B Jg)as Sp;change(room(set_locals ls(dec_clock u)))with(room u)in Sp.
destruct(Yew Yl9K _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(walked s Quick YlTM rest_fee en rest_checked(reached_child _ _ _ _ _ _ Rt Step)Mx Hx _ _ _ Q ltac:(discriminate)Jr eq_refl)as(P2&_).
pose proof(YlTP en y v Mx Hx Q)as Take.
pose proof(Yew YlTL s u _ ltac:(vm_compute;reflexivity)M H E1 eq_refl)as(R1&_).
pose proof(Sa YlTM)as Sb.
rewrite(Yl9H y z T).
pose proof YlgZ as A1;pose proof Ylga as A2.
unfold tail in*;clear -P1 P2 Miss Sp Take R1 R2 Sb A1 A2.
set(st:=YE _)in*;clearbody st.
unfold least_rate in*;destruct Sp as[Sp|Sp];split;lia.
Qed.
Theorem erase_paid C(s z:state 64 HostMemory.HostMemory)v k:least_rate<=C ->mapped s ->has_heap s ->QdTs.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YE Erase s=Some k ->k+spare+C*room z<=C*room s.
Proof. intros Le M H Quick E W;destruct(Ylgd s z v k M H Quick E W)as(X&Y);clear -Le X Y;nia. Qed.
End Qdrr.
Module Qdrs.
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
Import QN QT Qbb QfR QaP QJ Qeg Qab QaM.
Import words alignment.
Import Qau Qa8.
Import QaP ProtectedGlobal.
Import Qbt Qap Qaz QT QN QdL QaR Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6.
Import alignment.
Import QJ QN QT Qbs QaH QaX QaT Qhf QbY Qab Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qap Qaz QbZ QaP Qas Qt8.
Import SiteTracker QanY.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qbt QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas Qau Qbs QN QT QJ QaX QaT Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QaX.
Import QNp Qb0x QaH QfG QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qaz Qap Qbs QhS QcYL QcYM QT QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Qas Qou Q0Q Qlr Qha QiW QcO QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ Qig QcZC.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qbt.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT Qao QN Qap Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 Q8K QRo Q4E QbRR Qgx Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QfG QaH QJ Qa4 Qap Qaz QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qbt Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qap Qaz QaX QT Qo3 QaMd QzF QCF Qcu QAx QbLV QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb QN.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj Qab Qgk Qfs Ql8 Qgx Qa3 Qbq Qap Qaz QaR QjW Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QmJ QSN.
Import FrameIterationWork Qa4 QaR QhQ QoF Qrb.
Import Qqn QoQ Qha Qaz Qbz Qa3 Qap QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu.
Import BBCopy.
Import QoV Qou Qhn Qbq Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB.
Import QcHv Qiz.
Import QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QdB Qab QaP QT QJ QN QEL Qau Qit Qas QaT Qt8 QPS QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QaH.
Import QSO QbY QXe QPX Qcq4 Qtu.
Import QQG Qcq9 QJ QN QT QbY Qiz.
Import Qcq2 QaX.
Import QaYk.
Import Qc3Q.
Import QaZQ QaY3.
Import Qc3G QQG.
Import Qa8.
Import QcF QaP QEL Qc7 QkC QdB Qq7 QJ Qab QN QT QaT Qau QdDs QqP Qcq4 QPX Qcq3 QcO QdDy QdDd QdDe.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker QXe.
Import QzX Qtu QdDY QaM QdDr QdDw QdE0 QdEO QdEk QdFg.
Import Qau.
Import QaR Qe7 QT QN Qbt QdX Qgf Qap Qaz QJ QbZ QaT Qau QcIv QcIz QdEk QcJZ.
Import SiteTracker QdDY.
Import QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH QT QN.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QDw Qaz QbZ QaR Qap.
Import Qbt IRPreSettled.
Import Qpu QaT.
Import Q0d Qa8 Qau QcM QdVL QdVM QdVS.
Import extra.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qbt Qap Qaz.
Import string.
Import mlstring.
Import Ast.
Import Qbt Qap Qaz QT.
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
Import QN QT.
Import Qap Qaz Qbt FrameIterationWork QJ QbZ.
Import QaM QdX Qfb QxI Qik Qga Qoe QdJH Qgf.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcM Qw3 QbZ QDw.
Import IRPreSettled QdKg Qdq3 Qfb Qga QdJH.
Import Qfy.
Import IRPreSettled QdVL.
Import QdVT QdrZ QaT Qau.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation Yh3:=(Yh guestFn_idx_start_account).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition least_rate:N:=1600000000000.
Definition Ylge:state2:=((((fst accounted|+ (strlit "decode_account_from_leaf",Qdrp.leaf_cost)) |+ (strlit "ws_account_leaf",QdYQ.leaf_steps)) |+ (strlit "record_pre_state_read",QdhG.record_fee)) |+ (strlit "htab_set",QdVI.YLk),snd accounted).
Lemma Ylgf:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "decode_account_from_leaf"))=Some Qdrp.leaf_body.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylgg:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "record_pre_state_read"))=Some(Yh guestFn_record_pre_state_read).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylgh:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set).
Proof. vm_compute;reflexivity. Qed.
Local Opaque accounted Qdrp.leaf_cost QdYQ.leaf_steps Qdrp.leaf_body QdhG.record_fee QdVI.YLk.
Lemma Ylgi {F}(a:state2)f1 f2 f3 f4 p1 p2 p3 p4 n1 n2 n3 n4:good F a ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f1)=Some p1 ->@Yb7 F YE p1 n1 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f2)=Some p2 ->@Yb7 F YE p2 n2 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f3)=Some p3 ->@Yb7 F YE p3 n3 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f4)=Some p4 ->@Yb7 F YE p4 n4 ->good F((((fst a|+ (f1,n1)) |+ (f2,n2)) |+ (f3,n3)) |+ (f4,n4),snd a).
Proof.
intros(Env&All)D1 B1 D2 B2 D3 B3 D4 B4.
exact(conj(YlfS _ _ _ _(YlfS _ _ _ _(YlfS _ _ _ _(YlfS _ _ _ _ Env D1 B1)D2 B2)D3 B3)D4 B4)All).
Qed.
Lemma Ylgj F:good F Ylge.
Proof.
exact(Ylgi accounted(strlit "decode_account_from_leaf")(strlit "ws_account_leaf")(strlit "record_pre_state_read")(strlit "htab_set")Qdrp.leaf_body(Yh guestFn_ws_account_leaf)(Yh guestFn_record_pre_state_read)(Yh guestFn_htab_set)Qdrp.leaf_cost QdYQ.leaf_steps QdhG.record_fee QdVI.YLk(accounted_good F)Ylgf(@Qdrp.account_price F)YlfR(QdYQ.Y5W F)Ylgg(@Qdrr.Ylgb F)Ylgh(QdVI.YUT F)).
Qed.
Definition Ylgk:state2:=List.fold_left(Ykgy trial_text)YlfV Ylge.
Lemma Ylgl F:good F Ylgk.
Proof. unfold Ylgk;apply(Ykh0 F _(trial_text_ok F)),Ylgj. Qed.
Definition lean_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YKs trial_text Ylgk 60 p[])else None.
Definition start_quote:=Eval vm_compute in lean_quote Yh3.
Definition Ylgm:N:=Eval vm_compute in match start_quote with Some n=>n|None=>0 end.
Print Ylgm.
Lemma Ylgn:lean_quote Yh3=Some Ylgm.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylgo:Ylgm<=least_rate*80.
Proof. vm_compute;discriminate. Qed.
Local Opaque Ylgk.
Lemma Ylgp {F} root(start:state 64 F)p n:lean_quote p=Some n ->Ybv 0 root start p n.
Proof.
unfold lean_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YKs _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YrG _ _ _ _ _ Fl),Ydy;intros s r t k M E Nt W;destruct(Ylgl F)as(Nm&All).
exact(proj1(cost_sound(known(fst Ylgk)(snd Ylgk))_ 60 p s[]o(known_ok F(fst Ylgk)(snd Ylgk)Nm All)(Ykgx F trial_text 60(fst Ylgk)(snd Ylgk)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
End Qdrs.
Module Qdrt.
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
Import QN QT QU Qbb QfR QaP QQ QJ Q8G QeD Qeg Qab Qat QaM.
Import words alignment.
Import Qau Qat Qa8 Qag.
Import Q8G QaP ProtectedGlobal.
Import QQ Qaz QT QU QN QdL QaR Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6 Qa2x.
Import alignment.
Import QG Qag QQ QJ QN QT QU Qbs QaH QaX QaT Qhf QbY Qab Qau Qfw Qa8 Qat QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qev.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas QQw Qat Qau Qbs QN QT QJ Qag QU QG QQ QaX QaT Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import QNp QY2 Qb0x QQ QaH QfG QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau QU Qaz Qbs QhS QcYL QcYM QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qb2 Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QeD QqU Qnq Q8M Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qat Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qev.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb Qag QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT QU Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI Qwf.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qat Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e Qbis Qb2 QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab QU.
Import Qao FrameIterationWork.
Import Qex Qag Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qev Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qlp Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN Qat.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ Qag QU.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QN QgU QG QkT.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qpe Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QnM QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qaz Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB Q8f.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6g QUT.
Import Qcpi QsN Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qb2 Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QdB Qab QaP QT Qag QU QQ QJ QN QEL Qau Qat Qit Qas QG QaT QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QeD QaH.
Import QrT Q9k Q6Q Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QG QJ QN QT QU QQ QbY Qiz.
Import Q0S Qcq2 QaX.
Import QaYk.
Import Qc3Q.
Import QaZQ QaY3.
Import Qc3G QQG.
Import Qa8.
Import QcF QaP QU QEL Qc7 QkC QdB Qb2 Qq7 QJ Qab QQ QG QN QT QaT QcvB QcvD QctM QF0 Q6Q Q2P Qau QdDs Qc3V QqP QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy Qat ProtectedGlobal.
Import SiteTracker Q9z QrT QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz QaM QdDr QdDv QdDw QdE0 QdE1 QdDu Qag QdEO QdEk QdFg.
Import QdFk QdBi Qau.
Import QaR Qe7 QU QT QN QQ QdX Qgf QzV Qaz QJ QbZ QaT Qau QcIv QcIz QdEk QcJZ QRi.
Import SiteTracker QdDY QdFk.
Import QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH QU QT QN.
Import QuK Qqo Qi2 Qe4 Qev QJ Qe7 Qhz Qag QDw Qaz QbZ QaR.
Import IRPreSettled.
Import Qpu Qat QaT.
Import Q0d QUi Qa8 Qau Qb2 QQ Q3M Q8G Qb5x Qc6 QcM QEp QdVL QdVM QdVS.
Import extra.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Import SourceSemantics.
Import QRi Qaz.
Import string.
Import mlstring.
Import Ast.
Import QRi Qaz QT.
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
Import QN QT.
Import QQ Qaz FrameIterationWork QJ QbZ.
Import QaM QU QdX Qfb Qik Qga Qoe QdJH Qgf.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qc6 QcM Qw3 QbZ QDw.
Import QEp IRPreSettled QdKg Qfb Qga QdJH.
Import Qdkq Qfy.
Import QEp IRPreSettled QdVL QdrS QdrY.
Import QdVT QdrZ Qdrl Qdrs QaT Qb2 Qau Q8G Qat.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Local Abbreviation Yh3:=(Yh guestFn_idx_start_account).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Local Opaque Ylgk lean_quote.
  Section Gap.
Context {F:Type}.
Definition gapped(p:prog 64)(d:N):=forall(s t:state 64 F)r,mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s.
Definition idle(p:prog 64):=forall(s t:state 64 F)r,mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s/\has_heap t.
Lemma Ylgq calls p:floor_ok p=true ->List.forallb(entry_ok(strlit "heap_ptr")(Qmx.in_list calls))(functions guestAst)=true ->keeps_key(strlit "heap_ptr")(Qmx.in_list calls)p=true ->idle p.
Proof.
intros Fl K1 K2 s t r M H E S.
destruct(Yew p s t r Fl M H E(YOZ r S))as(_&Ht);split;[|exact Ht].
pose proof(Yap _ _ K1(p,s)(proj1 M)K2 _ _ E)as Same;cbn[snd]in Same.
unfold room,Yo8;rewrite Same;reflexivity.
Qed.
Lemma Ylgr p d:@takes F p d ->gapped p d.
Proof. intros T s t r M H E S;right;exact(proj1(T s t r M H E S)). Qed.
Lemma gap_dec key sh e q d:gapped q d ->gapped(Dec key sh e q)d.
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.
Lemma gap_seq p q d:idle p ->gapped q d ->gapped(Seq p q)d.
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;left;exact(proj1(P s u _ M H L S)).
- destruct(P s u None M H L eq_refl)as(X&Y);rewrite<-X;exact(Q u t r(YI _ _ _ _ L M)Y E S).
Qed.
Lemma gap_bind key sh f args q d: (forall(s:state 64 F)body ls rt,mapped s ->QJ.entry_call s f args body ls rt ->idle body) ->gapped q d ->gapped(DecCall key sh f args q)d.
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
destruct(P s body ls rt M ltac:(exists vs;auto)(set_locals ls(dec_clock s))z _ M H B eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;pose proof(Q en y o(YI _ _ _ _ B M)Y Qe S)as X2;change(room en)with(room z)in X2 end.
lazymatch goal with|-room ?w=_ \/_=>change(room w)with(room y)end;rewrite<-X;exact X2.
Qed.
End Gap.
Definition part_a:prog 64:=match Yh3 with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition part_b:prog 64:=match Yh3 with Dec _ _ _(Seq _(Seq b _))=>b|_=>panLang.Skip end.
Definition part_h:prog 64:=match Yh3 with Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq h _))))=>h|_=>panLang.Skip end.
Definition Ylgs:list(exp 64):=[Var Global(Yag false);Var Local(strlit "kb")].
Lemma Ylgt:Yh3=Dec(strlit "kb")One(Var Global Ybw)(Seq part_a(Seq part_b(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")Ylgs(Seq part_h Ylfa)))).
Proof. vm_compute;reflexivity. Qed.
Definition Ylgu:list mlstring:=Eval vm_compute in strlit "htab_get"::(Qqf.Yn3(Seq part_a part_b)++Qqf.Yn3 getb).
Lemma Ylgv:List.forallb(entry_ok(strlit "heap_ptr")(Qmx.in_list Ylgu))(functions guestAst)=true/\ (forallb(fun p=>keeps_key(strlit "heap_ptr")(Qmx.in_list Ylgu)p&&floor_ok p)[part_a;part_b;part_h;getb]=true/\taken 60 Ylfa=Some 80).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylgw {F} p:List.In p[part_a;part_b;part_h;getb] ->@idle F p.
Proof.
intro I;destruct Ylgv as(K&L&_);rewrite forallb_forall in L;specialize(L p I);apply andb_true_iff in L as(L&Fl).
exact(Ylgq Ylgu p Fl K L).
Qed.
Lemma Ylgx {F}:@gapped F Yh3 80.
Proof.
rewrite Ylgt;apply gap_dec,gap_seq;[apply Ylgw;cbn;auto|apply gap_seq;[apply Ylgw;cbn;auto|]].
apply gap_bind;[|apply gap_seq;[apply Ylgw;cbn;auto|exact(Ylgr _ _(Yl5R 60 Ylfa 80(proj2(proj2 Ylgv))))]].
intros s b ls rt M En;pose proof(Yxs s "htab_get" _ b ls rt _ M En ltac:(vm_compute;reflexivity))as ->;apply Ylgw;cbn;auto.
Qed.
  Definition get28:N:=Eval vm_compute in match YWS 28 with Some c=>100+Yl7V 28+c|None=>0 end.
Lemma quick28 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 28 ->calm s(Yh guestFn_htab_get)get28.
Proof. intros T R;destruct(YWS 28)as[c|]eqn:C;[|vm_compute in C;discriminate C];pose proof(Yl7b s tab 28 c T R eq_refl C)as X;vm_compute in C;injection C as<-;exact X. Qed.
Section Index.
Context {F:Type}.
Definition Ylgy(hp:word 64)r(buf:word 64)(s:state 64 F):=mapped s/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) /\YaD s hp r/\Ya s(strlit "kb")buf.
Lemma Ylgz p s t hp r buf:YBH p ->w2n buf+64<=dimword 64 ->Yau r=28 -> (forall b n,YV r b n ->YU b n buf 64) ->Ylgy hp r buf s ->evaluate(p,s)=(None,t) ->Ylgy hp r buf t.
Proof.
intros Piece Fit Sz Apart(M&Name&Ready&K)Run.
destruct(YMr s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YI _ _ _ _ Run M)|split;[|split;[|unfold Ya;rewrite Loc;exact K]]].
- rewrite<-Name;refine(ProtectedGlobal.globals_check_sound _ _(YuO _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];vm_compute;reflexivity.
- pose proof Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg(Lo&Hi).
specialize(Apart b n Seg);unfold YU in Apart;apply Around;lia.
Qed.
Implicit Type s:state 64 F.
Definition hit_fee:N:=200000.
Theorem Ylh0 s:mapped s ->index_site s ->calm s Yh3 hit_fee.
Proof.
intros M(hp&r&buf&_&KB&Fit&Name&Sz&Ready&Apart).
rewrite Ylgt;assert(Pa:YBH part_a)by(left;vm_compute;reflexivity);assert(Pb:YBH part_b)by(right;left;vm_compute;reflexivity).
unfold hit_fee.
by_dec 199000;[fee|].
intros v V _;cbn[eval]in V;rewrite KB in V;injection V as<-.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(P:Ylgy hp r buf s1)by(split;[exact M|split;[exact Name|split;[exact(YeuP s s1 eq_refl eq_refl eq_refl hp r Ready)|unfold Ya,s1;apply YsL]]]).
clearbody s1.
by_seq 40000 150000;[lia|exact(Yl7q s1 _(proj1 P)Pa)|intros u E _ _].
pose proof(Ylgz _ s1 u hp r buf Pa Fit Sz Apart P E)as Pu.
by_seq 40000 100000;[lia|exact(Yl7q u _(proj1 Pu)Pb)|intros u1 E1 _ _].
pose proof(Ylgz _ u u1 hp r buf Pb Fit Sz Apart Pu E1)as(Mu&Nm&Rd&Kb).
by_bind get28 200;[unfold get28;fee| |].
- refine(get_calm u1 _(Yq r)(ValWord buf)28 get28 Mu _(Yl7n u1 hp r 28 Mu Rd Sz)(fun x=>quick28 x _)).
unfold Ylgs;cbn[extra.OPT_MMAP eval];rewrite Nm,Kb;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[fee|by_quote|intros;exact(Yl7J _ _ _ _(Yl5R 60 Ylfa 80(proj2(proj2 Ylgv)))eq_refl)].
Qed.
End Index.
Theorem Ylh1 {F}(root:prog 64)(start:state 64 F)C:least_rate<=C ->(forall s,reached root start Yh3 s ->index_site s) ->settled root start 0 C Yh3 hit_fee.
Proof.
intros Le Sites.
assert(Fl:floor_ok Yh3=true)by(vm_compute;reflexivity).
refine(YlfN root start 0 C Yh3 Ylgm hit_fee 80 _(N.le_0_l _)_ _ _).
- pose proof(Yl73 root start 0 0 Yh3 Ylgm 0(Ylgp root start Yh3 Ylgm Ylgn)(Yl5K Yh3 Fl))as Z.
rewrite N.sub_0_r in Z;exact Z.
- rewrite N.sub_0_r;exact(N.le_trans _ _ _ Ylgo(N.mul_le_mono_r _ _ 80 Le)).
- intros s t r _;exact(Ylgx s t r).
- intros s R M;exact(Ylh0 s M(Sites s R)M).
Qed.
End Qdrt.
Module Qdru.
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
Import QN QT Qa6 Qmk QQ Qae Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QQ Qag.
Import list.
Import QN QT Qbb QfR Qab QaP QQ Qae QJ Qeg.
Import panSem.
Import Qfy Qav QbL QJ QaX QQ Qaz QT QN QdL QaR Qae Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaH QaX Qae QaT Qhf QbY Qab Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import alist.
Import Qcf QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qev Qbr.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qjq Qh7.
Import QNp QLe Qas QQw Qav Qau Qbs QN QT QJ Qag QQ QaX Qae QaT Qab QbL.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbL QaX.
Import QNp QY2 Qb0x QQ QaH QfG QJ Qab Qfv QN Qae Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qaz Qbs QhS QcYL QcYM QT QQ QaH QJ Qab QN Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Q8M Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko Qcf QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV Qpg.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QpK QSV QvO Qzk QaR QfR Qa3.
Import Qev Qbr.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb Qag QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qav QIS QJk QaH QT Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI Qwf.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M Qbr.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QR5 QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM Qcf QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qag Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF.
Import QR5 QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz Qbr QLU Qev Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qjq Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 Qav.
Import Qeg.
Import Q7S Qae QbRZ Qag.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ Qcf QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QN QgU QkT.
Import Qag Qcf QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj Qab Qgk Qfs Ql8 Qae Qgx Qa3 Qpe Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QnM QgV QsT QgU Qpy QmJ QSN.
Import QuC.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qaz Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB Q8f.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6g QUT.
Import Qcpi QsN Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qjq Qh7.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QdB Qab QaP QT Qag QQ QJ QN QEL Qau Qit Qas Qae QaT Qav QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH.
Import QrT Q9k Q6Q Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QJ QN QT QQ QbY Qae Qav Qiz.
Import Q0S Qcq2 QaX.
Import QaYk.
Import Qc3Q.
Import QaZQ QaY3.
Import Qc3G QQG.
Import Qa8.
Import QcF QaP QEL QbQ3 Qav Qc7 QkC Qpg Qany QdB Qq7 QJ Qab QQ QN QT QaT QcvB QcvD QctM QF0 Q6Q Q2P Qau Qae QdDs Qc3V QqP QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QrT QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz QaM QdDr QdDv QdDw QdE0 QdE1 QdDu Qag QdEO QdEk QdFg.
Import QdFk QdBi Qpg Qau.
Import QaR Qe7 QT QN QQ QdX Qgf QzV Qaz QJ QbZ QaT Qau Qjq QcIv QcIz QdEk QcJZ Qae.
Import QdDY QdFk QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH.
Import QAX QuK Qqo Qi2 Qe4 Qev Qe7 Qbr Qhz Qav.
Import QDw QbZ QaR.
Import IRPreSettled.
Import Qpu Qbb QfR.
Import QN Qgb QZ0.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QmM Qhl Qgv Qj7 Qh7.
Import Qcf SiteTracker Qi7.
Import QJ Qeg Qab QaM Qjq Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import Q0d QUi Qa8 Qau Qae QQ Qb5x QdVQ Qc6 QcM QEp QdVL QdVM QdVR QdVT.
Import extra.
Import QdB QBR Qdq8 Qdq9 QdqA QdqB Qkz QdkF QdqX.
Import Qjq Qav SiteTracker QdqY.
Import Qag QdqZ QEp IRPreSettled QdrS.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdrX QdrY Qdrl Qdrs Qdrt.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=Ycz.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition one_rate:N:=800000000000.
Definition list_open:=List.map strlit["bal_ensure_account";"lst_push";"htab_set";"htab_get"].
Definition no_fee(f:mlstring):option N:=None.
Definition no_call(f:mlstring)(args:list(exp 64)):option N:=None.
Definition list_quote(p:prog 64):option N:=QdrV.site_quote one_rate QdrT.scan_quote list_open no_fee no_call 60 p.
Lemma no_fee_ok {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->no_fee f=Some n ->Ybv 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Lemma no_call_ok {F}(root:prog 64)(start:state 64 F):forall f args n,no_call f args=Some n ->returned root start 0 one_rate f args n.
Proof. intros f args n Q;discriminate Q. Qed.
Section Quoted.
Local Opaque QdrV.site_quote QdrT.scan_quote list_open no_fee no_call.
Lemma list_quote_ok {F}(root:prog 64)(start:state 64 F)p n:list_quote p=Some n ->settled root start 0 one_rate p n.
Proof. unfold list_quote;exact(QdrV.YlfA root start 0 one_rate QdrT.scan_quote list_open(QdrT.scan_quote_ok root start)no_fee(no_fee_ok root start)no_call(no_call_ok root start)60 p n). Qed.
End Quoted.
Theorem Ylh2 {F}(e:state 64 F):mapped e ->has_heap e ->code_ready e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcD Qdro.lean_rate e(Yh guestFn_get_code)Qdro.code_fee.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R&O&Sk)(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
refine(Qdro.code_call_alive(Yh guestFn_get_code)e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(QW3.YlKQ e u bs pl rows n bo arr tx log b msg fe fi M R O Sk Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(QW3.YpG(Yh guestFn_get_code)e e2(proj2 QW3.own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
Lemma Ylh3 {F}(s t:state 64 F):index_site s ->globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->index_site t.
Proof.
intros(hp&r&buf&H&K&Fit&Nm&Sz&Rd&Ap)G Me D B;exists hp,r,buf;unfold Yn in*;rewrite G.
split;[exact H|split;[exact K|split;[exact Fit|split;[exact Nm|split;[exact Sz|split;[|exact Ap]]]]]].
exact(Qb5x.YeuP s t Me D B hp r Rd).
Qed.
Local Abbreviation startb:=(Yh guestFn_idx_start_account).
Local Abbreviation mark_of p:=(fun q:prog 64=>QV7.Yle q p).
Definition start_users:=Eval vm_compute in users(strlit "idx_start_account").
Example start_closed:forallb(YaF(mark_of startb)(YlfB start_users))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_scope:excludes_site(mark_of startb)(fun g=>bool_decide(g=strlit "idx_start_account")||YlfB start_users g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example start_own:QW3.YJ7 startb=true/\QV7.Yle startb startb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YldN y.
Hypothesis Sites:forall q y,lreach asb x q y ->index_site y.
Local Abbreviation rate:=least_rate.
Definition short_ok(p:prog 64):bool:=match list_quote p with Some n=>n<=?(least_rate-one_rate)*8|None=>false end&&(floor_ok p&&arena_check Yldv p).
Example short_checked:short_ok balance&&(short_ok nonce&&short_ok code_change)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylh4:one_rate<=least_rate.
Proof. vm_compute;discriminate. Qed.
Lemma short_parts p:short_ok p=true ->(exists n,list_quote p=Some n/\n<=(least_rate-one_rate)*8) /\floor_ok p=true/\arena_check Yldv p=true.
Proof.
unfold short_ok;intro Ok;apply andb_true_iff in Ok as(Sh&Ok);apply andb_true_iff in Ok as(Fl&Ck);split;[|exact(conj Fl Ck)].
revert Sh;generalize(list_quote p);intros[n|]Sh;[exists n;split;[reflexivity|exact(proj1(N.leb_le _ _)Sh)]|discriminate Sh].
Qed.
Local Opaque list_quote least_rate one_rate short_ok arena_check Yldv.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YzQ(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlfL p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlfN asb x one_rate least_rate p n b 8(list_quote_ok asb x p n Qq)Ylh4 Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance Ylde.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(Yldg _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change Ylde.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(Yldg _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(Yldj _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(Yew drop s t r ltac:(vm_compute;reflexivity)M H E(YOZ r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yo8;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlfC(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlfI c args(Qcf.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(Yldo _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc Qdro.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlfC(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylh2 _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
Lemma start_row:settled asb x 0 rate startb hit_fee.
Proof.
apply(Ylh1 asb x least_rate(N.le_refl _));intros s R.
destruct(YlfC(strlit "idx_start_account")startb _ x s start_closed start_scope(proj1 start_own)(proj2 start_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
exact(Ylh3 z _(Sites c z L)eq_refl eq_refl eq_refl eq_refl).
Qed.
  Definition row_site(f:mlstring)(args:list(exp 64)):option N:=if bool_decide(f=strlit "memeq")then match args with[Var Local _;Var Local _;panLang.Const w]=>if w2n w=?32 then Some Qdro.eq_fee else None|_=>None end else if bool_decide(f=strlit "add_balance_change")then Some Ylde else if bool_decide(f=strlit "add_nonce_change")then Some nonce_fee else if bool_decide(f=strlit "add_code_change")then Some Ylde else if bool_decide(f=strlit "bal_remove_change")then Some drop_fee else if bool_decide(f=strlit "idx_start_account")then Some hit_fee else if bool_decide(f=strlit "get_code")then Some Qdro.code_fee else None.
Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(Qdro.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl7A;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact start_row|assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Definition row_open:list mlstring:=[].
Definition row_cost:=QdrV.site_quote least_rate QdrT.scan_quote row_open(fun _=>None)row_site 60 asb.
Definition row_fee:N:=Eval vm_compute in match row_cost with Some n=>n|None=>0 end.
Lemma row_cost_ok:QdrV.site_quote least_rate QdrT.scan_quote row_open(fun _=>None)row_site 60 asb=Some row_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma no_rows {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->(fun _:mlstring=>@None N)f=Some n ->Ybv 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Local Opaque QdrV.site_quote QdrT.scan_quote least_rate row_fee Ycz row_site.
Theorem Ylh5 {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->YlgO y) ->settled asb x 0 least_rate asb row_fee.
Proof.
intros Mx Facts.
exact(QdrV.YlfA asb x 0 least_rate QdrT.scan_quote row_open(QdrT.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx(fun q y L=>proj1(Facts q y L))(fun q y L=>proj2(Facts q y L)))60 asb row_fee row_cost_ok).
Qed.
Lemma Ylh6 {F}(x:state 64 F)C:least_rate<=C ->mapped x ->(forall q y,lreach asb x q y ->YlgO y) ->settled asb x 0 C asb row_fee.
Proof.
intros Le Mx Facts.
pose proof(YlfO asb x least_rate C asb row_fee 0(Ylh5 x Mx Facts)(Yl5K asb QGF.YkwJ)Le)as Z.
rewrite N.mul_0_r,N.sub_0_r in Z;exact Z.
Qed.
Print row_fee.
End Qdru.
Module Qdrv.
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
Import QG QgV Qaz QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qaz Qa6 QuX QbZ Qab.
Import QLX QtK.
Import QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QT QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 Qaz QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QQ QdL QHs QBb QBE Qgk Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN QaH Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qdu QcM Qmi.
Import QtK QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QQ QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Import QdkS QZR Q0C Q2y Q2N.
Import Qkz Qnf QAW.
Import QdkF QdqH QdqI QSF QmS.
Import QdqJ.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QQ QJ Qab QnN QN QaT Qau Qkz Qnf QSF QW0 QAW QnJ QiX Qfb QdL.
Import QcF QBw QmS QdqK QOB.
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
Import QG QgV Qaz QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qaz Qa6 QuX QbZ Qab.
Import QLX QtK.
Import QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QT QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 Qaz QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QQ QdL QHs QBb QBE Qgk Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN QaH Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qdu QcM Qmi.
Import QtK QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QQ QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Import QdkS QZR Q0C Q2y Q2N.
Import Qkz Qnf QAW.
Import QdkF QdqH QdqI QSF QmS.
Import QdqJ QdqK QdqM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdqN QdqW Qkz Qnf QAW QJ Qfb Qga.
Import Qg7 QW3 QnJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QeL QJ QN QT SiteTracker QrD QQu QQ Qbb.
Import Qau QbIe QnJ Qas Qbs Qbh QW3 QaT Qdre Qdro.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbW walk awalk lwalk fold_live op_rows op_loops YeL Ygn grow low_base low_mid low_high few_paid Ynk.
Local Opaque call_table.
Lemma Ylh7 {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->Ylg0 u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcD lean_rate(set_locals ls(dec_clock u))b QdUj.get_60.
Proof.
intros M H(hp&bs&tx&mark&tc&bc&Hp&Cap&_&Bs&Ts&_&_&_&_&T2&T3)Kk En.
assert(Sel:exists base target,FLOOKUP(globals u)k=Some(ValWord base) /\Ylfz u hp base 48 32 target)by(destruct Kk as[->| ->];[exists tx,tc|exists bs,bc];(split;assumption)).
destruct Sel as(base&target&Gk& ((_&Cl) &Wd&Rd)).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
rewrite Cl in Cell;injection Cell as<-.
set(en:=set_locals ls(dec_clock u)).
refine(QdUj.YXh lean_rate en hp target _(H:has_heap en)).
split;[exact M|split;[exact T|split;[exact Hp|split;[exact Cap|exact(Ylg1 u en hp target Rd eq_refl eq_refl eq_refl)]]]].
Qed.
Theorem Ylh8 {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->Ylg0 e) ->Yby lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcD lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(Yjx _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcD _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Yd0 _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YDi lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGk root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(Ylg3 s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YjP;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUj.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxp;[exact Me|intros b ls rt En;exact(Ylh7 en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(Ylg3 en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YjP;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUj.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YjP.
- apply alive_call;[exact M2|intros b ls rt En;exact(Ylh7 en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YjP;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Theorem Ylh9 {F}(e:state 64 F):mapped e ->has_heap e ->Ylg0 e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcD lean_rate e getc code_fee.
Proof.
intros M H R(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
refine(Ylh8 getc e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(Ylg6 e u M R Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(YpG getc e e2(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
End Qdrv.
Module Qdrw.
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
Import QN QT Qa6 Qmk QQ Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QQ Qac Qag.
Import list.
Import QN QT Qbb QfR Qab QaP QQ QJ Qeg.
Import panSem.
Import Qfy QbL QJ QaX QQ Qaz QT QN QdL QaR Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaH QaX Qac QaT Qhf QbY Qab Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import alist.
Import Qcf QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qev Qbr.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qjq Qh7.
Import QNp QLe Qas QQw Qau Qbs QN QT QJ Qag QQ QaX Qac QaT Qab QbL.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbL QaX.
Import QNp QY2 Qb0x QQ QaH QfG Qac QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qaz Qbs QhS QcYL QcYM QT QQ QaH Qac QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Q8M Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko Qcf QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV Qpg.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QpK QSV QvO Qzk QaR QfR Qa3.
Import Qev Qbr.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb Qag QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI Qwf.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M Qbr.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QR5 QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM Qcf QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qag Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QR5 QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz Qbr QLU Qev Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qjq Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ Qac Qag.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ Qcf QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QN QgU QkT.
Import Qag Qcf QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qpe Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QnM QgV QsT QgU Qpy QmJ QSN.
Import QuC.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qaz Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB Q8f.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6g QUT.
Import Qcpi QsN Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qjq Qh7.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 Qac QdB Qab QaP QT Qag QQ QJ QN QEL Qau Qit Qas QaT QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH.
Import QrT Q9k Q6Q Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QJ QN QT QQ Qac QbY Qiz.
Import Q0S Qcq2 QaX.
Import QaZQ QaY3.
Import QQG.
Import Qa8.
Import QcF QaP QEL QbQ3 Qc7 QkC Qpg Qany QdB Qq7 QJ Qab QQ QN QT Qac QaT QcvB QcvD QctM QF0 Q6Q Q2P Qau QdDs Qc3V QqP QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QrT QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz QaM QdDr QdDv QdDw QdE0 QdE1 QdDu Qag QdEO QdEk QdFg.
Import QdFk QdBi Qpg Qau.
Import QaR Qe7 QT QN QQ QdX Qgf QzV Qaz QJ QbZ QaT Qau Qjq QcIv QcIz QdEk QcJZ.
Import QdDY QdFk QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH.
Import QAX QuK Qqo Qi2 Qe4 Qev Qe7 Qbr Qhz.
Import QDw QbZ QaR.
Import IRPreSettled.
Import Qpu Qbb QfR.
Import QN Qgb QZ0.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QmM Qhl Qgv Qj7 Qh7.
Import Qcf SiteTracker Qi7.
Import QJ Qac Qeg Qab QaM Qjq Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import Q0d QUi Qa8 Qau QQ QdVQ Qc6 QcM QEp QdVL QdVM QdVR QdVT.
Import extra.
Import QdB QBR Qdq8 Qdq9 QdqA QdqB Qkz QdkF QdqX.
Import Qjq SiteTracker QdqY.
Import Qag QdqZ QEp IRPreSettled QdrS.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdrX QdrY Qdrs.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Local Abbreviation asb:=Ycz.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Import QdrX Qdru Qdre Qdrf Qdrl Qdrs Qdrt Qdrv.
  Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YlgA y.
Hypothesis Sites:forall q y,lreach asb x q y ->index_site y.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,row_tables y acc records) /\Ylg0 y/\YzQ(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Yaa _ _ _ _ L))as Mz;destruct(Facts c z L)as((acc&records&T) &Cr&Al).
split;[exact Mz|split;[exact Mz|split;[|split]]].
- exists acc,records;exact(Yldp z y acc records eq_refl T).
- exact(Ylg3 z y Cr eq_refl eq_refl eq_refl eq_refl).
- exact Al.
Qed.
Local Abbreviation rate:=least_rate.
Local Opaque list_quote least_rate one_rate short_ok arena_check Yldv.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YzQ(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlfL p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlfN asb x one_rate least_rate p n b 8(list_quote_ok asb x p n Qq)Ylh4 Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance Ylde.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(Yldg _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change Ylde.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(Yldg _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlfC(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(Yldj _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(Yew drop s t r ltac:(vm_compute;reflexivity)M H E(YOZ r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yo8;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlfC(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlfI c args(Qcf.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(Yldo _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc Qdro.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlfC(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlfJ z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylh9 _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
Local Abbreviation startb:=(Yh guestFn_idx_start_account).
Lemma start_row:settled asb x 0 rate startb hit_fee.
Proof.
apply(Ylh1 asb x least_rate(N.le_refl _));intros s R.
destruct(YlfC(strlit "idx_start_account")startb _ x s start_closed start_scope(proj1 start_own)(proj2 start_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
exact(Ylh3 z _(Sites c z L)eq_refl eq_refl eq_refl eq_refl).
Qed.
  Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(Qdro.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl7A;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact start_row|assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Local Opaque QdrV.site_quote QdrT.scan_quote least_rate row_fee Ycz row_site.
Theorem YlhA {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->YlgA y/\index_site y) ->settled asb x 0 least_rate asb row_fee.
Proof.
intros Mx Facts.
exact(QdrV.YlfA asb x 0 least_rate QdrT.scan_quote row_open(QdrT.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx(fun q y L=>proj1(Facts q y L))(fun q y L=>proj2(Facts q y L)))60 asb row_fee row_cost_ok).
Qed.
Lemma YlhB {F}(x:state 64 F)C:least_rate<=C ->mapped x ->(forall q y,lreach asb x q y ->YlgA y/\index_site y) ->settled asb x 0 C asb row_fee.
Proof.
intros Le Mx Facts.
pose proof(YlfO asb x least_rate C asb row_fee 0(YlhA x Mx Facts)(Yl5K asb QGF.YkwJ)Le)as Z.
rewrite N.mul_0_r,N.sub_0_r in Z;exact Z.
Qed.
End Qdrw.
Module Qdrx.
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
Import QU QT Qap QQ QN QbZ.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QxN.
Import Qll QJ QY Qe7 Qap Qbr Qar Qhz QaR Qpu.
Import Classical.
Import Qva QTU Qasa QaM Qfy QB8 QXC QcM Qac QdPi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKh QdPn.
Import HostMemory.
Import Qgf IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdrn Qdrw.
  Import QGF Qdq7.
Local Abbreviation row_fee:=Qdru.row_fee.
Definition YlhC m tail:N:=YE YjD+(YE YTR+(YE YOb+(YE Y9w+ (1+((account_row_price+YE account_loop+(YE account_loop+row_fee)*m)+tail))))).
Import Qa5h QyP QxN Qbr Qhz QdoQ.
Lemma loop_arena {F}:@YaD2 F account_loop.
Proof. exact(Yv0 _ YauG account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition YlhD:=Eval vm_compute in YlhC(YCw 24)wd_tail_cost.
Print YlhD.
Local Opaque Qdru.row_fee Qdrs.least_rate account_row_price.
Theorem YlhE {F}(C:N)root(start s:state 64 F):Qdrs.least_rate<=C ->count_at_site root start YOb(strlit "aw") (YCw 24) ->YkMu root start 0 ->reached root start YjD s ->mapped s ->has_heap s ->YZ s ->YlgV 0 s ->Yd8 C s YjD YlhD.
Proof.
intros LeC Ac Out At M H A Known.
change YlhD with(YlhC(YCw 24)wd_tail_cost);unfold YlhC.
pose proof(reached_root YjD s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YE YjD)with(YE(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTR))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTR in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(reached_trans _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YE YOb)with(YE(Dec(strlit "cap")One(Ye5y(strlit "aw"))Y9w))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YKc z _ acc m c Az Cz Vc)as ->.
rewrite YkwK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YZk C u _ _ _(Qdri.YlgI C account_row_price YjD s u(strlit "i")(strlit "cap")Ycz row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (YrG C _ _ _ _ YkwJ(Ydy _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(YlhB(dec_clock st)C LeC Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(reached_trans _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbB)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(loop_arena u q None Mu A Eq I)as Aq.
refine(QiX.Yz9 _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(Y0h _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkN4 root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End Qdrx.
Module Qdry.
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
Import QT Qb4 Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 Qb4.
Import Qll QJ Qe7 Qap Qar Qhz QaR Qpu.
Import Classical.
Import Qva QTU Qasa QaM Qfy QXC QcM QdPi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKh QdPn.
Import HostMemory.
Import Qgf IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QGF Qdq5.
Definition counted_price m tail:N:=YE YjD+(YE YTR+(YE YOb+(YE Y9w+ (1+((account_row_price+YE account_loop+(YE account_loop+scan_fee)*m)+tail))))).
Import QyP Qhz.
Import Qdrj Qf4 QdoL QDw.
Local Abbreviation low_fee:=Qdrk.YlgL.
Local Opaque Qdrk.YlgL.
Local Abbreviation account_low:=Qdrx.YlhD.
Local Opaque Qdrx.YlhD.
Definition YlhF:=6+account_low+low_fee.
Lemma YlhG {F} root(start:state 64 F)C:Ybv C root start(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
apply YrG;[vm_compute;reflexivity|].
intros s r t k R M E Nt W;rewrite YaR in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
Theorem YlhH {F} root(start:state 64 F)C:Qdrs.least_rate<=C ->count_at_site root start YOb(strlit "aw") (YCw 24) ->YkMu root start 0 -> (forall st,reached root start merge_program st ->Ybr st merge_program low_fee) -> (forall st,reached root start Yin st ->YZ st) -> (forall st,reached root start YjD st ->Qdrn.YlgV 0 st) ->Ybv C root start Yin YlhF.
Proof.
intros Big Ac Out Merge Arena Known s R M H.
pose proof(Arena _ R)as A.
unfold Yin,Yh in R|-*;cbn[guestFn_incorporate_tx_into_block body]in R|-*.
refine(QiX.at_seq C _ _ _(1+(account_low+0)) (1+((1+(low_fee+0))+2))_ _).
- refine(QiX.at_call C _ _ _ _ account_low 0 M H _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(Yxs _ _ _ _ _ _ YjD M En ltac:(vm_compute;reflexivity))as Body;subst b.
exact(Qdrx.YlhE C root start _ Big Ac Out(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run)M H A(Known _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run))).
- intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Eu))as Ru.
pose proof(YI _ _ _ _ Eu M)as Mu.
refine(QiX.at_seq C _ _ _(1+(low_fee+0))2 _ _).
+refine(QiX.at_call C _ _ _ _ low_fee 0 Mu Hu _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(Yxs _ _ _ _ _ _ merge_program Mu En ltac:(vm_compute;reflexivity))as Body;subst b.
refine(QiX.Yz9 C(set_locals ls(dec_clock u))merge_program low_fee _ Mu Hu _);[vm_compute;reflexivity|].
exact(Merge _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))Run)).
+intros t Et Ht.
exact(YlhG root start C t(reached_child _ _ _ _ _ _ Ru(seq_right_run _ _ _ _ Et))(YI _ _ _ _ Et Mu)Ht).
Qed.
End Qdry.
Module Qdrz.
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
Import QT QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo.
Import QJ Qe7 Qhz QaR Qpu.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import QcM.
Section Rate.
Context {F:Type} (C:N).
End Rate.
End Qdrz.
Module Qds0.
Import BBCopy QaJ.
Import Qab Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa4 QaR QaH QJ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QcB QbS QN QG Qa3.
Import Qqn Qoo QcO QfY Qou Qhn Qbq QT Qrz Qcm Qig.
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
Import Qao.
Import SiteTracker.
Import Qf2 Qbz QdL Qcu QjS QaX Qh8 QjJ QcB Qj0 QcO Qu5 QiW Qr3 Qig QqR QqI QqF QqG QaJ.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qcm Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import QT QiS Qjf Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr QJ Qab Qnw Qaw QN QG.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import Qti QrU Qr4 QrS Qqs.
Import panSem.
Import QuA Qb7 QcK QcL Qdk QeT QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QvM Qcv3 Qd72 QcB.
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
Import Qaw QJ QN QG.
Import QdbZ Qdcu.
  Definition first_heads_code:Prop:=covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start driver s ->2<=clock s ->~YmL s ->code_db start s).
Theorem loop_heads_code:first_heads_code ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~YmL head ->Qbq.driver_prefix head x ->Yan Yar x=true ->2<=clock x ->code_db start x).
Proof.
intro First;refine(Ybk _ _ _(Yad _ _ First(Yad _ _ Ygd(Yad _ _ Ycw YeF)))).
intros input ctxt s0 k(Db&D&Facts&Meter&_);cbv zeta;intros head x At Open Pre On Tx.
assert(Time:2<=clock head).
{ pose proof(Yay _ _ _ _(Qcm.Ycl head x Pre))as Q;change(clock x<=clock head)in Q;lia. }
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(code_db_heads input ctxt s0 k(0+1)head D U1 P1 Seeds Heads At Time Open(Y57 input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open)(Db head At Time Open)x Pre On ltac:(lia)).
Qed.
End Qds0.
Module Qds1.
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
Import QG QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QJ.
Import Qfb FrameIterationWork.
Import QiX QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN Qaz Qa6 QuX QbZ Qab.
Import QdX Qga QcM QIH QcK QcL.
Import Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QT QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 Qaz QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh Qga QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qex Qa4 QaP Qos QdL QHs QBb QBE Qgk Qem.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qic Qfa QcO QkT QN QaH Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf QcK QcL Qa3 Qdu QcM.
Import QJc Qfa QOH.
Import QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf.
Import Qaz QbZ QN QT QaR QfR QJ QdX Qik Qoe QcK QcL Qgf QcM Qw3 QiX Qga Qfb.
Import FrameIterationWork Qab.
Import QAW Qnf QXP.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
  Import QdTz QdU0 QdU1.
Import IRBackCapBuilderShift.
Import QdU2.
Import string.
Import mlstring.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition ds_row:QiX.YbP:=(strlit "destroy_storage",([(0,18446744073709551615)],QdTn.quick_fee)).
Lemma ds_row_alive C root(start:state 64 HostMemory):12<=C ->QdTs.cheap_destroys root start ->Qnf.Yby C root start ds_row.
Proof.
intros Rate Ch ps body sh D s vs At M H _ _ _;cbn[fst snd ds_row]in*.
assert(Ds:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",panLang.One)],(QTf.YKK,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
intros r t k E Nt W A;first[exact(Ch s At r t k E Nt W H A C Rate)|exact(proj2(Ch s At)r t k E Nt W H A C Rate)].
Qed.
Theorem destroy_in_rounds C:12<=C ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Qnf.Yby C YR s)[ds_row]).
Proof.
intro Rate;apply(QXP.YQ7 3).
refine(Ybk _ _ _ Yl5f).
intros input ctxt s0 k Ch Late s t At _;constructor;[|constructor].
exact(ds_row_alive C YR s Rate(Ch Late s At)).
Qed.
End Qds1.
Module Qds2.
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
Import QdX Qfb Qik Qga Qoe QkI QJ QQ QN QT QdhH Qaz Qap.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qxb Qiz QzM.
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
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qu8 Qnq QIw QW2 QL1 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcrn QOY Qt9 QSO Qcsi Qcsc QuD QF1 QAm QkT.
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
Import QN QQ QaM Qp9 QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qt9 Qcv8 Qcv9 QAK QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QkT QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D QSY QUJ Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import Q7v Q2P QK4 Qc3c QkT QUT QzM Q6g QcvA QSY.
Import Qbs QFk QaP QdB QQ QN QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 Qic QdDV Qd9B QdDW QUJ QdOe QdOi QdOj QJ Qap Qaz Qc6 QcM Qw3 QDw QdOk QbZ.
Import finite_map alist.
Import Qap QQ Qc6 QcM QDw QdVt.
Import QdhG Qkz QiX Qfb Qkw.
Import Qdiw Qdix Qdiy Qga.
Import Qdrq QkI QdoN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation creditb:=(Yh guestFn_create_ether).
Definition credit_rate:N:=1590000000000.
Definition YlhI:prog 64:=match creditb with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YlhJ:=(strlit "destroy_storage",8000000000000)::Qdrq.miss_rows.
Definition YlhK:N:=Qdrq.miss_fee.
Definition rest_quote:=Eval vm_compute in Qdhn.wd_cost YlhJ YlhI.
Definition YlhL:N:=Eval vm_compute in match rest_quote with Some n=>n|None=>0 end.
Print Qdrq.miss_fee.
Print YlhL.
Print YlTB.
Lemma YlhM:Qdhn.wd_cost YlhJ YlhI=Some YlhL.
Proof. vm_compute;reflexivity. Qed.
Lemma YlhN:YlTB+YlhL+30<=credit_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma YlhO:YlhK+YlhL+30<=credit_rate*112.
Proof. vm_compute;discriminate. Qed.
Lemma YlhP:exists a1,creditb=DecCall(strlit "a")One(strlit "get_account")a1 YlhI/\(forall q,YE(DecCall(strlit "a")One(strlit "get_account")a1 q:prog 64)<=20) /\QEp.taken 60 YlhI=Some 56.
Proof. eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|vm_compute;reflexivity]]. Qed.
Section Credit.
Context(s:S).
Hypothesis M:mapped s.
Hypothesis Quick:YlSb creditb s.
Lemma YlhQ:List.Forall(Ya0 creditb s)YlhJ.
Proof.
constructor;[|constructor;[|constructor;[|constructor;[|apply Qdhf.decoder_given]]]].
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(Quick u At r t k).
- refine(YdM creditb s "record_pre_state_read" _ _ _(Ydy _ _ _ _ Qdrr.Ylgb));vm_compute;reflexivity.
- refine(YdM creditb s "decode_account_from_leaf" _ _ _(Ydy _ _ _ _(@Qdrp.account_price _)));vm_compute;reflexivity.
- refine(YdM creditb s "htab_set" _ _ _(Ydy _ _ _ _(QdVI.YUT _)));vm_compute;reflexivity.
Qed.
Lemma YlhR:YbY creditb s Yl9K YlhK.
Proof.
pose proof YlhQ as G;unfold YlhJ in G;inversion G as[|? ? _ G1];subst.
exact(Qdhn.wd_cost_sound creditb s Qdrq.miss_rows Yl9K YlhK G1 Qdrq.miss_checked).
Qed.
Lemma YlhS:YbY creditb s YlhI YlhL.
Proof. exact(Qdhn.wd_cost_sound creditb s YlhJ YlhI YlhL YlhQ YlhM). Qed.
End Credit.
Theorem YlhT(s z:S)v k:mapped s ->has_heap s ->YlSb creditb s ->evaluate(creditb,s)=(Some(panSem.Return v),z) ->source_work YE creditb s=Some k ->k+credit_rate*room z<=credit_rate*room s/\has_heap z.
Proof.
intros M H Quick E W.
destruct(Yew creditb s z _ ltac:(vm_compute;reflexivity)M H E eq_refl)as(_&Hz0);split;[|exact Hz0].
destruct YlhP as(a1&Shape&Sa&Tk).
pose proof(reached_root creditb s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work k W)as(jg&jr&Jg&Jr& ->).
pose proof(Yl9J s _ _ body ls rt Yl9K M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Rg:reached creditb s Yl9K(set_locals ls(dec_clock s)))by exact(reached_child _ _ _ _ _ _ Root(bound_run _ _ _ _ _ s _ ls rt En)).
pose proof(YlhR s Quick _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(YlTK _ x w jg Me H B Jg)as Sp;change(room(set_locals ls(dec_clock s)))with(room s)in Sp.
destruct(Yew Yl9K _ x _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals s)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(YlhS s Quick _ _ _ _(reached_child _ _ _ _ _ _ Root Step)Mx Q ltac:(discriminate)Jr)as Rest.
destruct(QEp.Yl5R 60 YlhI 56 Tk en y _ Mx Hx Q eq_refl)as(Take&_).
pose proof(Sa YlhI)as Sb.
rewrite(Yl9H y z T).
pose proof YlhN as A1;pose proof YlhO as A2.
set(st:=YE _)in*;clearbody st.
clear -Rest Miss Sp Take R2 Sb A1 A2.
destruct Sp as[Hit|New].
- assert(X:credit_rate*(room y+56)<=credit_rate*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in X;lia.
- assert(X:credit_rate*(room y+112)<=credit_rate*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in X;lia.
Qed.
End Qds2.
Module Qds3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QQ.
Import SourceSemantics.
Import lemmas.
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QYE QSB QZl.
Import QZB.
Import QPS QYU QOZ QZP QZA QfQ QZ5 QUG Qvs Qrg QbY QeV QeB QdB Qab QdG QeW QdW QaP QT Qmf QQ Qc4 QJ QN QEL Qau Qit Qas Qa8 QaT Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2 QZx.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQi QdR1 QdR0 SiteTracker QrD QeL QbOy.
Import Qdry QkI QdSR QdoN Qap QdXE QEp QcM Qc4.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_rates:=[(strlit "create_ether",wd_credit_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=YlhF+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\ wd_cost wd_rates Qc4.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):YbY root start credit_body wd_credit_price ->YbY root start withdrawal_iteration wd_iter_rate/\ YbY root start Qc4.fresh_tx_call 3706.
Proof.
intros Credit.
assert(G:List.Forall(Ya0 root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor. }
destruct wd_rates_ok as(A&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|exact(wd_cost_sound _ _ _ _ _ G C)].
Qed.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+((YE(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)+wd_end_rate)))))).
Lemma YlhU {F}:@takes F withdrawal_iteration 56.
Proof. exact(Yl5R 40 withdrawal_iteration 56 ltac:(vm_compute;reflexivity)). Qed.
Import QdhH Qds2.
Import IRPreSettled.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition it_amt:prog 64:=match withdrawal_iteration with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition it_wei:prog 64:=match it_amt with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition it_do:prog 64:=match it_wei with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YlhV:prog 64:=match it_do with Seq _ q=>q|_=>panLang.Skip end.
Definition it_mul:prog 64:=Yh guestFn_u256_mul.
Lemma YlhW: (exists k sh e,withdrawal_iteration=Dec k sh e it_amt) /\(exists k sh e,it_amt=Dec k sh e it_wei) /\ (exists k sh a,it_wei=DecCall k sh(strlit "u256_mul")a it_do) /\(exists a,it_do=Seq(panLang.Call(Some(None,None))(strlit "create_ether")a)YlhV/\ YE(panLang.Call(Some(None,None))(strlit "create_ether")a:prog 64)<=500).
Proof.
split;[eexists _,_,_;vm_compute;reflexivity|split;[eexists _,_,_;vm_compute;reflexivity|split;[eexists _,_,_;vm_compute;reflexivity|]]].
eexists;split;[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Lemma YlhX:YE withdrawal_iteration<=500/\YE it_amt<=500/\YE it_wei<=500.
Proof. repeat split;vm_compute;discriminate. Qed.
Definition YlhY:=Eval vm_compute in wd_cost wd_rates YlhV.
Definition YlhZ:N:=Eval vm_compute in match YlhY with Some n=>n|None=>0 end.
Lemma Ylha:wd_cost wd_rates it_mul=Some 707/\wd_cost wd_rates YlhV=Some YlhZ/\floor_ok it_mul=true/\floor_ok YlhV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition round_fee:N:=10000.
Local Opaque it_amt it_wei it_do YlhV it_mul withdrawal_iteration.
Section Round.
Context(root:prog 64)(start:S).
Hypothesis Credit:YbY root start credit_body wd_credit_price.
Hypothesis Cheap:forall st,reached root start credit_body st ->YlSb credit_body st.
Lemma Ylhb:List.Forall(Ya0 root start)wd_rates.
Proof.
constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
Qed.
Lemma Ylhc p n:floor_ok p=true ->wd_cost wd_rates p=Some n ->settled root start credit_rate 0 p n.
Proof.
intros Fl Q;pose proof(Yl73 root start credit_rate 0 p n 0(YrG credit_rate _ _ _ _ Fl(wd_cost_sound _ _ _ _ _ Ylhb Q)) (Yl5K p Fl))as X.
rewrite N.mul_0_r,N.sub_0_r in X;exact X.
Qed.
Lemma Ylhd args:returned root start credit_rate 0(strlit "create_ether")args 0.
Proof.
intros s body ls rt z v j Re M H En B J.
pose proof(QDw.Yxs s "create_ether" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
pose proof(YlhT(set_locals ls(dec_clock s))z v j M H(Cheap _ Re)B J)as X.
rewrite N.add_0_r,N.add_0_l;exact X.
Qed.
Lemma Ylhe args n:floor_ok it_mul=true ->wd_cost wd_rates it_mul=Some n ->returned root start credit_rate 0(strlit "u256_mul")args n.
Proof.
intros Fl Q;apply Yl7A;intros ps body rt D.
assert(E:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "u256_mul"))=Some it_mul)by(vm_compute;reflexivity).
rewrite D in E;injection E as ->;exact(Ylhc _ _ Fl Q).
Qed.
Lemma Ylhf:settled root start credit_rate 0 withdrawal_iteration round_fee.
Proof.
destruct YlhW as((k1&h1&e1&S1) & (k2&h2&e2&S2) & (k3&h3&a3&S3) & (a4&S4&L4)).
destruct YlhX as(L1&L2&L3);destruct Ylha as(Q1&Q2&F1&F2).
assert(P4:settled root start credit_rate 0 it_do(1+((YE(panLang.Call(Some(None,None))(strlit "create_ether")a4:prog 64)+0)+YlhZ))).
{ rewrite S4;apply Yl78;[|exact(Ylhc _ _ F2 Q2)].
apply Yl7D;[apply Ylhd|reflexivity|exact Logic.I]. }
assert(P3:settled root start credit_rate 0 it_wei(YE it_wei+(707+(1+((YE(panLang.Call(Some(None,None))(strlit "create_ether")a4:prog 64)+0)+YlhZ))))).
{ rewrite S3;apply Yl7C;[exact(Ylhe _ _ F1 Q1)|exact P4]. }
pose proof(Yl77 root start credit_rate 0 k2 h2 e2 it_wei _ P3)as P2;rewrite<-S2 in P2.
pose proof(Yl77 root start credit_rate 0 k1 h1 e1 it_amt _ P2)as P1;rewrite<-S1 in P1.
intros s t r k Re M H E Sr W;destruct(P1 s t r k Re M H E Sr W)as(X&Y);split;[|exact Y].
unfold round_fee;assert(Ln:YlhZ<=500)by(vm_compute;discriminate);clear -Ln X L1 L2 L3 L4;lia.
Qed.
End Round.
  Import QT QQ QN QbZ Qaz.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qap QaO Qhz QaR Qpu Qc6 QcM QEp.
Theorem Ylhg {F} C root(start:state 64 F)g body price d: (forall s u r j,reached root start body s ->mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->settles r=true ->source_work YE body s=Some j ->YE(While g body)+j+C*room u<=C*room s) ->Ybv C root start body price ->YbY root start body price -> @takes F body d ->0<d ->Ybv C root start(While g body) (YE(While g body)+price).
Proof.
intros Round Pay Flat Step Pos s Re M H.
remember(room s)as n eqn:I;revert s I Re M H.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I Re M H r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaB YE body(dec_clock s))as[j J].
pose proof(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))as Rb.
destruct(Pay(dec_clock s)Rb M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Step(dec_clock s)u _ M H B eq_refl)as[Adv Hu];change(room(dec_clock s))with(room s)in Adv;pose proof(Round(dec_clock s)u _ j Rb M H B eq_refl J)as Free;change(room(dec_clock s))with(room s)in Free;assert(smaller:room u<n)by lia;destruct(YaB YE(While g body)u)as[h Hw];destruct(IH _ smaller u eq_refl(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[lia|exact Y2].
Qed.
Lemma Ylhh:YE(While withdrawal_guard withdrawal_iteration)+round_fee<=(Qdrs.least_rate-credit_rate)*56.
Proof. vm_compute;discriminate. Qed.
Theorem Ylhi(s:S)C:Qdrs.least_rate<=C ->YbY wb s(Yh guestFn_create_ether)wd_credit_price -> (forall st,reached wb s(Yh guestFn_create_ether)st ->YlSb(Yh guestFn_create_ether)st) ->Ybv C wb s(Yh guestFn_incorporate_tx_into_block)YlhF ->Ybv C wb s wb withdrawal_cost.
Proof.
intros Big Credit Cheap Inc.
destruct(wd_parts wb s Credit)as(Iter&FreshWork).
assert(Loop:Ybv C wb s(While withdrawal_guard withdrawal_iteration) (YE(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)).
{ refine(Ylhg C _ _ _ _ wd_iter_rate 56 _(YrG C _ _ _ _ _ Iter)Iter YlhU _).
- intros x u r j Rx Mx Hx Ex Sx Jx.
destruct(Ylhf wb s Credit Cheap x u r j Rx Mx Hx Ex Sx Jx)as(P&_).
destruct(YlhU x u r Mx Hx Ex Sx)as(T&_).
pose proof Ylhh as Fit.
assert(credit_rate<=Qdrs.least_rate)by(vm_compute;discriminate).
assert(T1:(C-credit_rate)*(room u+56)<=(C-credit_rate)*room x)by(apply N.mul_le_mono_l;exact T).
assert(T2:(Qdrs.least_rate-credit_rate)*56<=(C-credit_rate)*56)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_l in T1;rewrite N.add_0_r in P.
replace C with((C-credit_rate)+credit_rate)at 1 2 by lia;rewrite !N.mul_add_distr_r;lia.
- vm_compute;reflexivity.
- vm_compute;reflexivity. }
assert(Head:Ybv C wb s Qc4.fresh_tx_call 3706)by(apply YrG;[vm_compute;reflexivity|exact FreshWork]).
assert(Tail:Ybv C wb s wtail wd_end_rate).
{ unfold wtail;refine(paid_seq C _ _ _ _(1+(YlhF+0))2 _(YlhG _ _ C)).
refine(paid_call C _ _ _ _ _ YlhF 0 _ _ _);[|reflexivity|intros;discriminate].
intros ps p sh Lookup;rewrite Ykzd in Lookup;injection Lookup as<- <- <-;exact Inc. }
unfold withdrawal_cost;unfold Yh;cbn[guestFn_process_withdrawals panLang.body].
apply paid_seq;[exact Head|].
apply paid_dec,paid_dec,paid_dec,paid_seq;[exact Loop|exact Tail].
Qed.
Eval vm_compute in withdrawal_cost.
End Qds3.
Module Qds4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QuH Qxp QVt Q4w.
Open Scope N_scope.
Import QcO QbS.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdoZ QdR3 QdR5 QdFv QdFj QdEk QVi Qcc Qg2 Qac SiteTracker Qrg Qaq.
Import QdhH.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem Ylhj:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys(Yh guestFn_create_ether)st ->YlSb(Yh guestFn_create_ether)st).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(Yl0C input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YeT in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBo _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiM caller)by exact(reached_trans _ _ _ _ _ _ Rb(Yaa _ _ _ _ At)).
assert(Body:reached YiM caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yj sys=Yj caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(YdT 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yj caller=Yj(YdT 2 sys))by exact(eq_sym Frame).
intros st Path.
destruct(Yl0B sys st C Path)as(en&locals&ret&L&Ent& ->).
exact(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(Yyf _ _ _ _ _ _ _ _ _ Ms Back Prior) (Yoa _ _ _ Back Link)L locals ret Ent).
Qed.
End Facts.
End Qds4.
Module Qds5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QuH Qxp QVt Q4w.
Open Scope N_scope.
Import QcO QbS.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi QaW Qbg Qat1 Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp QCN QdL4 Qab QMw Qcq Qb4.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys merge_program st ->Ybr st merge_program Qdrk.YlgL).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(Yi4 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed&Base&Bad&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Path)as(p&inc&Mark&Seen&After).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_&_&_&Only);rewrite Only in E.
assert(p=withdrawal_merge)as ->by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(Ykzp inc _(YJ _ _ C _ _ Seen)After)as(b&t&Build&Frame&Run&Same&Cl).
destruct(YeAZ b t(YJ _ _(YJ _ _ C _ _ Seen)_ _ Build)Run)as(first&z&Visit&Entry&Loop&Tail&Keep&last&ret&T&F&Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold YdT in Cl;cbn[clock set_clock]in Cl;lia).
destruct(Ykzk input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)as(Empty&bs&pl&rows&n&bo&arr&tx&log&builder&Group).
assert(Sf:Yj st=Yj z)by exact(eq_trans Same(Keep Empty)).
apply(Qdrk.YlgN(set_clock k s0)st bs pl rows n bo arr tx log builder M(reached_trans _ _ _ _ _ _ Root At)).
- change(Ya3(Yj st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Yql(Yj st));rewrite Sf;exact Empty.
Qed.
End Facts.
End Qds5.
Module Qds6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ QY Qaw QcE Qb7 Qf4 Qe4 QiD Qfy QcK QcL Qgf QyB Qxp QVt Q4w.
Open Scope N_scope.
Import QcO.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi SiteTracker.
Import Qds3 QcM QfH.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Import Qdoa QdSN Qds5 QdSM Qdry Qds3.
Theorem Ylhk C:Qdrs.least_rate<=C ->Yx9 C wb Qds3.withdrawal_cost.
Proof.
intro Big.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw) (Yad _ _(Yad _ _(Yl2F Ycw YeF)(Yl2G Ycw YeF)) (Yad _ _(Qdrn.YlgY Ycw YeF)(Yad _ _(withdrawal_create_price Ycw YeF)(Yad _ _(Qds4.Ylhj Ycw YeF)(withdrawal_merge_price Ycw YeF))))))) .
intros input ctxt s0 k((D&Un) & (Counts&Accounts) &Known&Price&Cheap&Merge)sys Root Ms Heap.
unfold start_setup in D;pose proof(Yac _ _ _ D)as B.
unfold YeT in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
assert(Budget:Ybv C wb sys(Yh guestFn_incorporate_tx_into_block)YlhF).
{ refine(YlhH wb sys C Big(Accounts sys Root)Out(Merge sys Root)_(fun st At=>Known sys st Root At)).
intros x At;exact(YkMq(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)). }
exact(Ylhi sys C Big(Price sys Root) (Cheap sys Root)Budget sys(reached_root _ _)Ms Heap).
Qed.
End Facts.
End Qds6.
Module Qds7.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QdSW QdSe QdSf Qdfr.
  Import Qdfu QcM QbY Qb8 Qgf Qdfv QdPR.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition Ylhl:=strlit "process_withdrawals".
Definition item c a d w(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YE p+(a+0))else if bool_decide(f=request_name)then Some(YE p+(d+0))else if bool_decide(f=Ylhl)then Some(YE p+(w+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price w:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>YiK 1(YnW(Some b)(pool c a b d j q)) |Datatypes.S j,Seq l q=>YiK 1(YnW(item c a d w l)(pool c a b d j q)) |Datatypes.S j,Dec _ _ _ q=>YiK(YE p)(pool c a b d j q) |_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:YbY QG.entry_call start Yv5 bloom_call_price.
Hypothesis Calls:Yao2 QG.entry_call start c.
Hypothesis Sys:Ybv C QG.entry_call start YvI a.
Hypothesis Req:Ybv C QG.entry_call start request_program d.
Hypothesis Wd:Ybv C QG.entry_call start(Yh guestFn_process_withdrawals)w.
Hypothesis Tx:Ybv C QG.entry_call start Yet b.
Definition enough p v:=forall n,v=Some n ->Ybv C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YrG;[exact Fl|exact(YlPz start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d w p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R.
2:{ destruct(bool_decide(m=Ylhl))eqn:WdEq;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in WdEq;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi Ylhl=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Wd.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YvI,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qdl3.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qdl3.finish_paid C QG.entry_call start Qddw.YFo last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(YiK 1(YnW x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qdl3.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qdl3.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yet q)(pool c a b d(Datatypes.S j) (Seq Yet q)).
Proof. intro Q;refine(seq_ok Yet q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qddw.YFo(pool c a b d O Qddw.YFo).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaO(pool c a b d 15%nat YaO).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
exact end_done.
Qed.
End Block.
End Tail.
End Qds7.
Module Qds8.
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
Import Qau Qa8 QaP QaM QJ Qab Qad Qxb Qiz QzM.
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
Import Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qaw Qu8 Qnq QIw QW2 QNr QL1 Qb8 Qcrd QH7 QVP Qcrb QDo QM7 QPM Qcro Qcrn QSO Qcsi Qcsc QuD QF1 QAm.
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
Import QG QN QaM Qb8 QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qaw Qcv8 Qcv9 QAK QH7 QUU Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import QzM.
Import Qbs QaP QdB QG QN QJ QaT Qau Qas Qab Qad ProtectedGlobal Qaw QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb Qb8 QlD QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QeT QdDV Qd9B QcE Qb7 QdDW QdPP QdOj QdOk QdOi QdOn QcM QfH QdPD Qgf QdPK QbY QdPQ QdSU QdVx QdWh Qw3 QdWp Qc6 QdWr Qdh5 QdW3 QOH QtK QdjS Qdjm Qdjo Qdk1 QdkW QdkX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QmF Qdkz Qdfv Qdfw Qdfx Qdfu Qdgb QdSf Qdfr Qb8 QdPR Qc6 Qgf QcL Qdk QeT Qr8 Qdl0 QcM.
Import Classical_Prop.
Import QtV.
Lemma Ylhm:QdSw.covered_exit_facts_late 17.
Proof.
refine(Ybk _ _ _(Qdgb.covered_exit_facts_hold Ycw YeF)).
intros input ctxt s0 k E T b last At Visit Time.
destruct(E T b last At Visit Time)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&A&B&C&D&G&F&H&I&J&Small&R).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj A(conj B(conj C(conj D(conj G(conj F(conj H(conj I(conj J R))))))))).
Qed.
Definition fixed:N:=Qdo3.YlaF.
Definition last p:=Qdnw.allowance fixed(Y3f p).
Import QdoK.
Definition Ylhn:=match YaO with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition remainder:=match YaO with Seq _ q=>q|_=>panLang.Skip end.
Lemma Ylho:YaO=Seq(panLang.Call(Some(None,None)) (strlit "process_unchecked_system_transaction")Ylhn)remainder.
Proof. reflexivity. Qed.
Import Qdok Qdq2.
Definition Ylhp(p:prices)cap n:=covered_starts(fun _ _ s0 k=> (cap=234880305 \/limited(set_clock k s0)cap) ->Yao2 QG.entry_call(set_clock k s0)(Y3f p) ->YbY QG.entry_call(set_clock k s0)Yi8 n).
Theorem Ylhq(Ready:QdeC.YlOA) (p:prices)cap rate a b d k spent total: (forall cost,region_quote Qdnv.YlaE silent(Qdnj.known_env cost)Qddw.YFo=Some(open_value cost(fixed,Qdnw.final_sites))) ->1722000000000<=rate ->Yx9 rate YvI a ->Yx9 rate Yet b ->Yx9 rate request_program d ->Qds7.pool(last p)Qds3.withdrawal_cost(Y3f p)a b d 15%nat YaO=Some k ->k+rate*cap<=spent ->1000<=spent ->region_quote(from_beacon spent)silent block_known Yi8=Some total ->Ylhp p cap total.
Proof.
intros Final Big S T Req Price SmallCap Gap Head.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd(Yad _ _ Ycw(Qds6.Ylhk Ycw YeF rate ltac:(unfold Qdrs.least_rate;lia)))) (Yad _ _(Qdgw.covered_bloom_call_late 17 ltac:(lia) (Qdgd.covered_exit_facts_hold Ycw YeF)) (Yad _ _(Yad _ _(Qdo1.YlaS 17 ltac:(lia)Ylhm)S) (Yad _ _ T(Yad _ _ Req(Yad _ _ Qdnc.YlZa(Yad _ _ QdZY.sharp_set(Yad _ _ QdZY.sharp_root(QdeK.YlOh Ready)))))))))).
intros input ctxt s0 r((D&Facts&Wd) &CheapBloom& (Hash&System) &Rows&Request&TailPrices&SetCost&RootCost&Z)Limit Calls.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
assert(Bloom:YbY QG.entry_call(set_clock r s0)Yv5 bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);vm_compute;discriminate. }
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock r s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(YlWS(set_clock r s0)u M B U P At)as(H&Cap).
rename Rows into Loop.
pose proof(Qdnw.YlaJ fixed Final(set_clock r s0) (Y3f p)M Hash CheapBloom Calls SetCost RootCost(fun s=>QdoJ.Ylas input ctxt s0 r s D Sites)TailPrices Z rate ltac:(lia))as Done.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)YvI sys))as[(sys&Reach)|Absent].
2:{ rewrite Ylho in At,E,W.
pose proof(Qdod.Ylaw _ _ _ _ _ _ _ _ QdJ4.YkQB Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ Gap));vm_compute;discriminate. }
assert(Reduced:room u<=cap).
{ destruct Limit as[->|Limit];[|exact(Limit u At)].
destruct(QdoK.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp&Ph&Low&High)&Size).
rewrite(Yvq u hp Ph High);change(w2n Yy)with 2952790016;lia. }
pose proof(Qds7.pool_ok(last p)Qds3.withdrawal_cost(set_clock r s0) (Y3f p)rate a b d M Bloom Calls System Request Wd Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _(N.le_trans _ _ _ X(proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Reduced)))SmallCap).
Qed.
Lemma Ylhr p cap n:Ylhp p cap n ->YldE p cap n.
Proof. intro H;refine(Ybk _ _ _ H);intros i c s k J L;exact(J(or_intror L)). Qed.
Lemma Ylhs p n:Ylhp p 234880305 n ->YlQ1 p n.
Proof. intro H;refine(Ybk _ _ _ H);intros i c s k J;exact(J(or_introl eq_refl)). Qed.
End Qds8.
Module Qds9.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf Qdlg QdZe Q7Z.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition Ylht:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Section Tails.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition Ylhu(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\w2n count<=w2n len/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem Ylhv:spec_ok(strlit "rlp_list_to_slices")Ylht.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)(QdZe.YlFu)eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=Ykw ?p0 0 ?b0|-goes _ _(While _ _)_ _ _ _ _ _ _=>pose proof(N.le_trans _ _ _ Sz(YlFj p0 b0));apply YlFk in K;apply(YeY(Ylhu n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;[assumption|lia]]. }
intros l u c(o&i&arr&q& -> &Li&Ln&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;[assumption|lia]].
all:match goal with|-context[Ylhu ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;[lia|split;[assumption|lia]]].
Qed.
  Definition key_step:N:=2600+copy_most.
Definition row_specs:specs:=[(strlit "rlp_list_to_slices",Ylht);(strlit "alloc",Yfg 84);(strlit "memcpy",guarded fits copy_price YkQk); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma row_specs_ok:@specs_ok F row_specs.
Proof.
apply specs_cons;[exact Ylhv|].
apply specs_cons;[apply(QBz.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQn|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]].
Qed.
End Tails.
Ltac els:=match goal with| |- context[EL 0(?a::?r)]=>change(EL 0(a::r))with a| |- context[EL 1(?a::?b::?r)]=>change(EL 1(a::b::r))with b| |- context[EL 2(?a::?b::?c::?r)]=>change(EL 2(a::b::c::r))with c end;cbv iota beta.
Ltac freed Hx:=repeat first[progress look|els|progress unfold field,guarded,Ylht|pairs|open_guard|settle|short_copy|solve[apply Hx]].
End Qds9.
Module QdsA.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf Qdlg QdZe Q7Z Qds9.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Tails.
Variable F:Type.
Definition Ylhw:prog 64:=match Yh guestFn_decode_access_list with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))) )_)))=>q|_=>panLang.Skip end.
Definition Ylhx n:N:=5000+count_steps n+(540+key_step)*n.
Definition walking(E:env)n c a0(l:env)(_:world)(a:N):Prop:=exists j:word 64,w2n j<=w2n(n:word 64) /\l=upd(strlit "j")(ValWord j)E/\a<=a0+c*w2n j.
Theorem Ylhy a0 n w:forall kx:N ->Prop,(forall k,kx k) ->goes row_specs 60 Ylhw[(strlit "sl",panSem.RStruct[ValWord a0;ValWord n])]w 0 kx(fun _ _ _=>True) (fun _ _ k=>k<=Ylhx(w2n n)) (fun _ _ _=>True).
Proof.
intros kx Hx;unfold Ylhw,guestFn_decode_access_list,row_specs;cbn[Yh body].
freed Hx.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(strlit "slots",panSem.RStruct[_;panSem.Val(Word ?m)])]=>assert(Few:w2n m<=w2n n)by assumption;assert(Start:a<=2000+count_steps(w2n n)+540*w2n m)by(unfold after in*;lia);revert Start;generalize a;intros a1 Start;apply(YeY(walking E m key_step a1));[exists(n2w 0);split;[change(w2n(n2w 0:word 64))with 0;lia|split;[reflexivity|lia]]|]end end.
intros l u b(j&Lj& -> &Pay);match type of Lj with _<=w2n ?x=>rename x into m end;reduce;split;[apply Hx|split;intro G].
all:freed Hx.
1:{ tests;assert(E:w2n(j+n2w 1)%w=w2n j+1)by(apply YRn;pose proof(Ykd m);lia).
exists(j+n2w 1)%w;split;[rewrite E;lia|split;[reflexivity|rewrite E;unfold after,key_step in*;lia]]. }
all:unfold after,Ylhx,key_step in*;nia.
Qed.
Definition Ylhz:prog 64:=match Yh guestFn_decode_authorizations with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _ q)))_)))=>q|_=>panLang.Skip end.
Definition Yli0 n:N:=70000+count_steps n+540*n.
Theorem Yli1 f a0 n z w:forall kx:N ->Prop,(forall k,kx k) ->goes row_specs 60 Ylhz[(strlit "it",panSem.RStruct[ValWord f;ValWord a0;ValWord n;ValWord z])]w 0 kx(fun _ _ _=>True) (fun _ _ k=>k<=Yli0(w2n n)) (fun _ _ _=>True).
Proof.
intros kx Hx;unfold Ylhz,guestFn_decode_authorizations,row_specs;cbn[Yh body].
freed Hx.
all:unfold after,Yli0 in*;lia.
Qed.
End Tails.
End QdsA.
Module QdsB.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qdb QhC QZ.
Import Parameters SourceSemantics.
Import QYh Qad ProtectedGlobal.
Import Q7Z QWD Qa6 Qn4.
Import Qa0a Qx4 QaWL Qar QcFs QcFu Qap Qaz QbZ Qe7 QaR QdX QhP QdXr QdYx QdYz Qdlf Qdlg QdZe Qds9 QdsA.
Import FrameIterationWork(YPR).
Import MappedSelectedCopy(normal_bind_grades).
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma Yli2 {F} g eid arg tail(s t:state 64 F)k:evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->source_work YE(Seq(If g(Raise eid arg)panLang.Skip)tail)s=Some k ->exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(None,t) /\source_work YE tail s=Some h/\k=1+((YE(If g(Raise eid arg)panLang.Skip)+1)+h).
Proof.
intros E W0;destruct(Yhlf _ _ _ _ _ _ E)as(Z&Tail).
destruct(YPR _ _ _ _ _ E W0)as(u&j&h&G&J&Run&H& ->).
assert(Eq:evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn[ValWord];rewrite(proj2(bool_decide_spec _)eq_refl);cbn[negb];rewrite evaluate_eqn;reflexivity. }
rewrite Eq in G;injection G as<-;exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
assert(Ij:source_work YE(If g(Raise eid arg)panLang.Skip)s=Some(YE(If g(Raise eid arg)panLang.Skip)+1)).
{ rewrite YaR;cbn[work_layer];rewrite Z;cbn[ValWord];rewrite(proj2(bool_decide_spec _)eq_refl);cbn[negb];rewrite ?YaR;cbn[work_layer];reflexivity. }
rewrite Ij in J;injection J as<-;lia.
Qed.
Lemma Yli3 f n:YlFl f n<=count_steps(w2n n).
Proof. unfold YlFl;destruct(decide _);lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. unfold count_steps,count_rate;lia. Qed.
Lemma one_name {F}(s:state 64 F)x v:FLOOKUP(locals s)x=Some v ->env_is s[(x,v)].
Proof. intros H y v0 u;cbn[assoc];destruct(Ydr y x)as[->|D];[intros[= <-];rewrite H;intros[= <-];reflexivity|discriminate]. Qed.
  Theorem entry_head {F}(s t:state 64 F)hp fp sp i arr cnt lo hi sh q k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YsE s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(DecCall(strlit "it")sh(strlit "rlp_item")Yhlh q,s)=(None,t) ->source_work YE(DecCall(strlit "it")sh(strlit "rlp_item")Yhlh q)s=Some k ->exists f a n x(z u:state 64 F)h n1,evaluate(q,set_var(strlit "it")(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x])(set_locals(locals s)z))=(None,u) /\ source_work YE q(set_var(strlit "it")(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x])(set_locals(locals s)z))=Some h/\ k<=1100+count_steps(w2n n)+h/\lo<=w2n a/\w2n a+w2n n<=hi/\ mapped z/\YaI z n1 fp sp/\YbA n1 fp sp/\w2n hp<=w2n n1.
Proof.
intros M Ptr O I Lst Desc Ic Hi E W0.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ E W0)as(vs&pc&ls&rt&val&z&u&j&h&Args&Look&Call&J&Body&H& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhlg 0)=Some(ValWord(Ym7 arr i))).
{ cbn[Yhlg N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Ym7,YgU.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhlg 8)=Some(ValWord(Ym7 arr i+n2w 8)%w)).
{ cbn[Yhlg N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Ym7,YgU.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold Yhlh in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhlg 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhlg 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg4 _ _ _ R)as(a0& ->);destruct(Yg4 _ _ _ S)as(b0& ->).
pose proof(YmF _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(YmF _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAo src bytes val hi(YaAn src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as Hb;unfold sourceBase in Hb;lia).
destruct(YbBv(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
pose proof Look as Known;unfold lookup_code in Known;rewrite item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call,J end.
pose proof(run_paid F _ _ _ _ _ c1 z[ValWord src;ValWord bytes]_ j(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+YlFl f n) (YlFq F)item_known M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Call J)as(f0&a0&n0&x0&Result&Jb).
injection Result as<- <- <- <-.
pose proof(Yli3 tag size)as Lp.
exists tag,payload,size,total,z,u,h,n1;split;[exact Body|split;[exact H|split;[|split;[lia|split;[lia|split;[exact M1|split;[exact P1|split;[exact O1|exact G1]]]]]]]].
assert(St:YE(DecCall(strlit "it")sh(strlit "rlp_item")Yhlh q)<=100)by(clear;unfold YE,Yhlh,Yhlg;cbn[operand_steps List.fold_right N.eqb];vm_compute;discriminate).
lia.
Qed.
Import Q6b QhT Qad Qs1 QdIj QdXr QdYx.
Definition list_len:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word j)]=>(forall k,kx k) /\ forall a n w' k,k<=1300+count_steps(w2n n) ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Definition Yli4:specs:=[(strlit "rlp_item",item_paid)].
Lemma Yli5 F:@specs_ok F Yli4.
Proof. apply specs_cons;[exact(YlFq F)|apply specs_nil]. Qed.
Theorem Yli6 F:@spec_ok F(strlit "tx_list_item")list_len.
Proof.
apply(body_ok F Yli4 60 _ _ _ _ _(Yli5 F)Yhll eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_tx_list_item;open_step;unfold Yli4,item_paid;look;unfold after in*;try solve[apply Hx].
all:repeat els;repeat split;intros;try solve[apply Hx].
all:apply Hr;match goal with|-context[count_steps(w2n ?n)]=>match goal with K:_<=1000+YlFl ?f n|- _=>pose proof(Yli3 f n);lia end end.
Qed.
Definition Yli7 n:N:=80000+2*count_steps n+540*n.
Theorem Yli8 {F}(s t:state 64 F)hp fp sp i arr cnt lo hi sh e g k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YsE s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->let row:=DecCall(strlit "it")sh(strlit "rlp_item")Yhlh(Seq(If g(Raise e(panLang.Const(n2w 20)))panLang.Skip)Ylhz)in evaluate(row,s)=(None,t) ->source_work YE row s=Some k ->k<=100+YE(If g(Raise e(panLang.Const(n2w 20)))panLang.Skip)+Yli7(hi-lo).
Proof.
intros M Ptr O I Lst Desc Ic Hi row E W0.
destruct(entry_head s t hp fp sp i arr cnt lo hi sh _ k M Ptr O I Lst Desc Ic Hi E W0)as(f&a&n&x&z&u&h&n1&Body&H&Le&Lo&Up&M1&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in*end.
destruct(Yli2 _ _ _ _ _ _ _ Body H)as(h1&_&Body1&H1& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(goes_sound row_specs 60(row_specs_ok F)Ylhz st1 _ _ 0 _ _ _ _ M1(one_name st1 _ _ Ia) (YEl _ st1) (Yli1 f a n x _(fun _=>True)(fun _=>Logic.I))_ _ _ Body1 ltac:(discriminate)H1)as Out.
cbn[outcome]in Out;destruct Out as(? & ? &_&_&Q);rewrite N.add_0_l in Q.
pose proof(count_mono(w2n n)(hi-lo)ltac:(lia));unfold Yli0,Yli7 in*;lia.
Qed.
  Lemma Yli9 a b:a<=b ->Ylhx a<=Ylhx b.
Proof. intro H;unfold Ylhx;pose proof(count_mono a b H);pose proof(N.mul_le_mono_l a b(540+key_step)H);lia. Qed.
Definition YliA n:N:=20000+4*count_steps n+Ylhx n.
Theorem YliB {F}(s t:state 64 F)hp fp sp i arr cnt lo hi k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YsE s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(YEm,s)=(None,t) ->source_work YE YEm s=Some k ->k<=YliA(hi-lo).
Proof.
intros M Ptr O I Lst Desc Ic Hi E W0;pose proof(w2n_lt hp)as Hfit.
assert(Shape:exists sh1 e1 a1 sh2 e2 a2 sh4,YEm=DecCall(strlit "it")sh1(strlit "rlp_item")Yhlh(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1(panLang.Const a1))panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2(panLang.Const a2))panLang.Skip) (DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)] (DecCall(strlit "sl")sh4(strlit "tx_list_item")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 1)]Ylhw))))))by(do 7 eexists;reflexivity).
destruct Shape as(sh1&e1&a1&sh2&e2&a2&sh4&Shape);rewrite Shape in E,W0;clear Shape.
destruct(entry_head s t hp fp sp i arr cnt lo hi _ _ k M Ptr O I Lst Desc Ic Hi E W0)as(tag&payload&size&total&z&u&h&n1&Body&H&Le&Lo&Up&M1&P1&O1&G1).
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in*end.
destruct(Yli2 _ _ _ _ _ _ _ Body H)as(h1&_&Body1&H1& ->);clear Body H.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body1 H1)as(vs2&pc2&ls2&rt2&val2&z2&u2&j2&h2&Args2&Look2&Call2&J2&Body2&H2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcmF c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
assert(Room2:w2n cnt2*16<dimword 64)by(destruct(YbBj c2 z2 n1 fp sp _ M1 P1 O1 Call2)as(cc&Eq&Cb&_);injection Eq as<-;change(w2n cnt2<=1944059872)in Cb;change(dimword 64)with 18446744073709551616;lia).
destruct(YaGT c2 z2 n1 fp sp _ M1 P1 O1 Call2)as(cc&Eq&Fr);injection Eq as<-;destruct(Fr Room2)as(Lim&P2&O2&_&_);clear Fr.
pose proof(run_paid F _ _ _ _ _ c2 z2[ValWord payload;ValWord size]_ j2(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n) (Ylhv F)slices_lookup M1 eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k _ Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Call2 J2)as(aa&nn&Eq&Pay2);injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in*end.
destruct(Yli2 _ _ _ _ _ _ _ Body2 H2)as(h3&G2&Body3&H3& ->).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 1 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p1&b1& (Dp&Dn) &L0&_&S0).
change(w2n(n2w 2:word 64))with 2 in*.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body3 H3)as(vs3&pc3&ls3&rt3&val3&z3&u3&j3&h4&Args3&Look3&Call3&J3&Body4&H4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
rewrite C2 in Look3.
set(limit:=Yab n1(n2w(2*16)))in*.
pose proof(proj1(proj2 O2))as Top;change scratchStart with 2952790016 in Top.
assert(Cell:w2n(Ym7 n1(n2w 1))=w2n n1+16).
{ change(Ym7 n1(n2w 1))with(n1+n2w 16)%w;rewrite sum_value;change(w2n(n2w 16:word 64))with 16;[reflexivity|unfold wrap;lia]. }
assert(Cell8:w2n(Ym7 n1(n2w 1)+n2w 8)%w=w2n n1+24).
{ rewrite sum_value;rewrite Cell;change(w2n(n2w 8:word 64))with 8;[lia|unfold wrap;lia]. }
destruct(YbBv(strlit "tx_fixed_bytes")_ pc3 ls3 rt3(set_locals ls3(dec_clock st2))z3 _(Ym7 n1(n2w 1))ltac:(vm_compute;reflexivity)Look3 M2 Call3 _ _ _ P2 O2 ltac:(lia))as(n3&P3&O3&G3&Mem3).
destruct(YbBv(strlit "tx_fixed_bytes")_ pc3 ls3 rt3(set_locals ls3(dec_clock st2))z3 _(Ym7 n1(n2w 1)+n2w 8)%w ltac:(vm_compute;reflexivity)Look3 M2 Call3 _ _ _ P2 O2 ltac:(lia))as(_&_&_&_&Mem8).
pose proof(YI _ _ _ _ Call3 M2)as M3.
pose proof Look3 as Known;unfold lookup_code in Known;rewrite YadW in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3,J3 end.
pose proof(run_paid F _ _ _ _ _ c3 z3[ValWord n1;ValWord(n2w 0);ValWord(n2w 20)]_ j3(fun _ k=>k<=2000) (fixed_item_ok F)YadW M2 eq_refl eq_refl(fun w=>conj(fun _ _=>Logic.I)(fun v w' k Hk _ _=>Hk))Call3 J3)as Pay3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in*end.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body4 H4)as(vs4&pc4&ls4&rt4&val4&z4&u4&j4&h5&Args4&Look4&Call4&J4&Body5&H5& ->).
assert(Eb:FLOOKUP(locals st3)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord(n2w 2)]))by(unfold st3;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ea).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Eb in Args4;cbn in Args4;injection Args4 as<-.
assert(C3:code st3=Yi)by exact(proj1 M3).
unfold lookup_code in Look4;rewrite C3,Yhll in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of Call4 with evaluate(_,?st)=_=>set(c4:=st)in*end.
assert(Ar:Ya c4(strlit "arr")n1)by(unfold c4,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c4(strlit "i")(n2w 1))by(unfold c4,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c4 n1(n2w 1)p1 b1)by(split;[exact(eq_trans Mem3 Dp)|exact(eq_trans Mem8 Dn)]).
destruct(Yhlk c4 z4 n1(n2w 1)p1 b1(w2n payload+w2n size)val4 M3 Ar Ix Dc S0 ltac:(lia)Call4)as(a&m& -> &Am&Em).
pose proof(YI _ _ _ _ Call4 M3)as M4.
pose proof(run_paid F _ _ _ _ _ c4 z4[ValWord n1;ValWord(n2w 1)]_ j4(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1300+count_steps(w2n n)) (Yli6 F)Yhll M3 eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Call4 J4)as(a5&m5&Eq&Pay4);injection Eq as<- <-.
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in*end.
assert(Sl:FLOOKUP(locals st4)(strlit "sl")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold st4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(goes_sound row_specs 60(row_specs_ok F)Ylhw st4 _ _ 0 _ _ _ _ M4(one_name st4 _ _ Sl) (YEl _ st4) (Ylhy a m _(fun _=>True)(fun _=>Logic.I))_ _ _ Body5 ltac:(discriminate)H5)as Out.
cbn[outcome]in Out;destruct Out as(? & ? &_&_&Q);rewrite N.add_0_l in Q.
pose proof(count_mono(w2n size)(hi-lo)ltac:(lia));pose proof(count_mono(w2n m)(hi-lo)ltac:(lia)).
pose proof(Yli9(w2n m)(hi-lo)ltac:(lia))as Sm.
clear -Le Pay2 Pay3 Pay4 Q Sm H H0.
unfold YliA;unfold YE in*;cbn[operand_steps List.fold_right]in*;lia.
Qed.
End QdsB.
Module QdsC.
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
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4.
Import QJ Qe7 Qap QaO Qhz QaR Qpu Qc6 Qch.
Import Classical.
Import QcM Qw3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variables C Extra:N.
Definition spare(r:option(panSem.result 64)):N:=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>Extra end.
Definition YNP(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k+owed C r t<=b+spare r+C*room s/\(resumes r=true ->has_heap t).
  Definition spared(r:option(panSem.result 64)):N:=match r with Some(panSem.Return _)=>0|_=>Extra end.
Definition YliC(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k+owed C r t<=b+spared r+C*room s/\(resumes r=true ->has_heap t).
Definition YliD root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->YliC s p b.
Lemma YliE s p b:YNP s p b ->YliC s p b.
Proof. intros P r t k E Nt W;destruct(P r t k E Nt W)as(A&Y);split;[assert(spare r<=spared r)by(destruct r as[[]|];cbn[spare spared];lia);lia|exact Y]. Qed.
Lemma call_split p b(s:state 64 F):floor_ok p=true ->mapped s ->has_heap s -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=b+spared r) ->YliC s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(Yew p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(Yew p s t r Ok M H E R));nia|lia].
Qed.
  Lemma YliF p b(s:state 64 F):floor_ok p=true ->mapped s ->has_heap s -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=b+spare r) ->YNP s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(Yew p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(Yew p s t r Ok M H E R));nia|lia].
Qed.
Lemma YYH p a b(s:state 64 F):YNP s p a ->a<=b ->YNP s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(A&Y);split;[lia|exact Y]. Qed.
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;cbn[spare];rewrite ?N.add_0_r;nia.
Theorem YliG D d g body price(I:state 64 F ->Prop):floor_ok body=true ->1<=d ->YE(While g body)+price<=D*d -> (forall s v,I s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->YNP(dec_clock s)body price) -> (forall s v r u,I s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->evaluate(body,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+d<=room s/\I u) ->forall s,I s ->mapped s ->has_heap s ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While g body)s=Some k ->k+owed(C+D)r t<=2*YE(While g body)+price+spare r+(C+D)*room s/\(resumes r=true ->has_heap t).
Proof.
intros Fl Pos Rate Pay step s;remember(room s)as n eqn:Rn;revert s Rn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->Is M H r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ Is M H G Nz B)as next.
destruct(YaB YE body(dec_clock s))as[j J].
destruct(Pay s v Is M H G Nz _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
pose proof(Yew body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];try(destruct(Low eq_refl)as(Low' &_));nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct(next ltac:(auto))as(smaller&Iu);destruct(YaB YE(While g body)u)as[h Hw];destruct(IH(room u)ltac:(lia)u eq_refl Iu(YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[|exact Y2];assert(D*(room u+d)<=D*room s)by(apply N.mul_le_mono_l;exact smaller);nia.
Qed.
  Section Quote.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable marks sites:prog 64 ->option N.
Fixpoint needs(p:prog 64):bool:=match marks p,sites p with None,None=>match p with|Seq a b|If _ a b=>needs a||needs b|Dec _ _ _ b=>needs b|While _ b=>true|DecCall _ _ f _ b=>match rate f with Some _=>true|None=>needs b end|panLang.Call _ f _=>match rate f with Some _=>true|None=>false end|_=>false end|_,_=>true end.
Definition YliH k sh f l q:option N:=match sites(DecCall k sh f l q)with Some n=>Some n|None=>YkVX prices rate k sh f l end.
Fixpoint once_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>match marks p with Some n=>Some n|None=>if needs p then match p with|Seq a b=>plus(Some 1) (plus(once_quote fuel a) (once_quote fuel b)) |If _ a b=>match once_quote fuel a,once_quote fuel b with Some x,Some y=>Some(YE p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YE p)) (once_quote fuel b) |DecCall k sh f l b=>plus(Some(YE p)) (plus(YliH k sh f l b) (once_quote fuel b)) |panLang.Call(Some(_,None))f _=>if Yg5 p then plus(Some(YE p)) (YkVQ prices rate f)else None|_=>None end else if floor_ok p then plain p else None end end.
Fixpoint site_list(p:prog 64):list(prog 64*N):=match marks p with Some _=>[]|None=>match sites p with Some n=>[(p,n)]|None=>[]end++match p with|Seq a b|If _ a b=>site_list a++site_list b|Dec _ _ _ b|DecCall _ _ _ _ b=>site_list b|_=>[]end end.
Definition Ylf4 root start(p:prog 64)n:=match p with DecCall k sh f l q=>forall s body ls rt,reached root start(DecCall k sh f l q)s ->mapped s ->has_heap s ->QJ.entry_call s f l body ls rt ->YliC(set_locals ls(dec_clock s))body n|_=>True end.
Variables(root:prog 64) (start:state 64 F).
Variable YNS:forall p n,plain p=Some n ->YbY root start p n.
Variable YIK:YhX root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->YliD root start body n.
End Quote.
End Rules.
End QdsC.
Module QdsD.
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
Import QT Qap QQ QN Qbt QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4.
Import QJ Qe7 Qap QaO Qhz QaR Qpu Qc6.
Import Classical.
Import QcM Qw3 QdsC.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Here.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YNP F C Extra).
Lemma YliI key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed C o z<=YE(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma seq_here p q a b(s:state 64 F):once s p a ->(forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->once u q b) ->mapped s ->has_heap s ->once s(Seq p q) (1+(a+b)).
Proof.
intros P Q M H r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof P as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+spare Extra(Some z)+C*room s);lia|exact Y].
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes spare spared]in X.
destruct(Q u ltac:(first[exact L|reflexivity]) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+spare Extra r+C*room s);lia|exact Y2].
Qed.
Lemma YliJ key sh f args q a b(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->YliC C Extra(set_locals ls(dec_clock s))body a) -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma YliK key sh f args q a b(s:state 64 F): (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->@Yb7 F YE body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q M H r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(Yew _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yb7 F YE body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Here.
End QdsD.
Module QdsE.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi4 Qdx Qad ProtectedGlobal.
Import Q7Z QWD Qa6.
Import Qa0a Qx4 QaWL Qar QcFs QcFu Qap Qaz QbZ Qe7 QaR Qbt QdX QdXr QdYx QdYz Qdlf Qdlg QdZe Qds9.
Import FrameIterationWork(YPR).
Import MappedSelectedCopy(normal_bind_grades).
Import Q6b QhT Qad Qc6 QcM QdW0 QdZ3 Qdlh QdsB QdsC QdsD QcFt Qmd.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YKn:N:=251658240.
Definition Yzv:N:=Eval vm_compute in record_step.
Definition list_flat:N:=Eval vm_compute in 1000+count_steps YKn+540*YKn.
Lemma YliL k(n len:word 64):w2n len<=YKn ->w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->k<=list_flat.
Proof.
intros Len Hn Hk;pose proof(count_mono(w2n len)YKn Len)as C;pose proof(N.le_trans _ _ _ Hn Len)as Nn.
assert(Eq:list_flat=1000+count_steps YKn+540*YKn)by(vm_compute;reflexivity);rewrite Eq.
generalize dependent(count_steps YKn);generalize dependent YKn;intros;lia.
Qed.
Section ListLoop.
Context {F:Type}.
Variables(row:prog 64) (width gain cheap dear rate:N).
Definition YliM:=While YZ1 row.
Definition YliN:=DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[Var Local(strlit "p");Var Local(strlit "len")] (DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YB3;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YliM YLI))).
Definition standing(hp fp sp arr cnt recs i:word 64)lo hi(s:state 64 F):Prop:=mapped s/\YaI s hp fp sp/\YbA hp fp sp/\Ya s(strlit "recs")recs/\Ya s(strlit "i")i/\ FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) /\YsE s arr(w2n cnt)lo hi/\ hi<=w2n arr/\w2n arr+w2n cnt*16<=w2n recs/\w2n recs+w2n cnt*width<=w2n hp.
Hypothesis Short:width<=120.
Hypothesis Gain:1<=gain.
Hypothesis Ordinary:ordinary_or_raise row=true.
Hypothesis Alloc_floor:floor_ok(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YB3;panLang.Const(n2w width)]]panLang.Skip)=true.
Hypothesis Floor:floor_ok row=true.
Hypothesis Keeps_recs:QaO.framed(strlit "recs")row=true.
Hypothesis Keeps_lst:QaO.framed(strlit "lst")row=true.
Hypothesis Stride:nested_stride(strlit "i")row=Some 1.
Hypothesis Row_cost:forall hp fp sp arr cnt recs i lo hi s t k,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->hi-lo<=YKn ->evaluate(row,s)=(None,t) ->source_work YE row s=Some k ->k<=cheap.
Hypothesis Row_keeps:forall hp fp sp arr cnt recs i lo hi s t,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->evaluate(row,s)=(None,t) ->exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\(forall a,w2n a+8<=w2n recs ->memory t a=memory s a).
Hypothesis Row_dear:@Yb7 F YE row dear.
Hypothesis Dear:dear<=cheap+Yzv.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(row,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+gain<=room s.
Hypothesis Rate:YE YliM+cheap<=rate*gain.
Lemma YliO(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s YZ1=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold YZ1,YB3 in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Definition stand lo hi(s:state 64 F):=exists hp fp sp arr cnt recs i,standing hp fp sp arr cnt recs i lo hi s.
Theorem loop_paid lo hi s:hi-lo<=YKn ->stand lo hi s ->has_heap s ->YNP rate Yzv s YliM(2*YE YliM+cheap).
Proof.
intros Len St H.
refine(YliG 0 Yzv rate gain YZ1 row cheap(stand lo hi)Floor Gain Rate _ _ s St _ H).
- intros u v(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz.
destruct St' as(M' &P&O&R&I&L&D&Rest).
pose proof(YliO u i arr cnt v I L G Nz)as Lt.
apply YliF;[exact Floor|exact M|exact Hu|];intros r t k E Nt W0.
pose proof(Ytb row Ordinary _ _ _ E)as Exit.
destruct r as[o|];[|cbn[spare];pose proof(Row_cost hp fp sp arr cnt recs i lo hi(dec_clock u)t k(conj M'(conj P(conj O(conj R(conj I(conj L(conj D Rest)))))))Lt Len E W0);lia].
pose proof(Row_dear(dec_clock u)_ _ _ M E Nt W0);destruct o;cbn[QfR.YaBb]in Exit;try contradiction;cbn[spare];lia.
- intros u v r z(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz E Res.
split;[exact(Shrinks(dec_clock u)r z M Hu E Res)|].
destruct St' as(M' &P&O&R&I&L&D&B0&B1&B2).
pose proof(YliO u i arr cnt v I L G Nz)as Lt.
pose proof(Ytb row Ordinary _ _ _ E)as Exit.
destruct Res as[->| ->];[|destruct Exit].
assert(Sd:standing hp fp sp arr cnt recs i lo hi(dec_clock u))by exact(conj M'(conj P(conj O(conj R(conj I(conj L(conj D(conj B0(conj B1 B2))))))))).
destruct(Row_keeps hp fp sp arr cnt recs i lo hi(dec_clock u)z Sd Lt E)as(next&Pz&Oz&Grow&Mem).
exists next,fp,sp,arr,cnt,recs,(i+n2w 1)%w.
pose proof(w2n_lt hp)as Fit.
split;[exact(YI _(dec_clock u)_ _ E M)|split;[exact Pz|split;[exact Oz|split;[|split;[|split;[|split;[|split;[exact B0|split;[exact B1|lia]]]]]]]]].
+unfold Ya;rewrite(QaO.Ybf _ row Keeps_recs _ _ _ E Logic.I);exact R.
+pose proof(Yhx(strlit "i")row 1 Stride(dec_clock u)i I)as Next;rewrite E in Next;exact Next.
+rewrite(QaO.Ybf _ row Keeps_lst _ _ _ E Logic.I);exact L.
+apply(descriptors_frame(dec_clock u)z arr(w2n cnt)lo hi D ltac:(lia));intros a A B;apply Mem;lia.
- destruct St as(? & ? & ? & ? & ? & ? & ? & (M&_));exact M.
Qed.
Definition YliP:N:=YE YliN+(list_flat+(20+(84+(20+(1+((2*YE YliM+cheap)+YE YLI)))))).
Lemma YliQ(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YKn ->YliC rate Yzv s(Yh guestFn_rlp_list_to_slices)list_flat.
Proof.
intros M H P L Ls Len;apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
pose proof(slices_price F _ _ _ _ M E Nt W0)as Any.
assert(Dr:slices_cost<=Yzv)by(vm_compute;discriminate).
destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _ s t[ValWord p;ValWord len]_ k(fun _ k=>k<=list_flat)(Ylhv F)slices_lookup M Ls eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hn Hk=>YliL k n len Len Hn Hk))E W0)as Q;cbv beta in Q;lia.
Qed.
Lemma YliR:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->@Yb7 F YE body 84.
Proof. intros ps body rt D;refine(Yan0 _ _ _ _ _ D _);vm_compute;reflexivity. Qed.
Lemma YliS(s:state 64 F):mapped s ->has_heap s ->YNP rate Yzv s YLI(YE YLI).
Proof.
intros M H;apply YliF;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YLI in*;rewrite YaR in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Theorem YliT hp fp sp p len(s:state 64 F):mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YKn ->has_heap s ->YNP rate Yzv s YliN YliP.
Proof.
intros M P0 O0 Ps Ls Lim Len H.
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[Var Local(strlit "p");Var Local(strlit "len")]=Some vs ->vs=[ValWord p;ValWord len]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-;reflexivity. }
refine(YYH _ _ _ _ _ _(YliJ rate Yzv(strlit "lst")_ _ _ _ list_flat(20+(84+(20+(1+((2*YE YliM+cheap)+YE YLI)))))s _ _ M H)_);[| |unfold YliP,YliN;apply N.le_refl].
- intros vs pc ls rt A L;rewrite(Arg vs A)in L.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch goal with|-YliC _ _ ?st _ _=>refine(YliQ st p len M H _ _ eq_refl Len)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs pc ls rt sl mid A L Call Mm Hm;rewrite(Arg vs A)in L;clear vs A Arg.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")p)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcmF c0 mid hp fp sp p len sl M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBj c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord&_).
injection Sl as<-.
lazymatch goal with|-YNP _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YB3=Some(ValWord n))by(unfold bound,YB3;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Arg:forall vs,extra.OPT_MMAP(eval bound)[Panop Mul[YB3;panLang.Const(n2w width)]]=Some vs ->vs=[ValWord(n*n2w width)%w]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Cnt in A;injection A as<-;reflexivity. }
refine(YYH _ _ _ _ _ _(YliK rate Yzv(strlit "recs")_ _ _ _ 84(20+(1+((2*YE YliM+cheap)+YE YLI)))bound _ _ _ Mm Hm)_); [| | |assert(YE(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YB3;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YliM YLI)))<=20)by(unfold YB3,YE;cbn[operand_steps List.fold_right];lia);lia].
+exact YliR.
+exact Alloc_floor.
+intros vs pc ls rt rv z A L Alloc Mz Hz;rewrite(Arg vs A)in L;rewrite C in L.
set(q:=Yab hp(n2w(w2n n*16)))in*.
destruct(YAC _ _ _ _(dec_clock bound)z q fp sp rv C At Ord L Alloc)as(-> &Room&Ptr&Ok&AllocMem).
lazymatch goal with|-YNP _ _ ?st _ _=>set(st1:=st)in*end.
refine(YYH _ _ _ _ _ _(YliI rate Yzv _ _ _ _(1+((2*YE YliM+cheap)+YE YLI))st1 _ Mz Hz)_); [|assert(Sd:YE(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YliM YLI))<=20)by(unfold YE;cbn[operand_steps];lia);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YNP _ _ ?st _ _=>set(entry:=st)in*end.
assert(Size:w2n(n*n2w width)%w=w2n n*width).
{ change(w2n n<=1944059872)in Bnd;assert(Wd:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold word_mul;rewrite Wd,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;nia. }
rewrite Size in Room.
refine(seq_here rate Yzv YliM YLI _ _ entry _ _ Mz Hz).
*refine(loop_paid(w2n p)(w2n p+w2n len)entry ltac:(lia)_ Hz).
exists(Yab q(n*n2w width)%w),fp,sp,hp,n,q,(n2w 0).
split;[exact Mz|split;[exact Ptr|split;[exact Ok|split;[|split;[|split;[|split;[|split;[exact Lim|split;[exact Start|exact Room]]]]]]]]].
-- unfold entry,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold YsE,descriptor in*;change(memory entry)with(memory z);rewrite AllocMem;exact D0.
*intros u _ Mu Hu;exact(YliS u Mu Hu).
Qed.
End ListLoop.
End QdsE.
Module QdsF.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi4 QYh ProtectedGlobal.
Import Q7Z QWD Qa6 Qn4.
Import Qa0a Qar Qap Qaz QbZ Qe7 QaR QdX QdXr QdYx QdYz Qdlf Qdlg QdZe Qds9.
Import FrameIterationWork(YPR).
Import MappedSelectedCopy(normal_bind_grades).
Import QcM QdW0 QdZ3 Qdlh QdsB QdsC Qa7Z QdsE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YliU:N:=Eval vm_compute in YliA YKn.
Definition YliV:N:=Eval vm_compute in 200+Yli7 YKn.
Definition YEh:N:=Eval vm_compute in(YE(While YZ1 YEm)+YliU)/32+1.
Definition YliW:N:=Eval vm_compute in YliP YEm 24 YliU.
Definition YliX:N:=Eval vm_compute in YliP auth_row 120 YliV.
Lemma YliY a b:a<=b ->YliA a<=YliA b.
Proof. intro H;pose proof(count_mono a b H);pose proof(Yli9 a b H);unfold YliA;lia. Qed.
Lemma YliZ a b:a<=b ->Yli7 a<=Yli7 b.
Proof. intro H;pose proof(count_mono a b H);unfold Yli7;lia. Qed.
Section Lists.
Context {F:Type}.
Theorem Ylia hp fp sp p len(s:state 64 F):mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YKn ->has_heap s ->YNP YEh Yzv s(Yh guestFn_decode_access_list)YliW.
Proof.
change(Yh guestFn_decode_access_list)with(YliN YEm 24).
refine(YliT YEm 24 32 YliU record_step YEh _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(YliB u t hp0 fp0 sp0 i arr cnt lo hi k M P O I L D Lt ltac:(lia)E W0)_).
exact(YliY _ _ Small).
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
destruct(YbC4 u t hp0 fp0 sp0 M P O E)as(next&Pn&On&Grow).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;refine(YbBy u t hp0 fp0 sp0 recs i a M P O R I _ ltac:(lia)E).
intros off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(w2n_lt hp0);pose proof(YbC6 recs i off ltac:(lia)Sm)as B;rewrite<-Eq in B;lia.
- exact(record_work F).
- intros u r z M H E Res;exact(YlA4 F u r z M H E Res).
Qed.
Theorem Ylib hp fp sp p len(s:state 64 F):mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YKn ->has_heap s ->YNP YEh Yzv s(Yh guestFn_decode_authorizations)YliX.
Proof.
change(Yh guestFn_decode_authorizations)with(YliN auth_row 120).
refine(YliT auth_row 120 96 YliV grant_step YEh _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(Yli8 u t hp0 fp0 sp0 i arr cnt lo hi _ _ _ k M P O I L D Lt ltac:(lia)E W0)_).
pose proof(YliZ _ _ Small)as Le.
assert(Eq:YliV=200+Yli7 YKn)by(vm_compute;reflexivity);rewrite Eq.
lazymatch goal with|-100+?x+_<=_=>assert(x<=20)by(vm_compute;discriminate)end;lia.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
assert(Fit:w2n recs+120*w2n cnt<=dimword 64)by(pose proof(w2n_lt hp0);lia).
destruct(YbCw u t recs i(w2n cnt)arr M R I Lt Fit ltac:(lia)E hp0 fp0 sp0 P O ltac:(lia))as(next&Pn&On&Grow&_).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;destruct(YbCw u t recs i(w2n cnt)a M R I Lt Fit Low E hp0 fp0 sp0 P O ltac:(lia))as(_&_&_&_&Same);exact Same.
- exact(grant_work F).
- intros u r z M H E Res;exact(YlA5 F u r z M H E Res).
Qed.
End Lists.
End QdsF.
Module QdsG.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6.
Import Qa0a Qap Qaz QbZ Qe7 QaR Qbt QdX QhP QdXr QdYx QdYz Qdlf Qdlg QdZe Qds9.
Import FrameIterationWork(YPR).
Import MappedSelectedCopy(normal_bind_grades).
Import Qc6 QcM QdW0 QdZ3 Qdlh QdsC QdsE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf QdJk QdVz Qdlh QdX.
  Section Credit.
Context {F:Type}.
Local Abbreviation paid C:=(YNP C 0).
  Lemma bind_credit C dear key sh f args q b(s:state 64 F): (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->@Yb7 F YE body dear) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall vs body ls rt v z j,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YE body(set_locals ls(dec_clock s))=Some j ->mapped z ->has_heap z ->exists rest,paid C(set_var key v(set_locals(locals s)z))q rest/\j+rest+C*room z<=b+C*room s) ->dear<=b ->mapped s ->has_heap s ->paid C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+b).
Proof.
intros P Ok Q Cap M H r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(Yew _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yb7 F YE body dear).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z j ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])J Mz Y)as(rest&Qr&Cr);destruct(Qr o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
  Definition Ylic:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,w2n n<=Yg9 ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Definition Ylid(count:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\w2n count<=Yg9.
Theorem Ylie:@spec_ok F(strlit "rlp_list_to_slices")Ylic.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)(QdZe.YlFu)eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;try solve[apply Hx].
all:match goal with Sz:w2n ?n<=Ykw _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yg9)by(eapply N.le_trans;[exact Sz|apply YkO5;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(YeY(Ylid n))end.
{ eexists _,_,_,_,_;split;[reflexivity|exact Bn]. }
intros l u c(o&i&arr&q&le& -> &Ln);reduce;look;tests;try solve[apply Hx].
all:try solve[apply Hr;assumption].
all:eexists _,_,_,_,_;split;[reflexivity|exact Ln].
Qed.
  Lemma Ylif(c z:state 64 F)vs v:mapped c ->has_heap c ->locals c=FEMPTY|++list.ZIP([strlit "p";strlit "len"],vs) ->List.map(shape_of(a:=64))vs=[One;One] ->evaluate(Yh guestFn_rlp_list_to_slices,c)=(Some(panSem.Return v),z) ->exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\w2n n<=Yg9/\room z+16*w2n n<=room c.
Proof.
intros M H L Sh E;destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh.
pose proof(YEl _ c)as W;lazymatch type of W with YOa _ ?w=>set(w0:=w)in W end.
destruct(YaB YE(Yh guestFn_rlp_list_to_slices)c)as[k K].
destruct(Ylie _ _ _ QdZe.YlFu c _[ValWord p;ValWord len] (fun _=>True)(fun v _ _=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\w2n n<=Yg9)M W L eq_refl(conj(fun _=>Logic.I)(fun a n w' k Hn=>ex_intro _ a(ex_intro _ n(conj eq_refl Hn))))_ _ _ E ltac:(discriminate)K)as(w1&W1&a&n& -> &Few).
destruct(Yl9w F _ _ _ QdZe.YlFu c _[ValWord p;ValWord len] (fun _=>True) (fun v w' _=>forall a n:word 64,v=panSem.RStruct[ValWord a;ValWord n] ->space w'+w2n(n*n2w 16)%w<=space w0)M W L eq_refl(conj(fun _=>Logic.I)(conj(proj1(YkZS c _ W)H)(fun v w' k _ _ Q=>Q)))_ _ _ E ltac:(discriminate)K)as(w2&W2&Q).
exists a,n;split;[reflexivity|split;[exact Few|]].
pose proof(Q a n eq_refl)as Q1;rewrite<-(YkZR z _ W2),<-(YkZR c _ W)in Q1.
assert(Size:w2n(n*n2w 16)%w=16*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 16:word 64))with 16;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite Size in Q1;exact Q1.
Qed.
End Credit.
Check @Ylif.
End QdsG.
Module QdsH.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi4 QYh Qdx ProtectedGlobal.
Import Q7Z QWD Qa6.
Import Qa0a QcFs Qap Qaz QbZ Qe7 QaR Qbt QdX QdXr QdYx QdYz Qdlf Qdlg QdZe Qds9.
Import FrameIterationWork(YPR).
Import MappedSelectedCopy(normal_bind_grades).
Import Qc6 QcM QdW0 QdZ3 Qdlh QdsC QdsD QdsE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf QdJk QdVz Qdlh QdX QdsG.
  Definition entry_rate:N:=Eval vm_compute in(YE(While YZ1 YEm)+record_step)/72+1.
Section Records.
Context {F:Type}.
Local Abbreviation paid:=(YNP entry_rate 0).
Local Abbreviation loop:=(While YZ1 YEm).
Definition loop_steps:N:=YE loop.
Lemma entry_fits:loop_steps+record_step<=entry_rate*72.
Proof. vm_compute;discriminate. Qed.
Lemma below_count(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s YZ1=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold YZ1,YB3 in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Local Opaque entry_rate record_step.
Section Body.
Variable guard:exp 64.
Variable body:prog 64.
Hypothesis Below:forall(s:state 64 F)i arr cnt v,Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Hypothesis Work:@Yb7 F YE body record_step.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+32<=room s.
Hypothesis Fl:floor_ok body=true.
Hypothesis Ex:ordinary_or_raise body=true.
Hypothesis St:nested_stride(strlit "i")body=Some 1.
Hypothesis Fr:QaO.framed(strlit "lst")body=true.
Hypothesis Fits:YE(While guard body)+record_step<=entry_rate*72.
Theorem body_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s(While guard body) (2*YE(While guard body)+record_step+entry_rate*(40*m)).
Proof.
induction m as[|m IH]using N.peano_ind;intros s i M H I L Left r t k E good W;unfold spare.
all:assert(Zero:forall r0:option(panSem.result 64),spare 0 r0=0)by(intros[[]|];reflexivity).
all:change(match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>0 end)with(spare 0 r);rewrite Zero.
all:rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
all:pose proof(evaluate_eqn(While guard body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
all:destruct(eval s guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
all:destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
all:assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
all:pose proof(Below s i arr cnt v I L G Nz)as Lt.
{ lia. }
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaB YE body(dec_clock s))as[j J].
pose proof(Work(dec_clock s)_ _ _ M B nt J)as Pay.
pose proof(Yew body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaR,J in W.
pose proof(Ytb body Ex _ _ _ B)as Exit.
destruct res as[res|].
- destruct res;cbn[QfR.YaBb]in Exit;try contradiction;cbn[Ykp]in W;injection W as<-;injection E0 as -> ->;(split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low1&_);apply(N.mul_le_mono_l _ _ entry_rate)in Low1);lia|first[discriminate|intros _;exact(proj2(Low eq_refl))]]).
- cbn[Ykp]in W;destruct(YaB YE(While guard body)u)as[h Hw].
pose proof(Shrinks(dec_clock s)None u M H B(or_introl eq_refl))as Smaller;change(room(dec_clock s))with(room s)in Smaller.
assert(Iu:Ya u(strlit "i")(i+n2w 1)%w).
{ pose proof(Yhx(strlit "i")body 1 St(dec_clock s)i I)as Next;rewrite B in Next;exact Next. }
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt])).
{ rewrite(QaO.Ybf _ body Fr _ _ _ B Logic.I);exact L. }
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd cnt);lia).
destruct(IH u _(YI _ _ _ _ B M)(proj2(Low eq_refl))Iu Lu ltac:(rewrite Ei;lia)_ _ _(eq_sym E0)good Hw)as(X&Y).
rewrite Zero in X;rewrite Hw in W;injection W as<-;split;[|exact Y].
assert(entry_rate*(room u+32)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Smaller).
replace(40*N.succ m)with(40*m+40)by lia;rewrite N.mul_add_distr_l in*;lia.
Qed.
End Body.
Theorem loop_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s loop(2*loop_steps+record_step+entry_rate*(40*m)).
Proof.
refine(body_credit YZ1 YEm below_count(record_work F) (YlA4 F)_ _ _ _ entry_fits arr cnt m).
all:vm_compute;reflexivity.
Qed.
Lemma return_paid(s:state 64 F):mapped s ->has_heap s ->paid s YLI(YE YLI).
Proof.
intros M H;apply YliF;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YLI in*;rewrite YaR in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Definition loop_flat:N:=20+(1+((2*loop_steps+record_step)+YE YLI)).
Definition tables_flat:N:=20+(84+loop_flat).
Definition list_flat:N:=100+(slices_cost+tables_flat).
Local Opaque slices_cost.
Theorem records_credit(s:state 64 F):mapped s ->has_heap s ->paid s(Yh guestFn_decode_access_list)list_flat.
Proof.
intros M H;change(Yh guestFn_decode_access_list)with(YliN YEm 24);unfold YliN,YliM.
refine(YYH _ _ _ _ _ _(bind_credit entry_rate slices_cost(strlit "lst")_ _ _ _(slices_cost+tables_flat)s _ _ _(N.le_add_r _ _)M H)_); [| | |unfold list_flat;assert(YE(YliN YEm 24)<=100)as Q by(vm_compute;discriminate);unfold YliN,YliM in Q;lia].
- intros ps b rt D;rewrite slices_lookup in D;injection D as<- <- <-;exact(slices_price F).
- vm_compute;reflexivity.
- intros vs b ls rt sl mid j A L Call J Mm Hm;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call,J end.
pose proof(slices_price F c0 _ _ _ M Call ltac:(discriminate)J)as Pj.
assert(Sh:List.map(shape_of(a:=64))vs=[One;One]).
{ cbn[extra.OPT_MMAP]in A;destruct(eval s _)as[v1|]in A;[|discriminate A];destruct(eval s _)as[v2|]in A;[|discriminate A];injection A as<-;apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape;inversion Shape as[|? ? ? ? S1 R1];inversion R1 as[|? ? ? ? S2 R2];cbn in S1,S2;cbn[List.map];rewrite<-S1,<-S2;reflexivity. }
destruct(Ylif c0 mid vs sl M H eq_refl Sh Call)as(a&n& -> &Few&Sm);change(room c0)with(room s)in Sm.
exists(tables_flat+entry_rate*(16*w2n n));split;[|assert(entry_rate*(room mid+16*w2n n)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Sm);rewrite N.mul_add_distr_l in*;lia].
lazymatch goal with|-YNP _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YB3=Some(ValWord n))by(unfold bound,YB3;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n*n2w 24)%w=24*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 24:word 64))with 24;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
refine(YYH _ _ _ _ _ _(bind_credit entry_rate 84(strlit "recs")_ _ _ _(84+loop_flat+entry_rate*(16*w2n n))bound _ _ _ ltac:(lia)Mm Hm)_); [| | |unfold tables_flat;assert(YE(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YB3;panLang.Const(n2w 24)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YLI)))<=20)by(vm_compute;discriminate);lia].
+exact YliR.
+vm_compute;reflexivity.
+intros vs2 b ls2 rt rv z j2 A2 L2 Alloc J2 Mz Hz;cbn[extra.OPT_MMAP eval]in A2;rewrite Cnt in A2;injection A2 as<-.
rewrite C in L2;unfold lookup_code in L2;rewrite YkZW in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(c1:=st)in Alloc,J2 end.
pose proof(YliR _ _ _ YkZW c1 _ _ _ Mm Alloc ltac:(discriminate)J2)as Pj2.
assert(N1:Ya c1(strlit "n")(n*n2w 24)%w)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(alloc_takes c1 z _ rv Mm Hm N1 Alloc)as(Tk&_);change(room c1)with(room mid)in Tk;rewrite Size in Tk.
exists(loop_flat+entry_rate*(40*w2n n));split;[|assert(entry_rate*(room z+24*w2n n)<=entry_rate*room mid)by(apply N.mul_le_mono_l;exact Tk);change(room bound)with(room mid);replace(40*w2n n)with(24*w2n n+16*w2n n)by lia;rewrite !N.mul_add_distr_l in*;lia].
lazymatch goal with|-YNP _ _ ?st _ _=>set(st1:=st)in*end.
refine(YYH _ _ _ _ _ _(YliI entry_rate 0 _ _ _ _(1+((2*loop_steps+record_step+entry_rate*(40*w2n n))+YE YLI))st1 _ Mz Hz)_); [|unfold loop_flat;assert(YE(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YLI))<=20)by(vm_compute;discriminate);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YNP _ _ ?st _ _=>set(entry:=st)in*end.
refine(seq_here entry_rate 0 loop YLI _ _ entry _ _ Mz Hz).
*refine(loop_credit a n(w2n n)entry(n2w 0)Mz Hz _ _ ltac:(lia)).
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*intros u _ Mu Hu;exact(return_paid u Mu Hu).
Qed.
Theorem records_ready root(start:state 64 F):Ybv entry_rate root start(Yh guestFn_decode_access_list)list_flat.
Proof.
intros s _ M H r t k E Nt W;destruct(records_credit s M H r t k E Nt W)as(X&Y);split;[|exact Y].
destruct r as[[]|];cbn[spare]in X;lia.
Qed.
End Records.
Definition list_flat_value:=Eval vm_compute in list_flat.
Print entry_rate. Print list_flat_value.
End QdsH.
Module QdsI.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7 Qpi QdIj QdXr QdYx QdYz QdZ3 Qdlf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qbf QbQ Qdlg QJ QmF QfO Qxe Qpn Qc6 QcM Qw3 QdJk Qdlh QdW0 QdIm QdJf Qa4y QdW1 Qdoe QdQf QdQg QfH QdJj.
  Local Open Scope hol_string_scope.
Import QdYz QdZ3 Qdlf Qdlg Qdlh Qdoe.
Definition decode_rate:N:=Eval vm_compute in QdsH.entry_rate.
Definition scan_table:=YkYp|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost) |+ (strlit "rlp_item",item_cost) |+ (strlit "rlp_list_to_slices",slices_cost) |+ (strlit "decode_blob_hashes",hashes_price).
Definition reader_names:=List.map strlit["rlp_decode_fully";"tx_fixed_bytes";"tx_list_item";"tx_bytes_item";"tx_to_item";"tx_scalar_item"].
Definition list_prices:=YaN(List.fold_left YkOH reader_names scan_table).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition grants_flat:N:=Eval vm_compute in 2*YE(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=Qw3.paid_quote C(YmB list_prices 0)list_prices(Ybp l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in QdsH.list_flat_value.
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(YmB list_prices 0)list_prices(Ybp l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst Y9n.
Definition versioned_round:=snd Y9n.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YE(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YE(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YyW).
Local Opaque list_prices.
Lemma list_prices_sound F:@Yds F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices;apply YkOK;unfold scan_table.
refine(Ylu _ _ _ _ _ _ _ hashes_decl(hashes_work F)).
refine(Ylu _ _ _ _ _ _ _ slices_decl(slices_price F)).
refine(Ylu _ _ _ _ _ _ _ item_decl(item_price F)).
refine(Ylu _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(Ylu _ _ _ _ _ _(YkYq F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok YlAD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Y2B:True/\YE(While grants_test grants_round)+grant_step<=decode_rate*96/\ YE(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:True/\ loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid/\ loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\ wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\ loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\ loop_quote hashes_rate[]rounds_flat YyW=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:YhX root start list_prices.
Proof. intros f ps body sh n D Q;exact(Ydy _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:Ycq C root start(Ybp l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->Ybv C root start q n ->loop_quote C l n p=Some k ->Ybv C root start p k.
Proof.
intros Rt Rg Q E;refine(Qw3.paid_quote_ok C _ _ _ _ root start(fun p n H=>YQ3 _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:Ycq C root start(Ybp l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Ybv C root start p k.
Proof.
intros Rt Rg E;refine(Qw3.paid_quote_ok C _ _ _ _ root start(fun p n H=>YQ3 _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma grants_loop_paid:Ybv decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(YkZP 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia) (YrG 0 root start grants_round grant_step(proj1(proj2 round_floors)) (Ydy _ _ _ _(grant_work F))) (proj1(proj2 Y2B))_).
intros s v r u _ M H _ _ E R;exact(YlA5 F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:Ybv decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof.
assert(Er:decode_rate=QdsH.entry_rate)by(vm_compute;reflexivity).
assert(Ef:records_paid=QdsH.list_flat)by(vm_compute;reflexivity).
rewrite Er,Ef;exact(QdsH.records_ready root start).
Qed.
Lemma grants_ok:Ybv decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:Ybv decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:Ycq decode_rate root start(Ybp rlp_rates))by exact(Y38 _ _ _ _ _ _ _ _ _ access_decl(Y38 _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:Yki(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Ybv decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkVR decode_rate _ _ _ root start(fun p n H=>YQ3 _ _ _ 0 list_env p n H)list_env(Y38 _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Ybv decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid YlAD(Y38 _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl) (YrG _ root start YlAD scan_known(proj2(proj2(proj2 round_floors))) (Ydy _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(YlAL F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YQt(globals u)+400<=YQt(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YQt;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(Yvq s h H U),(Yvq u g G V);lia.
Qed.
Lemma rounds_ok:Ybv hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(YkZP decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Y2B))_).
intros s v r u _ M H _ _ E R.
destruct(Yew versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(YkzM(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Ybv hashes_rate root start YyW hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YyW hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.
Print hashes_rate. Print hashes_flat.
Print decode_rate. Print transaction_paid. Check @transaction_ok.
End QdsI.
Module QdsJ.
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
Import Qau Qa8 QaP QaM QJ Qab Qxb Qiz.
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
Import Qtu Qms QzX QL1 QSO QuD.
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
Import QG QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QG QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP Qr0 QaR.
Import QaX Q4l QVe Qb11 QdOj QdOk QdOi QdOn QcM QdPD Qgf QbY QdPQ QdjS QdjV.
Import ListNotations. Open Scope N_scope.
Import Qdjm.
Lemma Ylig C(start:state 64 HostMemory.HostMemory):Yksc QG.entry_call start Qdjm.tx_loops ->Ybv C QG.entry_call start QdOj.warm_loop Qdjm.warm_price.
Proof.
intros L. refine(YrG C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold Yksc in L. rewrite List.Forall_forall in L.
apply(L(warm_mark,Qdjm.warm_price)).
- unfold Qdjm.tx_loops. do 5 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma Ylih C(start:state 64 HostMemory.HostMemory):Yksc QG.entry_call start Qdjm.tx_loops ->Ybv C QG.entry_call start QdOj.Ykqt Qdjm.slots_price.
Proof.
intros L. refine(YrG C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold Yksc in L. rewrite List.Forall_forall in L.
apply(L(Ykqo,Qdjm.slots_price)).
- unfold Qdjm.tx_loops. do 6 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
End QdsJ.
Module QdsK.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QJk Qbg QaH QXB.
Lemma Ylii {F} outside mark p(sys s t:state 64 F):forallb(YaF mark outside)(functions guestAst)=true ->forallb(YaF(fun q=>negb(separated mark outside q))(outside_names YCk))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside q))(outside_names YCk)(Yh guestFn_process_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_transaction)sys p s ->reached(Yh guestFn_process_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside q)) (outside_names YCk)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZJ mark outside Closed root sys p s(YVJ mark outside Closed root sys p s C Safe A Live)Hit C p t(YVJ mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Import QaH.
End QdsK.
Module QdsL.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QJk Qbg QXB Qbv Qak QaH QdsK.
Definition Ylij(p:prog 64):=match p with|Seq panLang.Skip(DecCall k One f _(Seq _(Dec j One _ _)))=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(j=strlit "frame") |_=>false end.
Definition outside_process:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YCk).
Definition Ylik:=outside_names(map strlit["process_message_call";"process_unchecked_system_transaction"]++YCk).
Example wrapper_tables:forallb(YaF Ylij Ylik)(functions guestAst)=true/\ forallb(YaF(fun q=>negb(separated Ylij Ylik q))(outside_names YCk))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated Ylij Ylik q))(outside_names YCk)Yaf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylil {F}(sys s t:state 64 F):code sys=Yi ->reached Yaf sys Ybe s ->reached Yaf sys Ybe t ->s=t.
Proof. destruct wrapper_tables as(A&B&C);exact(Ylii Ylik Ylij Ybe sys s t A B C eq_refl). Qed.
End QdsL.
Module QdsM.
Import Qaa Q4s.
Import Qhz QtJ Qba QeE QbH Qgq QGe QCk Qoa QcU QY.
Import QwG Qbx QFY Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QcU QdV QaX QZ Qa3 Qa6 Qgq Qbb QQ Qbv QbL Qpl QjV Qba Q4s Qaa QwG Qco0.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH Qba Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QwG QzD QFY Qbx QdV QcT0 Qac Qa3 Qbv Qa5 QU QHz Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import QA1 Qcy4 QwG Qco0 Qgq QaX.
Local Opaque evaluate Yi guestAst.
Import QJc QdsL.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yaf sys).
Hypothesis Sources:YbeL start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->YZi s ptr.
Proof. intros T R N;exact(proj1(Yj18 start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPa _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yaf sys YhK wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=Ybn s msg 40=Ybn wrapper base 40.
Lemma route_low s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(Ylil _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")msg ->YZi s msg/\low s msg) ->reached Yaf sys(YrQ(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_no])YhK entry(YrQ(strlit "process_message"))last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVP entry u p C Prefix)as(Slot& ->);apply YbSe in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpK entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybn,Yl in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")m ->YZi s m) ->reached Yaf sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yaf sys YhK en/\Ya en(strlit "msg")msg/\Yl last msg 40=Yl en msg 40.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPa _ _ Top _ _ At0)as At.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpK en msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yl;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yaf sys Yfp s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yaf sys creation_body en/\Ya en(strlit "msg")msg/\Yl s msg 40=Yl en msg 40.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPa _ _ Top _ _ R0)as R.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ym5 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtA _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1V _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yl;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yaf sys Yco s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yl en msg 40=Yl v msg 40)by(unfold Yl;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybn in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybn,Yl in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdsM.
Module QdsN.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih Qhb Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork QJN.
Import Qc6 QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QMR.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->Ye5 s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->YmD u ->source_work YE YR(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).
Hypothesis Steps:YUV root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ybv rate root start YR terminal.
Hypothesis Done:forall s t,reached root start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 rate s YR(dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
  Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->Ye5 s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~YmD u ->rebate u<= (4+cheap)*(n-1)+dear*p.
Theorem refund_loop:forall n p s r t k,Ye5 s n ->P s p ->has_heap s ->reached root start Yb9 s ->mapped s ->YmD s ->evaluate(Yb9,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb9 s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(Yaxz s n Pot)as Positive.
assert(Idle:forall x h,~YmD x ->has_heap x ->evaluate(Yb9,x)=(r,t) ->source_work YE Yb9 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(Ykfp x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yb9 in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaR,J in W;change(YE(While Yar YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YE Yb9 u=Some h ->evaluate(Yb9,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai6 _ _ _ B)]).
assert(Next:reached root start Yb9 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YmD u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p')) (dear*(p))j(rate*room s) (rate*room u) (owed rate r t+(match r with None=>rebate t|_=>0 end))h terminal Less);[|exact Sum].
destruct Pay as[(Le&K)|[Le|(Le&K)]].
+assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear*98+rate*room s)in Charged;lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
replace n with((n-1)+1)at 1 by lia;rewrite N.mul_add_distr_l,N.mul_1_r.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaB YE Yb9 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai6 _ _ _ B)];change(While Yar YR)with Yb9 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
End Ledger.
End QdsN.
Module QdsO.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih Qhb Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork.
Import Qc6 QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QMR QdsN QdUF.
  Definition liquid {F}(s:state 64 F)ev:=Ybn s ev 64+Ybn s ev 192.
Lemma Ylim {F}(s:state 64 F)n p ev:Ye5 s n ->YWI s p ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->liquid s ev+1<=n/\n<=p.
Proof.
intros P(m&l&b&G&_&_&_& ->)Live.
pose proof(YE6 _ _ _ P G)as<-.
split;[|lia].
destruct P as(e&rec&chain&H&R&Chain& ->).
rewrite Live in H;injection H as<-.
inversion Chain;subst;unfold liquid,Yg1;cbn[List.fold_right];unfold YHW;cbn[fst snd];lia.
Qed.
Lemma Ylin {F}(s:state 64 F)n p ev cheap dear left:Ye5 s n ->YWI s p ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->left<=liquid s ev -> (4+cheap+dear)*left<=(4+cheap)*(n-1)+dear*p.
Proof.
intros P Q H L;destruct(Ylim _ _ _ _ P Q H).
rewrite N.mul_add_distr_r;apply N.add_le_mono;apply N.mul_le_mono_l;lia.
Qed.
Section Spend.
Context {F:Type} (root:prog 64)(start:state 64 F)(cheap dear terminal rate:N).
Hypothesis Steps:YUV root start.
Hypothesis Rounds:QdsN.ledger_rounds root start YWI cheap dear rate.
Hypothesis Dear:Ybv rate root start YR terminal.
Hypothesis Done:forall s t,reached root start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 rate s YR(dear*98).
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~YmD u ->left u<=liquid s ev.
Theorem Ylio s t k n p gas:Ye5 s n ->YWI s p ->n<=gas+2 ->p<=gas+130 ->has_heap s ->reached root start Yb9 s ->mapped s ->YmD s ->evaluate(Yb9,s)=(None,t) ->source_work YE Yb9 s=Some k ->k+rate*room t<=4+(4+cheap)*2+terminal+dear*130+(4+cheap+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Done Close left.
intros Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yb9 x ->mapped x ->YmD x ->clock x<>0 ->Ye5 x m ->YWI x q ->has_heap x ->evaluate(YR,dec_clock x)=(None,y) ->~YmD y -> (4+cheap+dear)*left y<=(4+cheap)*(m-1)+dear*q).
{ intros x y m q R Map Run Time G Bank Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
exact(Ylin x m q ev cheap dear(left y)G Bank Global(Close x y ev R Map Run Time Global Mem Step Stop)). }
destruct(refund_loop root start YWI cheap dear terminal rate Steps Rounds Dear Done(fun y=>(4+cheap+dear)*left y)Final n p s None t k Pot Q Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _(4+cheap)A)as L;pose proof(N.mul_le_mono_l _ _ dear B)as U.
pose proof(N.mul_le_mono_l gas(gas-left t+left t) (4+cheap+dear)ltac:(lia))as V.
rewrite N.mul_add_distr_l in L,U,V;rewrite N.mul_add_distr_r in V at 1;lia.
Qed.
End Spend.
End QdsO.
Module QdsP.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QlE QaH Qab Qlr QcB Qnp QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 QaB Qab Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5 QcV QdE Qgj QcR.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(YeC,YaX(dec_clock x))=(None,a) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->evaluate(Ygg,ep)=(None,b) ->eval(YcU(dec_clock x)b(strlit "done"))Yar=eval x Yar.
Proof.
intros Sel Epi Arm.
pose proof(YeN(strlit "go") (YeC,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeN(strlit "go") (QdE.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeN(strlit "go") (Ygg,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcU(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcU;cbn[set_locals locals];rewrite YcLt;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhf(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import Qa3.
End QdsP.
Module QdsQ.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaH Qab Qlr QcB QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 Qab Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5 QdsP.
Import lemmas.
Import Qa3.
  End QdsQ.
Module QdsR.
Import pan_commonProps.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import QuA Qfa QJ QcT7 Qtf QcO QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaH Qbq Qa4 QaR.
Import Qab FrameIterationWork.
Import Parameters.
Import Qao Qa3.
End QdsR.
Module QdsS.
Import pan_commonProps.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import QuA Qfa QJ QcT7 Qtf QcO QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaH Qbq Qa4 QaR.
Import Qab FrameIterationWork.
Import Parameters.
Import Qao Qa3.
End QdsS.
Module QdsT.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih QGj Qhb Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork QJN.
Import QdKj Qc6 QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QMR Qa3.
  Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Definition paid_rounds:=forall s u n p k,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->Ye5 s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->YmD u ->source_work YE YR(dec_clock s)=Some k ->exists p' g,P u p' /\p'+g<=p/\k+rate*room u<=g+rate*room s.
Hypothesis Steps:YUV root start.
Hypothesis Rounds:paid_rounds.
Hypothesis Dear:Ybv rate root start YR terminal.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=b+e ->h+o<=4+4*m+x+a+e' ->4+(j+h)+o<=4+4*n+x+b+e.
Proof. intros;lia. Qed.
Theorem Ylip:forall n p s r t k,Ye5 s n ->P s p ->has_heap s ->reached root start Yb9 s ->mapped s ->evaluate(Yb9,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb9 s=Some k ->k+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(Yaxz s n Pot)as Positive.
assert(Idle:forall x h,~YmD x ->has_heap x ->evaluate(Yb9,x)=(r,t) ->source_work YE Yb9 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(Ykfp x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(YmD s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yb9 in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaR,J in W;change(YE(While Yar YR))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YE Yb9 u=Some h ->evaluate(Yb9,u)=(r,t) ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai6 _ _ _ B)]).
assert(Next:reached root start Yb9 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YmD u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Le&K).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+p'+rate*room u<=p+rate*room s ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s).
{ intro A;exact(ledger_step n m(p') (p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
apply Step;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaB YE Yb9 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai6 _ _ _ B)];change(While Yar YR)with Yb9 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition Yliq cap tokens:=5+(4+4*cap+terminal+tokens).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem Ylir cap tokens: (forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Ye5 s n/\n<=cap/\P s p/\p<=tokens) ->Ybv rate root start(Yh guestFn_run_frames)(Yliq cap tokens).
Proof using Steps Rounds Dear SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:4*n<=4*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:p<=tokens)by lia.
replace(Yliq cap tokens)with(2+(1+((4+4*cap+terminal+tokens)+2)))by(unfold Yliq;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb9(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb9 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yb9(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(Ylip n p x q u i(YK9 s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yb9 _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdsT.
Module QdsU.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih QGj Qhb Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork QJN.
Import Qc6 QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QMR Qa3.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->Ye5 s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->YmD u ->source_work YE YR(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/((p'+98<=p/\exists m,Ye5 u m/\m+98<=n) \/ (p'+5<=p/\k+rate*room u<=dear*5+rate*room s)) \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).
Hypothesis Steps:YUV root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ybv rate root start YR terminal.
Hypothesis Done:forall s t,reached root start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 rate s YR((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Ye5 s n ->P s p ->has_heap s ->reached root start Yb9 s ->mapped s ->evaluate(Yb9,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb9 s=Some k ->k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(Yaxz s n Pot)as Positive.
assert(Idle:forall x h,~YmD x ->has_heap x ->evaluate(Yb9,x)=(r,t) ->source_work YE Yb9 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(Ykfp x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(YmD s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yb9 in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaR,J in W;change(YE(While Yar YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YE Yb9 u=Some h ->evaluate(Yb9,u)=(r,t) ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai6 _ _ _ B)]).
assert(Next:reached root start Yb9 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YmD u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m(dear*p') (dear*p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
destruct Pay as[(Le&K)|[[(Le&m' &Pm' &Dm)|(Le&K)]|(Le&K)]].
+apply Step;assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(YE6 u _ _ Pm Pm')as<-.
pose proof(N.mul_le_mono_l _ _(4+cheap)Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
+apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaB YE Yb9 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai6 _ _ _ B)];change(While Yar YR)with Yb9 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens: (forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Ye5 s n/\n<=cap/\P s p/\p<=tokens) ->Ybv rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb9(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb9 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yb9(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YK9 s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yb9 _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdsU.
Module QdsV.
Import QaT Qh7 Qhx QaX QbL Qbb Qg7 Qa8.
Import QaM Qc7 ProtectedGlobal.
Import Qg4 Qhf QbY Qfw.
Import Qbs Qa3 Qoa Qa6 QLu QIL Qadp.
Import QnJ QaP Qh5 Qeg QmM Qhl Qgv Qj7.
Import Qgb QvB QkC.
Import QdL Qmk.
Import QfR Qqm.
Import Q2f QPr QD7 Qex.
Import QDC Qwi Qub QAt.
Import Qgz Qkj QU2 QlD QeL Ql8 Qo3.
Import Qhz.
Import Qi7 SiteTracker.
Import Qsa.
Import MessageFields.
Import QRI.
Import Qkt QPj QjT.
Import QwY Qjf QiS Qjz QbF2 Qos.
Import Qfs.
Import Q9c Q0J Qgk.
Import QV5.
Import QBG.
Import QmG QQa.
Import QZO.
Import Qtb QPa QPO Qoz.
Import Qcu QE6 QsL QU5.
Import Qa9F.
Import Qa3D.
Import Qdu.
Import Qwz.
Import Qard.
Import QgV QmJ.
Import QfG.
Import QbCP QbCU QbCY QbCX QbCe Qrl Qo7 QbCk QbDO.
Import QbDS.
Import Qqo.
Import Qj4.
Import QG5.
Import Q4M.
Import Qzk.
Import QvO.
Import Qit.
Import Qgn.
Import QXJ.
Import QadP QbC8 QbD2.
Import QhS Qfv Qaqq.
Import QCI Q0h.
Import QLT.
Import QsC.
Import QbZ QSV.
Import QSK.
Import QzC.
Import Qsr QDt QdA QSp QXn QxL Qqh QbW QbE QUh.
Import Qgx QsT FrameIterationWork Qa4 Qbq QaR QaH Qjw Qpy.
Import Qha Qau QtO QZ Qah Qgo Qkl Qad QLz Qx3 QfD Qem QaF QbM Qbz Qbd Qai QY QG Qf3 QuN.
Import BBCopy.
Import Qas QT Qaa Qao Qkg Qte QQ Qac QJ Qab Qaj QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qsa Qas QZ QT Qaa Qao Qah Qgo Qkg Qte Qqh QQ QbM Qac Qai QJ QY QN Qkl Qau QG Qad.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QbW QaF Qao QbE Qah Qkg QQ QbM Qbd Qac Qiv Qai QJ QY QN QG QW5 QUh Qhn.
Import Qas.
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
Import Qjl Qnd Qgx QjW.
Import SourceSemantics Parameters.
Import BBPc Q59.
Import QcNT QZe.
Import Qcnu QLz QtO Qd09 QEo QI6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QJG.
Lemma Ylis {F}(en z:state 64 F)op f p rv ev: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped en -> (forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->spendable u ev+5<=spendable en ev) ->evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(YlE _ _ _ R(YaY en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT6 f p(YaY en op)z rv(proj1 M)(Yxw _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybn,Yl in*;rewrite Mem;exact Drop.
Qed.
Theorem Ylit input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->YdK a ev ->forall z rv,evaluate(dispatcher,YaY a(n2w 71))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable a ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Route:exists cost,Yge(n2w 71)dispatcher=Some(cost,Some(Ykl(strlit "op_selfbalance"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_selfbalance")=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YPQ _ _ a u _ _ _ Route Fn(reached_root _ _)Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(YaY a(n2w 71))))in*.
assert(E:Yj h=Yj a)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(I:qbb a ev rec h)by exact(YhJ a a h ev rec E(conj(conj St(fun _ _=>eq_refl))Pb)).
assert(Mt:Yik a h ev rec)by exact(YnH a a h ev rec eq_refl(conj(conj St Al)(N.le_refl _))).
destruct(YfA bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
intros z0 rv0 Disp;refine(Ylis a z0 _ _ _ rv0 ev Route Fn M _ Disp);intros v0 t Body.
pose proof(Logic.I:returned(Some(panSem.Return v0)))as Flow.
change(evaluate(Yh guestFn_op_selfbalance,h)=(Some(panSem.Return v0),t))in Body.
set(Low2:=fun x:S=>qbb a ev rec x/\YdK x ev/\spendable x ev+5<=spendable a ev).
refine(proj2(proj2(YjVm Yz a h t ev cm target _(fun x=>qbb a ev rec x/\Yik a x ev rec)Low2 At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1(proj1 Q)))))_ _ _ _ _(conj I Mt)Body Flow))).
- intros x y Eq(Q&G);exact(conj(YhJ a x y ev rec Eq Q)(YnH a x y ev rec(f_equal(@Yx _)Eq)G)).
- intros x y Eq(Q&L&D2);split;[exact(YhJ a x y ev rec Eq Q)|].
change(YdK(Yj y)ev/\spendable(Yj y)ev+5<=spendable a ev);rewrite Eq;exact(conj L D2).
- intros stmt x y o' fuel Meter Check Mx((Bw&Buf) &G)Phr Fl.
split;[|exact(YHr a x y ev rec G(YEA stmt x y ev rec fuel o' Meter Mx Fr Gap(proj1 G)Phr Fl))].
exact(conj(YOC x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl) (proj2(Ys7 stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros stmt x y o' fuel Meter Check Mx((Bw&Buf) &L&D2)Phr Fl.
pose proof(YEA stmt x y ev rec fuel o' Meter Mx Fr Gap(conj(proj1 Bw)L)Phr Fl)as((_&Ly) &Le).
split;[|split;[exact Ly|lia]].
exact(conj(YOC x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl) (proj2(Ys7 stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros en z v Site(mid&Fee&Eq)Arg(Q&G)Get.
pose proof(YiBC h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y4b a h en ev(YOM a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFM ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YC4 h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YHx true en tx target).
{ destruct(Yxg bs tx msg fence first en target(Ymo bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi45 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfq en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya8 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yi41 input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q)as Qz.
assert(Den:spendable en ev+5<=spendable a ev).
{ assert(Paid:spendable mid ev+5<=spendable h ev).
{ pose proof(charge_call_exact(panLang.Const(n2w 5))(n2w 5)h mid ev Mh Fr(proj1(proj1(proj1(proj1 I))))eq_refl Fee)as X.
change(w2n(n2w 5:word 64))with 5 in X;lia. }
change(spendable(Yj en)ev+5<=spendable a ev);rewrite Eq;exact Paid. }
assert(Gz:Yik en z ev rec).
{ assert(Gn:Yik en en ev rec)by exact(conj(proj1 G)(N.le_refl _)).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
apply(YqF en en z ev rec Gn(proj1(proj1 Qz))).
intros i Ii;unfold Yl.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YKd input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)Live target Phase Arg Sp ltac:(rewrite Off;lia)ltac:(rewrite Off;lia)U P Get ltac:(lia)). }
exact(conj Qz(conj(proj2(proj1 Gz))(N.le_trans _ _ _(proj1(N.add_le_mono_r _ _ 5) (proj2 Gz))Den))).
Qed.
End QdsV.
Module QdsW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlF Qvt QcI Ql9 QbW QaF Qex Qcp FrameIterationWork Qa4 QbK Qao QbT Qam QbJ QaR QQ Qbz Qbd Qaz QJ QVQ QN QG Qap Qa3 Qf3.
Import SourceSemantics.
Import QuV QGr QeO QbTA Qb5 Qgp Qhn Qep QzC QcI Qem Qgk QlQ QVQ Qbd QaP QaH Qab Qbs QY QaF Qaz Qap Qaj.
Import QbJ Qcp QDC Qkt Qbz QPj QjT Qai Qcm Qbq QG QaR Qah Qb6 Qa4 QRI Qwf.
Import ProtectedGlobal.
Import Qam FrameIterationWork QbT Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao QQ QbE Qf3 QbK Qa6 QaG Ql9 Qgz Qub QbW QdS Qbb Qa3 Qard QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaG QaH Qa4 Qb6 Qap Qaz QaR.
Import QaF Qao FrameIterationWork Qbd.
Import Qbq QqC Qcu QbT Qeg.
Import Q0J QbCU QbCY QbE QbCX Q9c QbCP QdS QbCe QbK Qgk Qo3 QAt Qbz.
Import Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qah QaT QG Qam Qac Qaj Qhf QbY Qab Qau Qfw Qa8 Qbb.
Import Ast HostMemory.
Import Qgz Qf3.
Import QbZ2 QbsE Qbvd Qbvb QbZ1 Qbl5 QbYJ Qbi9 QbiB QdA QT QaF QaG QbE QaM QQ Qbz Qac Qai QJ Qab QY QN SiteTracker.
Import QcL7 Ql9 Qah QG.
Import panSem.
Import Qgx QeO QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qb5 Qjw Qap Qpy Qso.
Import Qha QbW QaG Qau Qah Ql9 Qem QaF QbM Qbz Qbd Qai QY QG Qf3.
Import BBCopy QbE QdS QaH.
Import Qas QT Qao QQ Qac QJ Qab Qaj QN.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM Qac Qai QJ QY QN Qau QG Qab Qfs.
Import alignment.
Import SourceSemantics.
Import Qao QbM Qiv QW5 QUh QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qbd.
Import Qa4 QbE Qcm QY Qjl Qnd QaG QbW Qkj QaF Qab Qac Qgk Qfs Ql8 Qgx QeO Qa3 Qb5 Qbq Qb6 Qcp Qap Qaz QaR QbT Qam Qgp Qem QjW.
Import Qah QQ Qai QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import QlF BBPc QlQ QUh QW5.
Import Q5t QhM Qex QbTA QuV Qgk Q59 QEo Qd0A.
Import Qgx QeO QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qb5 Qjw Qap Qpy Qso.
Import Qha QbW QaG Qau Qah Ql9 Qem QaF QbM Qbz Qbd Qai QY QG Qf3.
Import BBCopy QbE QdS QaH.
Import Qas QT Qao QQ Qac QJ Qab Qaj QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM Qac Qai QJ QY QN Qau QG Qab Qfs.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QbW QaF Qao QaG QbE Qah QQ QbM Qbd Qac Qiv Qai QJ QY QN QG QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa4 QbE Qcm QY Qjl Qnd QaG QbW Qkj QaF Qab Qac Qgk Qfs Ql8 Qgx QeO Qa3 Qb5 Qbq Qb6 Qcp Qap Qaz QaR QbT Qam Qgp Qem QjW.
Import Qah QQ Qai QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import QeO.
Import QlF BBPc Q59 QlQ QuV Qb5 Qso QUh QW5.
Import Q5t Qex.
Import Qw6 QpN Qa3 QdS Qaj.
Import Q0s QbIN Qab SiteTracker.
Import Qgx Qas QT Qem QbM Qbz Qbd QY Qf3.
Import QDD FirstDirectRows QzC.
Import BBCopy QcI QsT QcJo Ql9 QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG QbE Qah Qcm QUh QcNd QcNT QcJn QcK5 QcJk Qbq QaR QQ QaH Qac Qai Qaz QJ QN QZe QG Qap Qpy.
Import QRY QcPM QcPb.
Import HostMemory.
Import Qgx QeO QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qb5 Qjw Qap Qpy Qso.
Import Qha QbW QaG Qau Qah Ql9 Qem QaF QbM Qbz Qbd Qai QY QG Qf3.
Import BBCopy QbE QdS QaH.
Import Qas QT Qao QQ Qac QJ Qab Qaj QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM Qac Qai QJ QY QN Qau QG Qab Qfs.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QbW QaF Qao QaG QbE Qah QQ QbM Qbd Qac Qiv Qai QJ QY QN QG QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa4 QbE Qcm QY Qjl Qnd QaG QbW Qkj QaF Qab Qac Qgk Qfs Ql8 Qgx QeO Qa3 Qb5 Qbq Qb6 Qcp Qap Qaz QaR QbT Qam Qgp Qem QjW.
Import Qah QQ Qai QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import QeO.
Import QlF BBPc Q59 QlQ QuV Qb5 Qso QUh QW5.
Import QcYf Q5t QFX QEo QIl QbJ QGj QIh Qap Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdUK QsU QdUL QdUM QEo Qcnu Qcnv QdsV QdUC QdA Qsr.
Definition Yliu(start:S)(x y:S)pc(byte:word 8):=let en:=Ybj(YaX(dec_clock x))pc in forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaC x ev rec ->Yid en ev rec ->Yae en ev ->YH ev ->w2n rec+104<=w2n ev ->YdO en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Theorem Yliv input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in eval en Yaq=Some(ValWord(w2w byte)) ->YbZ start x ->Yln x ->reached QG.entry_call start Yb9 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Ye5 x credit ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->Yliu start x y pc byte -> (exists m,Ye5 y m/\m+5<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Ykn _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Ykn _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya8 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yid en ev rec).
{ refine(Yry x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yee x en ev eq_refl Buf)Fr Gap)as((Next&Keep) &Ret).
destruct(proj1(YeB u y ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yei(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YDb(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(Yap1(dec_clock x)y j(proj1 Mx)Run W)as(e&Event&_&_).
assert(Em:empty_word x)by exact(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+5<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCr(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&Ez);pose proof(YgW(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
left;change(spendable(Yj y)ev+5<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply Yl5i;exact(Yl5h(dec_clock x)y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:Ygv y ev rec<=1)by(unfold Ygv;destruct(_&&_)%bool;lia).
refine(Ykfh(dec_clock x)y ev rec tail origin stack credit 5 Nest(conj E(conj R(QhM.YhF x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YK9 x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+Ygv y ev rec+5<=spendable(dec_clock x)ev+1+Ygv(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Definition read_rule start lower byte:=forall head x y j pc b,Ykfj start lower byte head x y j pc b ->Yliu start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In byte YfS ->byte<>253 ->dispatch_ready byte precondition start lower -> (forall a en u(b:word 8)ev rec,Yj en=Yj a ->reached QG.entry_call start Yz en ->w2n b=byte ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->lower<=clock u ->YaC a ev rec ->YaC en ev rec ->Yae a ev ->Yae en ev ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->YdK en ev ->Yer en ->YdO en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev) ->read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Loop.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Al:forall ev rec,YaC x ev rec ->YdK en ev).
{ intros ev rec((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
pose proof(proj1(YrF x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,YaC x ev rec ->Yae x ev).
{ intros ev rec((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaC x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdO en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YUC input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(YeB x en ev rec eq_refl Live) (YeB x en ev rec eq_refl Live)(Yee x en ev eq_refl(Buf ev rec Live)) (Yee x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }
intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_self_drop input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->dispatch_ready 71 YiBE start lower ->read_rule start lower 71.
Proof.
intros D start U P Ready.
refine(range_ready_debit input ctxt s0 k lower 71 YiBE D _ _ Ready _);[unfold YfS;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&T).
split.
- exact(proj1(Yj0n input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(YfE a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (YfA bs tx msg fence first a en ev Frame T)Al)).
- exact(Ylit input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(YfE a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (YfA bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem Yliw input ctxt s0 k cut(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWB start cut ->reached QG.entry_call start Yb9 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<clock y ->YbZ start x ->Yln x ->Ye5 x n ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->List.In(w2n b) [71] ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> (exists m,Ye5 y m/\m+5<=n) \/QdUC.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YL4 start x(proj1 M)At)as(head&Top&Past).
refine(Yliv input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YsF(dec_clock x)b \/Yss(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Case':YsF en b \/Yss en b)by exact Short.
destruct(YgEJ en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjUb en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
destruct Light as(L71&_).
refine(range_self_drop input ctxt s0 k(cut+1)D U P L71 head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QdsW.
Module QdsX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qaq Qko QJ QT QQ QaT QN.
Import QDD Qao.
Import QzC Qdu QfM QrD Qaj Qbn.
Import Qgz.
Import extra.
Import panProps.
Import QzC QT FirstDirectRows Qb9a Qw6 Qao QrD QJ Qdu QfM SiteTracker.
Import Qaq QN QfR QcG Qf3 Qac Qd09 QcV Qj4 Qak QQ QaG QEN.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QDj.
  Definition positive_range(i:option(N*N)):bool:=match i with Some(l,_)=>99<?l|None=>false end.
Definition is_nullary_charge f:=bool_decide(f=strlit "charge_gas").
  Fixpoint no_return(p:prog 64):bool:=match p with|Seq a b=>no_return a&&no_return b|If _ a b=>no_return a&&no_return b|Raise _ _=>true|_=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(YiD _ H _ _ _ E)as Bad;contradiction].
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in E.
+injection E as -> <-;exact(IHp1 A _ _ _ L).
+exact(IHp2 B _ _ _ E).
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]in E;try discriminate E.
destruct(negb _)in E;[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat lazymatch type of E with context[match ?q with _=>_ end]=>destruct q in E end;discriminate E.
Qed.
Section Paid.
Variable leaf:prog 64->bool.
Fixpoint must_pay(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&positive_range(erange 6 env e) |Seq a b=>must_pay env a|| (no_return a&&must_pay(after env a)b) |If _ a b=>must_pay env a&&must_pay env b|Dec x _ e b=>must_pay(put env x(erange 6 env e))b|DecCall x _ f args b=>must_pay(put env x(Y4I f(List.map(erange 6 env)args)))b|_=>false end.
Definition returning_flow(r:option(result 64)):Prop:=match r with None=>True|Some(panSem.Return _)=>True|_=>False end.
Lemma returning_launch r:returning_flow r ->YaZ r.
Proof. destruct r as[[| | | |v|tag ex|evt]|];cbn;tauto. Qed.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,Ye8 leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaZ r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->YhW root start(I o)(DecCall k sh f args q)f args.
Theorem must_pay_sound p:forall env o x r y,Ye8 leaf callee p=true ->must_pay env p=true ->lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+100<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[must_pay]in Pay;lazymatch type of Pay with(if leaf ?q then _ else _)=true=>destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[Ye8]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YjUE env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjUH 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;apply orb_true_iff in Pay as[Pay|Pay].
*exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Falls&_).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
*pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
*apply andb_true_iff in Pay as(_&Pay).
pose proof(IHp2 _ x u r y B Pay Right(YjUL p1 env x u(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A&B);apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.ltb_lt in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(YjUH 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y4I f(List.map(erange 6 env)args)))next)end.
{ refine(YjUE env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjUJ x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+100<=spendable u ev)in Drop;change(spendable v ev+100<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
End Paid.
Theorem paid_body_drop {F}(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:mapped h ->YH ev -> (forall o site f args,callee f=true ->YN site f args ->YhW p h(YH4 h ev rec o)site f args) ->Ye8 Yqe callee p=true ->must_pay Yqe env p=true ->fits env h ->Yid h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(must_pay_sound Yqe p h ev callee(YH4 h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(Y6h h ev rec o x y Eq).
- intros o x W;exact(YjUM h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.QfM.YdgS p h(YH4 h ev rec o)(Y6h h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QdsX.
Module QdsY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QtO QzC QbIP QbIS QT FirstDirectRows Qb9a Qw6 Qao QrD QQ Qa9 QJ Qdu QfM QN SiteTracker Qay Qby.
Import list.
Import Qv8 SiteTracker Qay Qby Qa9 Qko QJ QT QQ QaT QN QaE.
Import QDD Qao QbIP QbIR QtO QzC Qdu QfM QrD Qgz Qf3 QbIS QEN QDj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QdsX.
Example storage_pay:must_pay Yqe[](Yh guestFn_op_tstore)=true/\ must_pay Yqe[](Yh guestFn_op_sload)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fits_none {F}(s:state 64 F):fits[]s.
Proof. intros x i L;discriminate L. Qed.
  Theorem tstore_body_drop {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb v:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yid h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run.
refine(paid_body_drop YMj(Yh guestFn_op_tstore)[]h t ev rec v M Fr _ tstore_checked(proj1 storage_pay)(fits_none h)Live Run).
intro o.
intros site f args Ch Here.
unfold YMj in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjUP _ h ev rec M Fr Gap o site f args _ Here).
unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjUQ _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt q kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjUO h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
apply(YjUO h ev rec Fr Gap o x z W).
+exact(Yfgi x z args b ls rt q(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt q M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QdsY.
Module QdsZ.
Import Qw6 QpN Qa3 Qh2 Qa7 Qzm Qaj Qag Qzy.
Import Q0s QbIN Qab SiteTracker.
Import Qgx Qas QT QfD Qem QbM Qbz Qbd Qf3 QuN Qad.
Import QKo QDD QJl FirstDirectRows QzC.
Import BBCopy Qq2 QsT QcJo QaF FrameIterationWork Qa4 Qao Qah QUh QcNd QcNT QcJn QcK5 QcJk Qbq QaR QQ QaH Qac QJ QN QZe Qpy.
Import QRY QcPM QcPb QZ.
Import HostMemory.
Import Qgx QeO Qq2 QsT FrameIterationWork Qa4 Qbq QaR Qjw Qpy Qso.
Import Qha Qau Qah Qad QfD Qem QaF QbM Qbz Qbd Qf3 QuN Qzy.
Import BBCopy QaH.
Import Qas QT Qao QQ Qac QJ Qab Qaj QN QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QZ QT Qao Qah QQ QbM Qac QJ QN Qau Qad Qab Qfs.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QaF Qao Qah QQ QbM Qbd Qac Qiv QJ QN QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbd.
Import Qa4 Qnd Qkj QZ QaF Qab Qac Qgk Qfs Ql8 Qgx QeO Qa3 Qbq QaR Qem QjW.
Import Qa7 Qh2 Qah QQ BBCopy.
Import Qhn.
Import SourceSemantics Parameters.
Import QeO.
Import BBPc Q59 Qso QUh QW5.
Import QbTB QcYf Q3H Q5t Qcnt Qwz QH3 QEo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import QdUN QdsY.
Lemma Ylix {F}(en z:state 64 F)op f p rv ev: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped en -> (forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->spendable u ev+100<=spendable en ev) ->evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(YlE _ _ _ R(YaY en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT6 f p(YaY en op)z rv(proj1 M)(Yxw _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybn,Yl in*;rewrite Mem;exact Drop.
Qed.
Theorem range_transient_drop input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in dispatch_ready 93 Yi2Q start lower ->read_rule start lower 93.
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(range_ready_debit input ctxt s0 k lower 93 Yi2Q D _ ltac:(lia)Ready _);[unfold YfS;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:Yi2Q en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(YTs a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(Yi2R input ctxt s0 k en ev rec D Site Tab)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yk2 input ctxt s0 k en _ _ D Site(reached_root _ _))as(b' &B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in*;rewrite Byte in*.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(YgEg en u ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(Ylix en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w 93))))in*.
pose proof(Yhb en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(YRU h bs pl rows n bo arr tx log builder msg fence first ev kb(YRT h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n Yy)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
End QdsZ.
Module Qdsa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcI QaF Qex Qcp FrameIterationWork Qa4 Qao QbT Qam QaR QQ Qbz Qaz QJ QN QG Qap Qa3.
Import SourceSemantics.
Import QuV QGr QbTA Qb5 Qgp Qhn Qep QzC QcI Qem Qgk QaP QaH Qab Qbs QaF Qaz Qap.
Import Qcp QDC Qkt Qbz QPj QjT Qbq QG QaR Qah Qa4 QRI.
Import ProtectedGlobal.
Import Qam FrameIterationWork QbT Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 Qap Qaz QaR.
Import QaF Qao FrameIterationWork.
Import Qbq QqC Qcu QbT Qeg.
Import Q0J QbCU QbCY QbCX Q9c QbCP QbCe Qgk Qo3 QAt Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qah QaT QG Qam Qhf QbY Qab Qau Qfw Qa8 Qbb.
Import Ast HostMemory.
Import Qgz.
Import QbZ2 QbsE Qbvd Qbvb QbZ1 Qbl5 QbYJ Qbi9 QbiB QdA QT QaF QaM QQ Qbz QJ Qab QN SiteTracker.
Import QcL7 Qah QG.
Import panSem.
Import Qgx QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qb5 Qjw Qap Qpy.
Import Qha Qau Qah Qem QaF QbM Qbz QG.
Import BBCopy QaH.
Import Qas QT Qao QQ QJ Qab QN.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM QJ QN Qau QG Qab Qfs.
Import alignment.
Import SourceSemantics.
Import Qao QbM Qiv QW5 QUh QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj QaF Qab Qgk Qfs Ql8 Qgx Qa3 Qb5 Qbq Qcp Qap Qaz QaR QbT Qam Qgp Qem QjW.
Import Qah QQ QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import BBPc QUh QW5.
Import Qex QbTA QuV Qgk Q59 QEo Qd0A.
Import Qgx QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qb5 Qjw Qap Qpy.
Import Qha Qau Qah Qem QaF QbM Qbz QG.
Import BBCopy QaH.
Import Qas QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM QJ QN Qau QG Qab Qfs.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbM Qiv QJ QN QG QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import SourceSemantics.
Import Qa4 Qjl Qkj QaF Qab Qgk Qfs Ql8 Qgx Qa3 Qb5 Qbq Qcp Qap Qaz QaR QbT Qam Qgp Qem QjW.
Import Qah QQ QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import BBPc Q59 QuV Qb5 QUh QW5.
Import Qex.
Import Qw6 QpN Qa3.
Import Q0s QbIN Qab SiteTracker.
Import Qgx Qas QT Qem QbM Qbz.
Import QDD FirstDirectRows QzC.
Import BBCopy QcI QsT QcJo QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qah QUh QcNd QcNT QcJn QcK5 QcJk Qbq QaR QQ QaH Qaz QJ QN QZe QG Qap Qpy.
Import QRY QcPM QcPb.
Import HostMemory.
Import Qgx QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qb5 Qjw Qap Qpy.
Import Qha Qau Qah Qem QaF QbM Qbz QG.
Import BBCopy QaH.
Import Qas QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM QJ QN Qau QG Qab Qfs.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbM Qiv QJ QN QG QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import SourceSemantics.
Import Qa4 Qjl Qkj QaF Qab Qgk Qfs Ql8 Qgx Qa3 Qb5 Qbq Qcp Qap Qaz QaR QbT Qam Qgp Qem QjW.
Import Qah QQ QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import BBPc Q59 QuV Qb5 QUh QW5.
Import QcYf QFX QEo QIl QIh Qap Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdUK QsU QdUL QdUM QEo Qcnu Qcnv QdsZ QdUN.
Theorem Yliy input ctxt s0 k cut(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWB start cut ->reached QG.entry_call start Yb9 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<clock y ->YbZ start x ->Yln x ->Ye5 x n ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->List.In(w2n b) [93] ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> (exists m,Ye5 y m/\m+100<=n) \/QdUC.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YL4 start x(proj1 M)At)as(head&Top&Past).
refine(Yl5t input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YsF(dec_clock x)b \/Yss(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Case':YsF en b \/Yss en b)by exact Short.
destruct(YgEJ en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjUb en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
destruct Light as(_&_&_&Tr&_).
refine(QdsZ.range_transient_drop input ctxt s0 k(cut+1)D Tr head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qdsa.
Module Qdsb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qv8 SiteTracker Qaq QdK QfP Qby Qko QJ QT QQ QaT.
Import QDD Qao QgY.
Import QbIP QtO QzC Qdu QfM QrD.
Import Qgz.
Import extra.
Import panProps.
Import QtO QzC QbIP QT FirstDirectRows Qb9a Qw6 Qao QgY QrD QfP QdK QJ Qdu QfM SiteTracker Qby.
Import Qaq QfR Qf3 Qj4 QQ.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QtO QzC QbIP QT FirstDirectRows Qb9a Qw6 Qao QgY QrD QQ QfP QdK Qaq QJ Qdu QfM SiteTracker Qby.
Import list.
Import Qv8 SiteTracker Qaq QdK QfP Qby Qko QJ QT QQ QaT.
Import QDD Qao QgY QbIP QtO QzC Qdu QfM QrD Qgz Qf3 QDj Qaz QbZ Qap Qbf QbQ QH3.
Open Scope N_scope.
Import ListNotations.
Import Qto Qn1 QdKx QdIm Qpn.
Definition Yliz:=List.fold_left YkOH[strlit "is_warm_storage_key"] (YoV|+ (strlit "sk_make",1700)).
Lemma Ylj0 F:@Yds F(YaN Yliz).
Proof.
refine(YkOK F _ _(Ylu _ _[(strlit "addr",One);(strlit "key",One)]_ One _ YGd _(QdKx.key_budget F))).
vm_compute;reflexivity.
Qed.
Definition early_table(f:funname):=if bool_decide(f=strlit "get_storage") ||bool_decide(f=strlit "warm_storage_key")then None else YaN Yliz f.
  Lemma early_table_sound F:@Yds F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct(_||_)%bool;[discriminate|exact(@Ylj0 F f args p sh n L)]. Qed.
Definition load_early:=Eval vm_compute in match before Yqe 100 early_table Ykfc[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Yqe 100 early_table Ykfc[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Yqe 100 early_table Ykfc[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Yqe 100 early_table Ykfc[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
  Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart -> (forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->Yid h ev rec ->spendable h ev<100 ->before Yqe 100 early_table Ykfc[] (Yh fn)=Some n ->evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YGM)by(unfold YGM;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,Ykfc f=true ->YN site f args ->YhW(Yh fn)h(YH4 h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Ykfc in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjUP _ h ev rec M Fr Gap o site f args _ Here).
unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjUQ _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxk fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjUO h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeZ(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLP(set_locals ls(dec_clock x))z rv kaddr C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjUO h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(Ykfb Yqe 100 early_table Ykfc(Yh fn)h ev(YH4 h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h) (conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(Y6h h ev rec o x y Eq).
- intros o x W;exact(YjUM h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QfM.YdgS(Yh fn)h(YH4 h ev rec o)(Y6h h ev rec o)(proj1 M)Ykfc(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
Print load_early.
Print store_early.
End Qdsb.
Module Qdsc.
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
Import alignment.
Import list.
Import extra.
Import ffi.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import Qvt QjW QB4 Qxw Qgx Qjl QT Qkt Qwf QaF Qex Qih Qcp FrameIterationWork Qa4 QbT Qam Qah QaP Qos QaR QQ QdL QHs QHx QJS QFX QJT QGr QI6 QHk QHt QEo QJU QJG QIl QHu QBb QBE QFQ Qgk Qac Qaz QqC QJ QN QgU QG Qap Qa3.
Import Qem.
Import QkT.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAK QCn QgV Qic Qfa QcO Qpy QsT QAm QkT QY QN QFX QGr QFQ QIh QI3 QIs Qx3 Qzm Qay QCP Qa3 QaH.
Import Qap Qaz QJ Qbd QfD QbT FrameIterationWork Qcp QlQ.
Import QI8 QqC QaR QzC QfM Qgf Qto Qxi QsU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QtU Qdsb.
Definition storage_cheap:=Eval vm_compute in N.max(YP4 84+(4+load_early)) (YP4 85+(4+store_early)).
Lemma load_route_steps:Yge(n2w 84:word 64)dispatcher=Some(YP4 84,Some(Ykl(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:Yge(n2w 85:word 64)dispatcher=Some(YP4 85,Some(Ykl(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YP4 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YP4 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR x ->evaluate(YR,x)=(None,y) ->source_work YE YR x=Some i ->~YbH x y i ->List.In(w2n b) [84;85] ->eval x(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX x)pc in eval en Yaq=Some(ValWord(w2w b)) ->source_work YE dispatcher(YaY en(w2w b))=Some j ->YJt x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykn _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlZ x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Yaoz x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(YgW x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yi03 input ctxt s0 k en D Site)as(bs&kb&Bs&Key&Fit&Fits).
change(w2n Qad.Yy)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Yge(n2w v:word 64)dispatcher=Some(YP4 v,Some(Ykl f)) ->FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->before Yqe 100 early_table Ykfc[] (Yh body)=Some n ->j<=YP4 v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YPQ _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in*.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qby.sk_key=Some(ValWord(YD bs))).
{ intros p u0 Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as Path.
destruct(Yk2 input ctxt s0 k en p u0 D Site Path)as(b1&B1&Sk).
rewrite(Yw5 en u0 _(proj1 Me)Path),Bs in B1;injection B1 as<-;exact Sk. }
pose proof(YlE _ _ _ Route(YaY en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaB YE(Ykl f)(YaY en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YP4 v+l)by exact(Yked _ _ Price);subst j.
destruct(Ykeg f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_handler body h u' ev rec kb(YD bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All(Yry x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
Definition storage_rounds root(start:S):=forall s t credit j b i,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->Ye5 s credit ->evaluate(YR,dec_clock s)=(None,t) ->YmD t ->source_work YE YR(dec_clock s)=Some j ->List.In(w2n b) [84;85] ->~YbH(dec_clock s)t j ->YqT(dec_clock s)t b i ->j<=139+i ->j<=139+storage_cheap \/exists m,Ye5 t m/\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWR(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc&Pc&Fetch&I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y8q 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y8p).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YK2;[exact Run|discriminate]).
assert(On:Yan Yar x=true)by(apply YLV;[exists v;auto|lia]).
assert(On':Yan Yar y=true)by(apply YLV;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb9 x)by(rewrite Up;exact(Y6v 3 _ _ _ _ At)).
destruct(YL4 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
destruct(YaB YE YR(dec_clock x))as(j2&W2).
assert(NC2:~YbH(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(Ykfq 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc)by(rewrite Dx,YGf;exact Pc).
assert(Fetch2:eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybj(YaX(more 3(dec_clock s)))pc)with(more 3(Ybj(YaX(dec_clock s))pc));rewrite YGf;exact Fetch. }
destruct(Ykfm input ctxt s0(k+3)1 x y credit j2 pc b D(YjWS _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m&Pm&Deep)|Poor].
- right;exists m;split;[exact(YiF 3 t m Pm)|exact Deep].
- left.
assert(Poor':YJt(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Yry x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
End Qdsc.
Module Qdsd.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qaw Qe4 Qfy QvS Qy4 QwR.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qwf QaF Qex Qa4 Qam Qah QaP QAU Qos QQ QdL QHs QHx QJS QJT QI6 QHk QHt QEo QJU QJG QIl QHu QBb QBE Qgk Qzt QgU Qem.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAK QCn QgV Qfa QcO Qpy QsT QAm QN QFX QGr QIh QI3 Qhb QaH Qap Qaz.
Import QJ QbT FrameIterationWork Qcp.
Import QI8 QaR QzC Qgf Qxi Qci Qvt QqC QFQ Qar Qa3 QHv QIX QKx Qdu Qc6 QcM QKu QLA Qua QsU QtU.
Import QsU QtU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QoG QdUC QdUD QdUE QVQ QdUF QdUH QdUI QdUN QdUO QN8 QdsU QdsW Qdsa.
  Definition Ylj1 root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,w2n b<>71/\~YbH s t k/\YqT s t b j/\k<=139+j) \/YbH s t k).
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbH s t k/\YqT s t b j/\k<=139+j) \/YbH s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWR(set_clock(k+3)s0)1 ->YUV QG.entry_call start ->five_split QG.entry_call start rate cheap ->Ylj1 QG.entry_call start rate(dear*5) ->139+Qdsc.storage_cheap<=cheap ->139+create_cheap<=cheap ->YIL QG.entry_call start rate(dear*32) -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbH s t j ->j+rate*room t<=dear*32+rate*room s) ->QdsU.ledger_rounds QG.entry_call start YWI cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(Qdsc.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YE6 s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y8q 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y8p).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YK2;[exact Run|discriminate]).
assert(On:Yan Yar x=true)by(apply YLV;[exact Act|lia]).
assert(On':Yan Yar y=true)by(apply YLV;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb9 x)by(rewrite Up;exact(Y6v 3 _ _ _ _ At)).
destruct(YL4 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjWS _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YJe s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YJe y t i eq_refl eq_refl)).
destruct(YaB YE YR(dec_clock x))as(j2&W2).
destruct(classic(YbH(dec_clock x)y j2))as[Clean|NC2].
{ destruct(Ykgg input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(Ywa x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YFr _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(Ykfq 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbH(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(Ykgh 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YDb _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygv s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Ymi(set_clock(k+3)s0)x Yb9(1+1)Mu(Qaw.Yac _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YGf;exact Pc|].
rewrite Dx;change(Ybj(YaX(more 3(dec_clock s)))pc)with(more 3(Ybj(YaX(dec_clock s))pc));rewrite YGf;exact Fetch. }
pose proof(Ykgd input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',YWI t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YFr _ _ _ Pm(Back _(YgS _ x y l Bank Stay Fx)))|lia].
- pose proof(Ywa x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFr _ _ _(YiF 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',YWI t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32/\exists n',Ye5 t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32/\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[| |contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgW(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgW(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yliw input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YgS _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yliy input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YiF 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YgS _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl5x input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YiF 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YgS _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl5s(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YgS _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yoq in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YFr _ _ _ Pm3(Back _(YgS _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiF 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiF 3 t m3 Pm3)]|lia]]].
+pose proof(Ywa x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiF 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YJt(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Yry x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(Ywa x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFr _ _ _(YiF 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(YgS _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End Qdsd.
Module Qdse.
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
Import QeU Qq0 Q1V QNz QgP QBj QT Qa2 Ql8 QU QbW QiH Qan Qaa Qao QbE Qzn QCS QQ QzB Qbd Qff QhK Qac Qaq QJ QbD Qaj QY QN QG QdS QHJ QGa Qae Qak Qo3 Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition Ylj2 {F}(P:state 64 F->Prop)(e:state 64 F)(ev rec hp0 st pad:word 64)x:=P x/\YjC e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad).
Section Phrase.
Context {F:Type}(start e:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)(stmt:prog 64).
Hypothesis Cs:panSem.code start=Yi.
Hypothesis Root:reached QG.entry_call start stmt e.
Hypothesis M:mapped e.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Same:forall x z,Yx z=Yx x ->P x ->P z.
Hypothesis HS:forall site f args,(YAm f=true \/f=strlit "charge_gas") ->YN site f args ->YcR stmt e P site f args.
Hypothesis HE:forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z.
Hypothesis HT:forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaC x ev rec ->YaC z ev rec ->P x ->P z.
Hypothesis Hf:w2n YG<=w2n hp0.
Hypothesis Hlim:w2n hp0<=w2n Yy.
Hypothesis As:aligned 3 st.
Hypothesis Ap:aligned 3 pad.
Hypothesis Sp:w2n st+200<=w2n pad.
Hypothesis Pf:w2n pad+136<=w2n YG.
Local Abbreviation Q:=(Ylj2 P e ev rec hp0 st pad).
Lemma Ylj3:forall x z,Yx z=Yx x ->Q x ->Q z.
Proof.
intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDK e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)).
Qed.
Lemma Ylj4:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z.
Proof. intros x z D _ _;exact(Ylj3 x z D). Qed.
Lemma Ylj5:forall site f args,YfNN f=true ->YN site f args ->YcR stmt e Q site f args.
Proof.
pose proof Ylj4 as T;pose proof Ylj3 as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNN in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOg x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU stmt e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOg x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU stmt e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOh x z args Ydc ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
Qed.
Lemma Ylj6:forall site f args,effect_function YfNN 5 f=true ->YN site f args ->YcR stmt e Q site f args.
Proof using All. exact(Yp0 _ _ Q Ylj4 YfNN Ylj5 M 5). Qed.
Lemma Ylj7:forall q,YfOH q=true ->Yej stmt e Q q.
Proof.
pose proof Ylj4 as T;pose proof Ylj3 as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfOI in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:YjC e y' ev rec)by(apply(Y71 e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YS0 stmt e Q(strlit "stack_push")).
{ unfold YS0;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkU stmt e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOj y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbK(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEj y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydc1(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOi(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YRt(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YS0 stmt e Q(strlit "pc_add")).
{ unfold YS0;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOg y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkU stmt e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjs y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOe x z r Q stmt e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Theorem Ylj8 p:Yjp YfOH(effect_function YfNN 5)p=true ->Yej stmt e Q p.
Proof using All. exact(YBB stmt e Q Ylj4 _ Ylj6 M YfOH Ylj7 p). Qed.
End Phrase.
End Qdse.
Module Qdsf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhn QLz QzC QbI8 QZ Qan Qem Qaa Qa4 Qao QbE QCS QXL Qbq QaR QQ QaH Qbd QJ QN QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import QT Ql8 QbW Qan Qaa Qao QbE QQ Qbd Qac Qaq QJ QN QG Qae Qo3 Qar Qad Qjc Qff QU QBj QbD QCS QhK QY.
Import Qf3 QaR Qa4 Qab QbM.
Import IRLowerReadDebit(charge_call_exact,charge_never_returns).
Import Qdse.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition kstate {F}(e:state 64 F)ev rec hp0:=Ylj2(fun x=>Yik e x ev rec)e ev rec hp0 Yc1 Yc0.
Definition kallow:=effect_function YfNN 5.
Lemma Ylj9 {F}(start e:state 64 F)stmt ev rec hp0:mapped start ->reached QG.entry_call start stmt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->Y5T e -> (forall site f args,kallow f=true ->YN site f args ->YcR stmt e(kstate e ev rec hp0)site f args) /\ (forall p,Yjp YfOH kallow p=true ->Yej stmt e(kstate e ev rec hp0)p).
Proof.
intros M Root Me Fr Gap Rlo Hf Hlim((_&_&As&Ap&Sp&Pf) &_).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
assert(HT:forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaC x ev rec ->YaC z ev rec ->Yik e x ev rec ->Yik e z ev rec).
{ intros x z Limit G Keep Sx Sz((_&L) &B).
change(w2n Yy)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Keep;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsK x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YO4 x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B. }
split.
- exact(Ylj6 start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo(fun x z E=>YnH e x z ev rec E) (YffL _ e ev rec Me Fr Gap) (Y12 start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
- exact(Ylj8 start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo(fun x z E=>YnH e x z ev rec E) (YffL _ e ev rec Me Fr Gap) (Y12 start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
Qed.
Lemma YljA {F}(e x:state 64 F)ev rec hp0:kstate e ev rec hp0 x ->kstate x ev rec hp0 x.
Proof.
intros((A&_) & (_&Bf) &K).
exact(conj(conj A(N.le_refl _))(conj(conj(conj(proj1 A)(fun _ _=>eq_refl))Bf)K)).
Qed.
  Lemma YljB {F} stmt(e s t:state 64 F)ev rec hp0 key sh f es q v:mapped e ->(forall site f args,kallow f=true ->YN site f args ->YcR stmt e(kstate e ev rec hp0)site f args) ->kallow f=true ->reached stmt e(panLang.DecCall key sh f es q)s ->kstate e ev rec hp0 s ->evaluate(panLang.DecCall key sh f es q,s)=(Some(panSem.Return v),t) ->exists u last w,reached stmt e q u/\mapped u/\kstate e ev rec hp0 u/\locals u=locals s|+ (key,w) /\ evaluate(q,u)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ (forall env i,QEN.fits env s ->QEN.Y4I f(List.map(QEN.erange 6 env)es)=Some i ->exists n,w=ValWord n/\QEN.YjU9 n i).
Proof.
intros Me Calls Al Site K E.
pose proof(path_mapped _ _ _ _ Me Site)as Ms.
destruct(Yiz stmt e s t key sh f es q _ Site E Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof(Calls(panLang.DecCall key sh f es q)f es Al(conj eq_refl eq_refl)s bd ls rt r0 z Site K Entry Body Fl0)as Kz.
destruct Cases as[(val& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&_)];[|discriminate Bad].
exists(set_var key val(set_locals(locals s)z)),last,val.
split;[exact Next|split;[exact(path_mapped _ _ _ _ Me Next)|split;[exact Kz|split;[reflexivity|split;[exact Tail|split;[exact Ft|]]]]]].
intros env i Fit R;destruct Entry as(vs&A&L&_);exact(QDj.YjUJ s z f es vs bd ls rt val env i Ms Fit A L Body R).
Qed.
Definition YljC:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YljD:prog 64:=match Ysn with|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))=>q|p=>p end.
Definition word_cost:list(exp 64):=[panLang.Op asm.Add[panLang.Const(n2w 30);Panop Mul[panLang.Const(n2w 6);panLang.Var Local(strlit "w")]];panLang.RField 0(panLang.Var Local(strlit "x"))].
Lemma YljE:Ysn=DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[] (DecCall(strlit "size")(Comb[One;One;One;One])(strlit "stack_pop")[] (DecCall(strlit "n")One(strlit "sat_word")[panLang.Var Local(strlit "size")] (DecCall(strlit "w")One(strlit "words_of")[panLang.Var Local(strlit "n")] (DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[panLang.Var Local(strlit "start");panLang.Var Local(strlit "size")] (DecCall(strlit "cost")One(strlit "add_sat")word_cost(Seq YljC YljD)))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YljF:Yjp YfOH kallow YljD=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.
Lemma YljG:Yjp YfOH kallow YljC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjVX:QEN.Y4I(strlit "add_sat")(List.map(QEN.erange 6[(strlit "w",(0,576460752303423487))])word_cost)=Some(30,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma YljH:kallow(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YljI:kallow(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YljJ:kallow(strlit "words_of")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YljK:kallow(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YljL:kallow(strlit "add_sat")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YljM:QEN.Y4I(strlit "words_of")(List.map(QEN.erange 6[])[panLang.Var Local(strlit "n"):exp 64])=Some(0,576460752303423487).
Proof. vm_compute;reflexivity. Qed.
Local Opaque kallow YljD Ysn.
Theorem YljN {F}(start e y:state 64 F)ev rec v:mapped start ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yae e ev ->YZ e ->Y5T e ->Yid e ev rec ->evaluate(Ysn,e)=(Some(panSem.Return v),y) ->spendable y ev+30<=spendable e ev.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena Ready Live Run.
pose proof Ready as((Ste&Pde&_) &Fl).
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
destruct(Ylj9 start e Ysn ev rec hp0 M Root Me Fr Gap Rlo Hf Hlim Ready)as(Calls&Phrases).
assert(K0:kstate e ev rec hp0 e).
{ exact(conj(conj Live(N.le_refl _))(conj(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))(conj Ptr(conj Ste Pde)))). }
lazymatch type of YljE with _= ?b=>assert(S0:reached Ysn e b e)by(rewrite<-YljE;exact(reached_root Ysn e))end.
rewrite YljE in Run.
destruct(YljB _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YljH S0 K0 Run)as(u1&l1&w1&S1&M1&K1&L1&R1&F1&_).
destruct(YljB _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YljH S1 K1 R1)as(u2&l2&w2&S2&M2&K2&L2&R2&F2&_).
destruct(YljB _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YljI S2 K2 R2)as(u3&l3&w3&S3&M3&K3&L3&R3&F3&_).
destruct(YljB _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YljJ S3 K3 R3)as(u4&l4&w4&S4&M4&K4&L4&R4&F4&W4).
destruct(W4[] (0,576460752303423487)ltac:(intros x i Q;discriminate Q)YljM)as(words& -> &Wr).
destruct(YljB _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YljK S4 K4 R4)as(u5&l5&w5&S5&M5&K5&L5&R5&F5&_).
assert(Fw:QEN.fits[(strlit "w",(0,576460752303423487))]u5).
{ intros x i Q;unfold QEN.look in Q;cbn in Q.
destruct(bool_decide(strlit "w"=x))eqn:Ex in Q;[|discriminate Q].
apply bool_decide_spec in Ex;subst x;injection Q as<-.
exists words;split;[|exact Wr];unfold Ya;rewrite L5,FLOOKUP_UPDATE;cbn;rewrite L4,FLOOKUP_UPDATE;cbn;reflexivity. }
destruct(YljB _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YljL S5 K5 R5)as(u6&l6&w6&S6&M6&K6&L6&R6&F6&W6).
destruct(W6 _ _ Fw YjVX)as(cost& -> & (Lc&_));cbn[fst]in Lc.
destruct(YlH _ e u6 l6 _ _ _ S6 R6)as[(o&E&Bad)|(u7&E&S7&R7)].
{ injection Bad as<-;exfalso;exact(charge_never_returns _ _ _ _ E). }
assert(Site:reached Ysn e YljC u6)by(eapply reached_child;[exact S6|apply seq_left_run]).
pose proof(Phrases _ YljG u6 None u7 Site K6 E Logic.I)as K7.
pose proof(path_mapped _ _ _ _ Me S7)as M7.
assert(Vc:eval u6(panLang.Var Local(strlit "cost"))=Some(ValWord cost)).
{ cbn[eval];rewrite L6,FLOOKUP_UPDATE;cbn;reflexivity. }
pose proof(charge_call_exact _ cost u6 u7 ev M6 Fr(proj1(proj1(proj1(proj1(proj1 K6)))))Vc E)as Exact.
pose proof(YljA e u7 ev rec hp0 K7)as K8.
assert(Ready7:Y5T u7).
{ destruct Ready as((_&_&Rest) &_);destruct K7 as(_&_&Hp&St&Pd);split;[exact(conj St(conj Pd Rest))|].
intros hp Hh;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exact Hf. }
destruct(Ylj9 start u7 YljD ev rec hp0 M(reached_trans _ _ _ _ _ _ Root S7)M7 Fr Gap Rlo Hf Hlim Ready7)as(_&Paid).
pose proof(Paid _ YljF u7 _ l6(reached_root _ _)K8 R7 Logic.I)as K9.
pose proof(proj2(proj1 K9))as Tail.
pose proof(proj2(proj1 K6))as Before.
assert(Eq:Yj y=Yj l6)by congruence.
change(spendable(Yj y)ev+30<=spendable e ev);rewrite Eq;change(spendable l6 ev+30<=spendable e ev);lia.
Qed.
End Qdsf.
Module Qdsg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcI QaF Qex Qcp FrameIterationWork Qa4 Qao QbT Qam QaR QQ Qbz Qbd Qaz QJ QN QG Qap Qa3 Qf3 Qar.
Import SourceSemantics.
Import QGr QbTA Qhn Qep QzC QbI7 QcI Qem Qgk Qbd QaP QaH Qab Qbs QaF Qaz Qap.
Import Qcp QDC Qkt Qbz QPj QjT Qe0 Qbq QG Qaw QaR Qah Qa4 QRI.
Import ProtectedGlobal.
Import Qam FrameIterationWork QbT Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao QQ Qf3 Qar Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 Qap Qaz QaR.
Import QaF Qao FrameIterationWork Qbd.
Import Qbq Qcu QbT Qeg.
Import Q0J QbCU QbCY QbCX Q9c QbCP QbCe Qgk Qo3 QAt Qe0 Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qah QaT QG Qaw Qam Qhf Qar QbY Qab Qau Qfw Qa8 Qbb.
Import Ast HostMemory.
Import Qgz Qf3.
Import QbZ2 QbsE Qbvd Qbvb QbZ1 Qbl5 QbYJ Qbi9 QbiB QdA QT QaF QaM QQ Qbz QJ Qab QN SiteTracker.
Import QcL7 Qah QG.
Import panSem.
Import Qgx QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qjw Qap Qpy.
Import Qha Qau Qah Qem QaF QbM Qbz Qbd QG Qf3.
Import BBCopy QaH.
Import Qas QT Qao QQ QJ Qab QN.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM QJ QN Qau QG Qab Qfs Qe0.
Import alignment.
Import SourceSemantics.
Import Qao QbM Qiv QW5 QUh QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qbd.
Import Qa4 Qar Qjl Qkj QaF Qab Qgk Qfs Ql8 QmA Qns Qgx Qa3 Qbq Qcp Qap Qaz QaR QbT Qam Qem QjW.
Import Qah Qaw QQ QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import BBPc QUh QW5.
Import Qex QbTA Qgk Q59 QEo.
Import Qgx QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qjw Qap Qpy.
Import Qha Qau Qah Qem QaF QbM Qbz Qbd QG Qf3.
Import BBCopy QaH.
Import Qas QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM QJ QN Qau QG Qab Qfs Qe0.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbM Qbd Qiv QJ QN QG QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa4 Qar Qjl Qkj QaF Qab Qgk Qfs Ql8 QmA Qns Qgx Qa3 Qbq Qcp Qap Qaz QaR QbT Qam Qem QjW.
Import Qah Qaw QQ QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import BBPc Q59 QUh QW5.
Import Qex.
Import Qw6 QpN Qa3 Qaw Qe0.
Import Q0s QbIN Qab SiteTracker.
Import Qgx Qas QT Qem QbM Qbz Qbd Qf3.
Import QDD FirstDirectRows QzC.
Import BBCopy QcI QsT QcJo QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qah QUh QcNd QcNT QcJn QcK5 QcJk Qbq QaR QQ QaH Qaz QJ QN QZe QG Qap Qpy Qar.
Import QRY QcPM QcPb.
Import HostMemory.
Import Qgx QcI QsT Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qaz Qjw Qap Qpy.
Import Qha Qau Qah Qem QaF QbM Qbz Qbd QG Qf3.
Import BBCopy QaH.
Import Qas QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT Qao Qah QQ QbM QJ QN Qau QG Qab Qfs Qe0.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbM Qbd Qiv QJ QN QG QW5 QUh QT Qhn Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa4 Qar Qjl Qkj QaF Qab Qgk Qfs Ql8 QmA Qns Qgx Qa3 Qbq Qcp Qap Qaz QaR QbT Qam Qem QjW.
Import Qah Qaw QQ QcI BBCopy.
Import Qhn Qep.
Import SourceSemantics.
Import BBPc Q59 QUh QW5.
Import QcYf QFX QEo QIl QIh Qap Qaz.
Open Scope N_scope.
Import ListNotations.
Import QdsW QdsV Qns QmA QCS Qdsf.
Local Opaque evaluate Yi guestAst dispatcher Ysn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YljO input ctxt s0 k(x y:S)pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ x ->w2n b=32 ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->Yliu start x y pc b.
Proof.
intros D start Ax Byte Fetch;unfold Yliu;set(en:=Ybj(YaX(dec_clock x))pc)in*;intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(Op:w2w b=(n2w 32:word 64))by(unfold w2w;rewrite Byte;reflexivity).
rewrite Op in Fetch|- *.
assert(Ae:YZ en)by exact Ax.
pose proof(YcS en ev rec(proj1 Al))as Low.
pose proof(YUk start en M(Qaw.Yac guestAst _ s0 D)Site)as Ready.
split;[exact(YfWY input ctxt s0 k en u ev rec D Site Fetch Me Fr Gap Low(proj1 Al)Buf Ae Ready Call)|].
pose proof(YffH start en u _ _ _ YfWU YfWT Site Fetch Me Call)as Hit.
intros z rv Disp;refine(Ylis en z _ _ _ rv ev YfWU YfWT Me _ Disp).
intros v t Body.
pose proof(YljN start _ t ev rec v M Hit Me Fr Gap Low Buf Ae Ready Al Body)as Drop.
change(spendable t ev+30<=spendable en ev)in Drop;lia.
Qed.
Theorem YljP input ctxt s0 k(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ x ->reached QG.entry_call start Yb9 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->YbZ start x ->Yln x ->Ye5 x n ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->w2n b=32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> (exists m,Ye5 y m/\m+5<=n) \/QdUC.cold y.
Proof.
intros D start Ax Loop On Run Bank Meter Pot W NC Byte Pc Fetch.
exact(Yliv input ctxt s0 k b x y n j pc D ltac:(rewrite Byte;discriminate)Pc Fetch Bank Meter Loop On Run Pot W NC(YljO input ctxt s0 k x y pc b D Ax Byte Fetch)).
Qed.
End Qdsg.
Module Qdsh.
Import Qh8 QZ Qgz Qcu QAx Qao QaG QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qaw Qe4 Qfy QvS Qy4 QwR.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qwf QaF Qex Qa4 Qam Qah QaP QAU Qos QQ QdL QHs QHx QJS QJT QI6 QHk QHt QEo QJU QJG QIl QHu QBb QBE Qgk Qzt QgU Qem.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAK QCn QgV Qfa QcO Qpy QsT QAm QN QFX QGr QIh QI3 Qhb QaH Qap Qaz.
Import QJ QbT FrameIterationWork Qcp.
Import QI8 QaR QzC Qgf Qxi QGj Qci Qvt QqC QFQ Qar Qa3 QHv QIX QKx Qdu Qc6 QcM QKu QLA QsU QtU.
Import QsU QtU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QoG QdUC QdUD QdUE QVQ QdUF QdUH QdUI QdUN QdUO QdsW Qdsa.
  Import Qdsd.
Definition money {F} dear deposit last(s:state 64 F)q:=exists n l b,Ye5 s n/\frames s l/\(b=last \/b=0/\cold s) /\q=dear*n+deposit*N.of_nat l+b.
Lemma money_data {F} dear deposit last(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->money dear deposit last s q ->money dear deposit last t q.
Proof.
intros Me G(n&l&b&Pn&Fs&B& ->);exists n,l,b.
split;[exact(YK9 s t n G Me Pn)|split;[exact(YJe s t l Me G Fs)|split;[|reflexivity]]].
destruct B as[B|(B&C)];[left;exact B|right;split;[exact B|]].
intros ev rec A R;unfold YF in A;rewrite G in A,R;pose proof(C ev rec A R)as V;unfold Ygv,Qa3.Ybn,Yl in*;rewrite Me;exact V.
Qed.
  Definition hash_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32] /\~YbH s t k/\YqT s t b j/\k<=139+j) \/YbH s t k).
  Definition whole_bytes:=[84;85;240;245].
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->~YbH s t k ->List.In(w2n b)whole_bytes ->YqT s t b j ->k+rate*room t<=high+rate*room s.
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWR(set_clock(k+3)s0)1 ->YUV QG.entry_call start ->cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->hash_split QG.entry_call start rate cheap ->five_split QG.entry_call start rate five ->Ylj1 QG.entry_call start rate five ->139+Qdsc.storage_cheap<=cheap ->139+create_cheap<=cheap ->YIL QG.entry_call start rate middle -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbH s t j ->j+rate*room t<=clean+rate*room s) ->whole_split QG.entry_call start rate high ->QdsT.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8 Split Hash Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(Qdsc.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Status& ->);pose proof(YE6 s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,Ye5 t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,Ye5 t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Stops:forall Q,frames t l ->bal=last ->cold t ->Q<=last ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Q Fq Eb Cold B W';exists(dear*m+deposit*N.of_nat l+0),Q;pose proof(Loss m 0 ltac:(lia)).
split;[exists m,l,0;auto 7|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y8q 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y8p).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YK2;[exact Run|discriminate]).
assert(On:Yan Yar x=true)by(apply YLV;[exact Act|lia]).
assert(On':Yan Yar y=true)by(apply YLV;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb9 x)by(rewrite Up;exact(Y6v 3 _ _ _ _ At)).
destruct(YL4 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjWS _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YJe s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YJe y t i eq_refl eq_refl)).
destruct(YaB YE YR(dec_clock x))as(j2&W2).
destruct(classic(YbH(dec_clock x)y j2))as[Clean|NC2].
{ destruct(Ykgg input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(Ywa x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(Ykfq 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbH(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(Ykgh 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_&C)];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YDb _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygv s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Ymi(set_clock(k+3)s0)x Yb9(1+1)Mu(Qaw.Yac _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YGf;exact Pc|].
rewrite Dx;change(Ybj(YaX(more 3(dec_clock s)))pc)with(more 3(Ybj(YaX(dec_clock s))pc));rewrite YGf;exact Fetch. }
pose proof(Ykgd input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- refine(Stays m 1 cheap Pm(Back _(YgS _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(Ywa x _ _ Fx Fa)as<-.
refine(Opens m2 98 cheap(YiF 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)whole_bytes ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter M Heap Run W NC Wb Op). }
assert(Which:w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgW(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]].
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgW(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qdsg.YljP input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YgS _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yoq in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgW(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yliw input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YgS _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yliy input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(YgS _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl5x input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Ylo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(YgS _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl5s(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stops middle(Back _(YgS _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yoq in Mem;cbn[List.In]in Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In]in In2|-*;tauto).
destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stays m3 98 high Pm3(Back _(YgS _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+refine(Stays m3 98 high(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+pose proof(Ywa x _ _ Fx Fa)as<-.
refine(Opens m3 196 high(YiF 3 t m3 Pm3) (Back _ Fb)Funded _ _(Whole Wb));lia.
+apply Cheap.
assert(Poor':YJt(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Yry x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+refine(Stays m3 98 middle(YiF 3 t m3 Pm3) (Back _(YgS _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+pose proof(Ywa x _ _ Fx Fa)as<-.
refine(Opens m3 98 middle(YiF 3 t m3 Pm3) (Back _ Fb)Funded _ _ Mid);lia.
+refine(Stops middle(Back _(YgS _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
Qed.
End Qdsh.
Module Qdsi.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QlE QaH Qab Qlr QcB Qnp QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 QaB Qab Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5 QcV QdE Qgj QcR.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(YeC,YaX(dec_clock x))=(None,a) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->evaluate(Ygg,ep)=(None,b) ->eval(YcU(dec_clock x)b(strlit "done"))Yar=eval x Yar.
Proof.
intros Sel Epi Arm.
pose proof(YeN(strlit "go") (YeC,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeN(strlit "go") (QdE.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeN(strlit "go") (Ygg,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcU(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcU;cbn[set_locals locals];rewrite YcLt;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhf(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import Qa3.
End Qdsi.
Module Qdsj.
Import pan_commonProps.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import QuA Qfa QJ QcT7 Qtf QcO QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaH Qbq Qa4 QaR.
Import Qab FrameIterationWork.
Import Parameters.
Import Qao Qa3.
Import Qbz.
End Qdsj.
Module Qdsk.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih Qhb Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork QJN.
Import QdKj Qc6 QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QMR Qa3.
  Import QdsT.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Hypothesis Steps:YUV root start.
Hypothesis Rounds:QdsT.paid_rounds root start P rate.
Hypothesis Dear:Ybv rate root start YR terminal.
  Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->Ye5 s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~YmD u ->rebate u<=4*(n-1)+p.
Theorem refund_loop:forall n p s r t k,Ye5 s n ->P s p ->has_heap s ->reached root start Yb9 s ->mapped s ->YmD s ->evaluate(Yb9,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb9 s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(Yaxz s n Pot)as Positive.
assert(Idle:forall x h,~YmD x ->has_heap x ->evaluate(Yb9,x)=(r,t) ->source_work YE Yb9 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(Ykfp x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yb9 in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaR,J in W;change(YE(While Yar YR))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YE Yb9 u=Some h ->evaluate(Yb9,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai6 _ _ _ B)]).
assert(Next:reached root start Yb9 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YmD u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Cost&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaB YE Yb9 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai6 _ _ _ B)];change(While Yar YR)with Yb9 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
End Ledger.
End Qdsk.
Module Qdsl.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih Qhb Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork.
Import QdKj Qc6 QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QdsN QdUF QdsO Qbq QdsT Qdsk Qdsh.
Section Spend.
Context {F:Type} (root:prog 64)(start head:state 64 F)(dear deposit last terminal rate:N).
Local Definition tracked(x:state 64 F)p:=money dear deposit last x p/\ Qbq.driver_prefix head x.
Hypothesis Steps:YUV root start.
Hypothesis Rounds:QdsT.paid_rounds root start(money dear deposit last)rate.
Hypothesis Dear:Ybv rate root start YR terminal.
Lemma YljQ:QdsT.paid_rounds root start tracked rate.
Proof using Rounds.
intros x u n p k R M A C G(B&Pre)H E On Work.
destruct(Rounds x u n p k R M A C G B H E On Work)as(q&g&Q&Pay).
exists q,g;split;[split;[exact Q|]|exact Pay]. eapply prefix_next;[exact Pre| |exact E].
destruct A as(w&Eval&NZ). unfold Yan;rewrite Eval;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
now rewrite(proj2(N.eqb_neq _ _)C).
Qed.
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,Qbq.driver_prefix head s ->reached root start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~YmD u ->left u<=liquid s ev.
Theorem YljR s t k n p gas:Qbq.driver_prefix head s ->Ye5 s n ->money dear deposit last s p ->n<=gas+2 ->p<=dear*(gas+2)+deposit+last ->has_heap s ->reached root start Yb9 s ->mapped s ->YmD s ->evaluate(Yb9,s)=(None,t) ->source_work YE Yb9 s=Some k ->k+rate*room t<=4+8+terminal+2*dear+deposit+last+(4+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Close left.
intros Prefix Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yb9 x ->mapped x ->YmD x ->clock x<>0 ->Ye5 x m ->tracked x q ->has_heap x ->evaluate(YR,dec_clock x)=(None,y) ->~YmD y -> (4+dear)*left y<=4*(m-1)+q).
{ intros x y m q R Map Run Time G(Bank&Past)Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
pose proof(Close x y ev Past R Map Run Time Global Mem Step Stop)as Rem.
destruct Bank as(m1&l&v&Pm&_&_& ->).
pose proof(YE6 _ _ _ G Pm)as<-.
assert(S:liquid x ev+1<=m).
{ destruct G as(e0&rec0&c0&E0&R0&Ch& ->).
rewrite Global in E0;injection E0 as<-.
inversion Ch;subst;unfold liquid,Yg1;cbn[List.fold_right];unfold YHW;cbn[fst snd];lia. }
nia. }
destruct(Qdsk.refund_loop root start tracked terminal rate Steps YljQ Dear(fun y=>(4+dear)*left y)Final n p s None t k Pot(conj Q Prefix)Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _ dear A);nia.
Qed.
End Spend.
End Qdsl.
Module Qdsm.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk QJ QaR QfR Qa3 Qa4.
Import QaH QbZ FrameIterationWork.
Import QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qbq.
End Qdsm.
Module Qdsn.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk QJ QaR QfR Qa3 Qa4.
Import QaH QbZ FrameIterationWork.
Import QcM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qbq.
  End Qdsn.
Module Qdso.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ QaH.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH.
Import SourceSemantics.
Import QbL.
Import list.
Import Parameters.
Import Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import Qcy4 QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QIS.
End Qdso.
Module Qdsp.
Import QcT5.
Import Base.
Import extra.
Import QZ QT QjT QiS Qjf Qah Qn3 QmG Qol QbJ QQ QbM QaH Qdg Qac Qai Qaz Qbm Qm3 Qjz Qnr Qd7 Qaf Qfa QJ Qab Qcd QY QN QG Qap Qnw QfN Qak QaA.
Import HostMemory.
Import BBCopy Qaw Qah QpO QQ Qai QN QgU QG.
Import Parameters SourceSemantics.
Import QU Qas.
Import FrameIterationWork.
Import Qa4 Qjl Qnd Qkj Qab Qgk Qfs Ql8 Qgx Qa3 Qbq Qap Qaz QaR QjW Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import Qaj Qao QbJ0 QY QJ Qaf QG QbEp QQ QN QT QbEq Qac Qaw Qah Qak Qdg QZ QFg Q5O Q1K QaH Qai QcF QZT QF5 QxB.
Import panSem.
Import Qbm QJ Qab QY Qaf QN QT QQ Qak QxB QuL QbJ QhS QMy Qac Qdu Qao Qdg.
Import asm.
Import QY QbJ Qah Qaw.
Import SourceSemantics Parameters.
Import QxB QZT QF5.
Import ffi.
Import lemmas.
Import Qzk QZ QN QT QU Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qbm QQ Qaj Qab QbJ QuL QaH Qcd QaA Qaf QG Qah Qak QbL.
Import list.
Import QG QbJ Qfv Qao QaH Qap Qaz.
Import QhS Qdu QY QMy QzD Qdg QcT0 Qac QuL Qa3 Qf3 Qrx Qyf QcT1 Qd7 QfN QSw QacT QcE Qai Qaw Qgv.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbm QuL Qaj QQ QT Qdu Qdg QN QJ Qab Qac Qaf Qak QZ QU.
Import SourceSemantics.
Import QcSu Qrx QQ QG Qab Qah Qaw QcE Qfa Qai QcT4 QcSm Qcy5.
Import Qhz QtJ Qoa QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcd QaH QG Qak Qaj.
Import asm.
Import Qaf QU QhS QaM QaX QZ Qa3 Qa6 Qaj Qrx Qbb QQ QbL Qai.
Import Qa5 QcT1 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qah Qaw QcE Qa4.
Import Qai QY QJ QaH QbJ Qex Qa3.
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
Import Qzk QZ QN QT QU Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qbm QQ Qaj Qab QbJ QuL QaH Qcd QaA Qaf QG.
Import SourceSemantics.
Import Qah Qak QbL.
Import list.
Import Parameters.
Import QG QbJ Qfv Qao QaH Qap Qaz.
Import QhS Qdu QY QMy QzD Qdg QcT0 Qac QuL Qa3 Qf3 Qrx Qyf QcT1 Qd7 QfN QSw QacT QcE Qai Qaw Qa5 QU QHz Qco2 Qj2 Qco4 Qfa QcoA QAA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import QA1 QuW Qcy4 QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdso.
Definition YljS(sys post:S)ev rec gas:=exists u work,reached Yaf sys(Seq preparation prepared)u/\evaluate(preparation,u)=(None,post) /\ source_work YE preparation u=Some work/\YiPn u ev rec gas.
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaf sys -> (forall proc msg,lower<=clock proc ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->YbQz proc msg/\Ybn proc msg 40<=budget) ->lower<=clock s ->reached Yaf sys prepared s ->exists ev rec gas,YjY ev rec[] /\gas<=budget/\YljS sys s ev rec gas.
Proof.
intros D start Top Fund Time Site0;pose proof(YPa start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Yl2W start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YPa start sys Top _ _ At0)as At;pose proof(YPa start sys Top _ _ Enter0)as Enter.
destruct(Yl2X start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbR0 proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybn en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybn,Yl;rewrite Memory;exact Amount. }
pose proof(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeV input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeV input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiPm en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiPn v child rec gas).
{ intros v Eq;apply(YiPo v child rec gas(Yz3 z v _ _ _ Eq Credit)).
unfold spendable,Ybn,Yl;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaB YE preparation u)as(work&W).
exists child,rec,gas;split;[exact Geo|split;[exact Bound|]].
exists u,work;exact(conj At0(conj Prep(conj W(Copy u Back)))). }
Qed.
Theorem YljT input ctxt s0 k lower(sys post:S)cap child rec gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower+1<=clock post ->cap<=200000000 ->YjQF start lower cap ->reached QG.entry_call start Yaf sys ->YjY child rec[] ->gas<=cap ->YljS sys post child rec gas ->QuL.root_credit post child rec gas/\ exists u,reached Yaf sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord child).
Proof.
intros D start U P Cut Cap Cases Top Geo Gas(u&work&To&Prep&Work&Meter).
pose proof(YPa start sys Top _ _ To)as Ready.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
split;[|exists u;split;[exact(reached_child _ _ _ _ _ _ To(seq_left_run _ _ _))|exact Ev]].
assert(Fund:QuL.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YCC u post work(YJ _ _(proj1 M)_ _ At)Prep Work)as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(Yz3 u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcDK QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd7p input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd7n input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yl en child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Yxf _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(Yz3 fin post _ _ _ End(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext(Yz3 u en _ _ _ Same Fund)Done)).
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y1v start lower ->Yii start lower ->reached QG.entry_call start Yaf sys ->budget<=16777216 -> (forall proc msg,lower<=clock proc ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->Ybn proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yaf sys driver h ->exists ev rec gas,gas<=budget/\ QuL.root_credit h ev rec gas/\ exists u,reached Yaf sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YLY start lower M(Yac _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjQE input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Yl2K sys h(Yl2M start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YPa start sys Top _ _ At0)as At.
destruct(Yl2L sys x(Yl2M start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:exists ev rec gas,YjY ev rec[] /\gas<=budget/\YljS sys post ev rec gas).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj1a start proc msg lower M Sources Warm Deploy Child Cut(YPa start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct Meter as(ev&rec&gas&Geo&Cap&Setup).
destruct(YljT input ctxt s0 k lower sys post budget ev rec gas D U P ltac:(lia)ltac:(lia)Depth Top Geo Cap Setup)as(Fund&Link).
pose proof(YbOm z x ev rec w gas(Yz3 post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcd.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QuL.root_credit last ev rec gas).
{ apply(Yj1A entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(Ykt x ev))as[Quiet|Busy].
- apply(Yz3 x t _ _ _);[|exact Launch].
exact(Yd8k x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj1C e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yj e));rewrite Frame;exact Mx).
assert(Ce:QuL.root_credit e ev rec gas)by(exact(Yz3 x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(Yz3 e t _ _ _(Yj1D e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YCv _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(conj(Yz3 last h _ _ _ End Final)Link)).
Qed.
End Qdsp.
Module Qdsq.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaM QJ Qdc Qak QaH QN QT QvO.
Open Scope N_scope.
Definition open_mark:=Yfv "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)] (Seq Skip(Seq preparation prepared)).
Example Yaxr:prefix_target open_mark[strlit "msg"]Yco=Some root_open.
Proof. reflexivity. Qed.
Local Opaque Yco preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->pc=Yh guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Import QcT0 Qfv.
End Qdsq.
Module Qdsr.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QdL QHs QBb Qgk Qem.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qfa QcO QN QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 Qdu QcM.
Open Scope N_scope.
Import ListNotations.
Import QJc Qfa.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qa3 QaH.
Import Parameters.
Import words.
End Qdsr.
Module Qdss.
Import Qhz QtJ QbH QCk Qoa QcU QY.
Import QaJ QwG.
Import Qbx QGe QaK Qao Qac Qan Qai QaT Qah Qaw QqK Qx1 QdV Qxj Qb2 Qag QbU QTX QaX QaM QQ QjV Qgq Qpl Qbv QJ QN Qae Qbs Qba Qad Qul QDX QZ3 Qb3R QSj QUj QcH0 Qab Qdv QaE QbR9 Qaj QcHU QPT Qaa QZ QU.
Import panSem.
Import QBa Qaw Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qhj Qat Qas QaC QbU.
Import SourceSemantics.
Import Qai Qd3 Qan QY QU Qad.
Import panProps.
Import QFk Qah Qkf QOF QUp.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QgL QSS Qbkz Qbfg QdA Qez Qas QT QU Qan Qah QQ QbM Qai QJ Qab Qaj QcR6 Qmq Qfp Qpf QnN QY QN Qat QG QcTV Qag Qbg QaW Qaf Qlf QjE Qau Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QcU QdV QaX QZ Qa3 Qa6 Qgq Qad Qaj Qaa Qbb QQ Qbv QbL.
Import Parameters.
Import lemmas.
Import Qpl QjV Qba Qul Qaa QwG Qx1 QgF Qcb Qco8 Qco7 Qya Qagk QDh Qkq QR3 Qco9 QAA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64), (Ybd start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YDo mid bs tx log msg fence first(Yaj base packet stop) /\ YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yaj base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yemw s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(Yhnl s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbF in*;now rewrite Gl|].
split;[apply(Yhng s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yl in*;now rewrite Mem|].
split;[apply(YI9 s t msg);[unfold Yl;now rewrite Mem|exact Loc]|].
exact(Yg3d s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->Yfu Yim Y36 Yv3 p=false ->reached QG.entry_call start p en ->YgO start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=YoX(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yim creation_child_mark before_creation)(functions guestAst)=true/\ Yfu Yim creation_child_mark before_creation QG.entry_call=true/\ Yfu Yim creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->YgO start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YEt deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 48)%w=memory caller(msg+n2w 48)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yj1I start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YJ _ _ C _ _ W)as Cw.
pose proof(Yay _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(Ybe3 _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YJC start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yl w msg 24=Word ptr)by(unfold Yl;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj1H w caller msg ptr Cw Mw(Y2s u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:YpK u msg).
{ apply(YbeJ start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y2s u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YMQ w caller YdR hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YBi key(Reflected key In)w caller YdR hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yl u msg 24=Word(n2w 0)).
{ pose proof(Yj1J w caller msg Cw Mw RegionW Path)as Z;unfold Yl in*;now rewrite<-Mem. }
assert(Zero:Yl caller msg 24=Word(n2w 0)).
{ unfold Yl in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y9q u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd3 caller bs tx msg fence first(Yaj base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdUV start w C W)as(d&Init&From).
pose proof(YJ _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yai _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yai _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiRX input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:YgO start deploy x).
{ destruct(range_below_output start w Ybe C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(Yhnk u caller(locals u)target bs tx msg fence first hp stop base(YJ _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yemv u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(Yhno u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(Yhnp u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg3d u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj1N input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 48)%w)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YC;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhnb caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia) (Ygz caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YEt deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeW _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call v)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qcf.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YEt p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 48)%w=memory s(m+n2w 48)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(YoX(strlit "process_message"))Yfp s creation_body en ->lower<=clock s ->memory s(m+n2w 48)%w=memory en(m+n2w 48)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qcf.entry_body s _ _ _ _ _(YJ _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(Ybe3 _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbJ _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YJ _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbJ _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 48)%w=w2n m+48)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj1P input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 48)%w)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YC;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End Qdss.
Module Qdst.
Import Qaa Q4s.
Import Qhz QtJ Qba QeE QbH Qgq QGe QCk Qoa QcU QY.
Import QwG Qbx QFY Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QcU QdV QaX QZ Qa3 Qa6 Qgq Qbb QQ Qbv QbL Qpl QjV Qba Q4s Qaa QwG Qco0.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH Qba Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QwG QzD QFY Qbx QdV QcT0 Qac Qa3 Qbv Qa5 QU QHz Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import QA1 Qcy4 QwG Qco0 Qgq QaX.
Local Opaque evaluate Yi guestAst.
Import QJc QdsL Qdss.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yaf sys).
Hypothesis Sources:YbeL start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->YZi s ptr.
Proof. intros T R N;exact(proj1(Yj18 start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPa _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yaf sys YhK wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Ybn s msg 48=Ybn wrapper base 48.
Lemma route_low s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(Ylil _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")msg ->YZi s msg/\low s msg) ->reached Yaf sys(YrQ(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_no])YhK entry(YrQ(strlit "process_message"))last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVP entry u p C Prefix)as(Slot& ->);apply YbSe in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpK entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q entry u _ msg C Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybn,Yl in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")m ->YZi s m) ->reached Yaf sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yaf sys YhK en/\Ya en(strlit "msg")msg/\Yl last msg 48=Yl en msg 48.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPa _ _ Top _ _ At0)as At.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpK en msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yl;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yaf sys Yfp s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yaf sys creation_body en/\Ya en(strlit "msg")msg/\Yl s msg 48=Yl en msg 48.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPa _ _ Top _ _ R0)as R.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ym5 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtA _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1V _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yl;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yaf sys Yco s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yl en msg 48=Yl v msg 48)by(unfold Yl;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybn in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybn,Yl in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End Qdst.
Module Qdsu.
Import Qc3d.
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
Import QT Qag QU Qan QaJ QQ Qac QJ QY QN Qak Qiz.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaJ QU Qan Qay Qby QaD QgV QmJ Qb8 QbY QdW Qa7 Qcg QdG QeW Qiz Qp9 QXx Q2a Qpk QHn QTW Qk7 Qre QR3 QcGh QwX QHL Qt9 QFA QcHp Q2L QcHq Q9x QHG QcHv QLJ QcCj QbXy QcCW QaE Qa5 QHz QcI2 QkT QAo Qd3.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QdDr.
Definition range_payload_catalogs {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,Yk4E start pl/\YPf start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ Ybd start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs.
Theorem range_payload_for input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhqw eligible start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(YhqP input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YeiN input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YeiQ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9A input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhna input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yevp input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygx b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPw b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh89 start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXZ start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YYg input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yai _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yai _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydx Yo6=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjV,b)=(None,bret) ->lower+1<=clock bret -> (Ygx b bo arr pl rows n bs ws b/\YkC b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws bret/\YkC bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4U input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylt b Yju h ->evaluate(YgI,h)=(None,hret) ->lower+1<=clock hret -> (Ygx b bo arr pl rows n bs ws h/\YkC h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws hret/\YkC hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yju h YgI h).
{ change(reached(Seq YgI YhV)h YgI h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4U input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yet YfC)init ->lower+1<=clock init ->Ygx b bo arr pl rows n bs ws init/\YkC init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhqf input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yew4 b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init/\YkC init bs bo)by(intros init R;pose proof(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:YhqQ start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfo start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yaf x ->lower+1<=clock x ->Ygx b bo arr pl rows n bs ws x/\YkC x bs bo).
{ intros x Rx Tx.
exact(Yew3 start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygx b bo arr pl rows n bs ws u ->Ygx b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:YewB start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yaf pre ->lower+1+1<=clock pre ->Ylv bo arr pl rows n bs(fun c=>c=ws)pre ->YkC pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(YhqU input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
destruct(Yn4 input ctxt s0 k b(lower+1)D U P Tb Rb)as(pl' &hdr' &bo' &count' &_&Nibble&Front&Payload&_).
unfold Ya in Pl,Payload;rewrite Pl in Payload;injection Payload as<-.
pose proof Cat as((_&_&PlBs&_) &_).
exists bo,arr,pl,rows,n,bs,ws,bo;split;[destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b(lower+1)pl D U P Rb Tb Pl)as(? & ? & ? &O);exact O|].
split;[exact Wc|split;[lia|split;[exact JB|split;[exact Nibble|split;[exact Front|lia]]]]].
Qed.
Theorem range_payload_package input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhg start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros D start U P Res.
refine(range_payload_for input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRk input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPD Yk7 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhgZ input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>YhgF Yk7 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qdsu.
Module Qdsv.
Import Qhz QtJ QbH QCk Qoa QcU QY.
Import QaJ QwG.
Import Qbx QGe QaK Qao Qac Qan Qai QaT Qah Qaw QqK Qx1 QdV Qxj Qb2 Qag QbU QTX QaX QaM QQ QjV Qgq Qpl Qbv QJ QN Qae Qbs Qba Qad Qul QDX QZ3 Qb3R QSj QUj QcH0 Qab Qdv QaE QbR9 Qaj QcHU QPT Qaa QZ QU.
Import panSem.
Import QBa Qaw Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qhj Qat Qas QaC QbU.
Import SourceSemantics.
Import Qai Qd3 Qan QY QU Qad.
Import panProps.
Import QFk Qah Qkf QOF QUp.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QgL QSS Qbkz Qbfg QdA Qez Qas QT QU Qan Qah QQ QbM Qai QJ Qab Qaj QcR6 Qmq Qfp Qpf QnN QY QN Qat QG QcTV Qag Qbg QaW Qaf Qlf QjE Qau Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QcU QdV QaX QZ Qa3 Qa6 Qgq Qad Qaj Qaa Qbb QQ Qbv QbL.
Import Parameters.
Import lemmas.
Import Qpl QjV Qba Qul Qaa QwG Qx1 QgF Qcb Qco8 Qco7 Qya Qagk QDh Qkq QR3 Qco9 QAA QdDr Qdsu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition YljU(start s:S)(a:word 64):Prop:= (forall pl,Yk4E start pl ->w2n pl<=w2n a) /\ 88<=w2n a/\ (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n a+24<=w2n bs).
Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),Yk4E start pl/\ (Ybd start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YDo mid bs tx log msg fence first(Yaj base packet stop) /\ YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yaj base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Origin|].
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yemw s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(Yhnl s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbF in*;now rewrite Gl|].
split;[apply(Yhng s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yl in*;now rewrite Mem|].
split;[apply(YI9 s t msg);[unfold Yl;now rewrite Mem|exact Loc]|].
exact(Yg3d s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->Yfu Yim Y36 Yv3 p=false ->reached QG.entry_call start p en ->YgO start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=YoX(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yim creation_child_mark before_creation)(functions guestAst)=true/\ Yfu Yim creation_child_mark before_creation QG.entry_call=true/\ Yfu Yim creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->YgO start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YEt deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\forall a,YljU start caller a ->memory mid a=memory caller a.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yj1I start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YJ _ _ C _ _ W)as Cw.
pose proof(Yay _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(Ybe3 _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YJC start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yl w msg 24=Word ptr)by(unfold Yl;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj1H w caller msg ptr Cw Mw(Y2s u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Origin&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:YpK u msg).
{ apply(YbeJ start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y2s u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YMQ w caller YdR hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YBi key(Reflected key In)w caller YdR hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yl u msg 24=Word(n2w 0)).
{ pose proof(Yj1J w caller msg Cw Mw RegionW Path)as Z;unfold Yl in*;now rewrite<-Mem. }
assert(Zero:Yl caller msg 24=Word(n2w 0)).
{ unfold Yl in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y9q u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd3 caller bs tx msg fence first(Yaj base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdUV start w C W)as(d&Init&From).
pose proof(YJ _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yai _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yai _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiRX input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:YgO start deploy x).
{ destruct(range_below_output start w Ybe C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(Yhnk u caller(locals u)target bs tx msg fence first hp stop base(YJ _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yemv u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(Yhno u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(Yhnp u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg3d u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
pose proof Regs as(? & ? & ? & ? &_&_&_&BX&XF&FM&_&_&Bkey&_).
destruct(Yj1N input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(YljU start caller)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a(L&_);exact(L pl Origin))Incl ltac:(intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhnb caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a(_&_&H);specialize(H bs Bkey);lia) (Ygz caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact Keep].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[exact Origin|].
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YEt deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeW _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call v)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qcf.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YEt p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->forall a,YljU start s a ->memory mid a=memory s a.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(YoX(strlit "process_message"))Yfp s creation_body en ->lower<=clock s ->forall a,YljU start en a ->memory s a=memory en a.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qcf.entry_body s _ _ _ _ _(YJ _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(Ybe3 _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbJ _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YJ _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbJ _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_&Bkey&_).
refine(Yj1P input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(YljU start en)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg).
- intros a(L&_);exact(L pl Origin).
- intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia].
- intros a(_&_&H);specialize(H bs Bkey);lia.
- intros a(_&_&H);specialize(H bs Bkey);lia.
Qed.
End Qdsv.
Module Qdsw.
Import Q4s.
Import Qhz QtJ Qba QeE QbH Qgq QGe QCk Qoa QcU QY.
Import QwG Qbx QFY Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QcU QdV QaX Qa3 Qa6 Qgq Qbb QQ Qbv QbL Qpl QjV Qba Q4s QwG Qco0.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qba Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QwG QzD QFY Qbx QdV QcT0 Qac Qa3 Qbv Qa5 QU QHz Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import QA1 Qcy4 QwG Qco0 Qgq QaX.
Local Opaque evaluate Yi guestAst.
Import QJc QdsL Qdsv.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yaf sys).
Hypothesis Sources:YbeL start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->YZi s ptr.
Proof. intros T R N;exact(proj1(Yj18 start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPa _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yaf sys YhK wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Context(a:word 64) (Bound:w2n a+8<=w2n base+176) (Band:forall q u,reached Yaf sys q u ->YljU start u a).
Definition low(s:S)msg:=msg=base/\memory s a=memory wrapper a.
Lemma route_low s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(Ylil _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")msg ->YZi s msg/\low s msg) ->reached Yaf sys(YrQ(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_no])YhK entry(YrQ(strlit "process_message"))last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVP entry u p C Prefix)as(Slot& ->);apply YbSe in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpK entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q entry u _ msg C Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Keep.
unfold low in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")m ->YZi s m) ->reached Yaf sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yaf sys YhK en/\Ya en(strlit "msg")msg/\memory last a=memory en a.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPa _ _ Top _ _ At0)as At.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpK en msg)by(exists hp,fp,sp;auto).
pose proof(route_low en msg ltac:(lia)At0 Me)as Gas.
pose proof(Yd6Q en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
specialize(Keep a(Band _ _(reached_trans _ _ _ _ _ _ At0(YdH _ _ _ _ _ Prefix)))).
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yaf sys Yfp s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yaf sys creation_body en/\Ya en(strlit "msg")msg/\memory s a=memory en a.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPa _ _ Top _ _ R0)as R.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ym5 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtA _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1V _ _ _ Path)Time a(Band _ _ R0))as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
exact Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yaf sys Yco s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Transfer).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:memory en a=memory v a)by(now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Transfer.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End Qdsw.
Module Qdsx.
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
Import Qb8 QT Qcc Qai QJ QN QG Qk7.
Import words.
Import Qai1 Qk7 Qbs QaH Qay Qai.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import QG QaA Qak QQ Qdm Qgy QaX Qae Qac Qah QaT Qan QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qcc Qau Qfw Qa8 QbL QpL QsJ Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qcc Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qc4 QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import QjO Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas Qcc Qau Qay Qbs Qai QN QT QJ QU QG QQ QaX Qae Qac Qah QaT Qan Qab QbL QpL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import QjO Qay Qc4 QpL QNp QY2 Qb0x QQ QaH QfG Qac QJ Qab Qfv QN Qae Qbs.
Import Base.
Import Qas Qan QaM QfG Qfv Qau Qay QU Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qcc Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import Qay.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qan Qah QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QdW Qb8 QaH QT QU QaA Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qai Qem QRI.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 Qdm QBa Qah Qfv QTP Qgb QbL QpL Qrl Qg7 Qa8 Qeg.
Import Qan.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qay Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab QaA Qak QU.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qc4 Qfw Qay QKF QEU QdB QDH QLw QaM Qdm Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qan Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S Qae QbRZ Qac Qah QU.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW QaA Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QaA QpO QgU Qay QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj Qab Qac Qgk Qfs Ql8 Qae Qan Qgx Qa3 Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qpk Qay Qk7 Qiz QUT QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QeV QeB QdB Qab Qdm QdG QaP Qtz QT QU Qcc Qan QQ QJ QN QjO QaA QEL Qau Qit Qas QG Qae Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QeW QdW QEc Qc4 QbY Qrg Qmf QTs.
Import QQG Qcq9 QG QJ QN QT QU QQ Qac Qah Qai Qak QdG QbY Qrg Qmf Qc4 Qcc Qvs QCt Qae QeV QwX Qiz Qcq5 Qcq6.
Import QjO Qc4 QCt Qvs Qtz QEc Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe QdB Qq7 Qmz QJ Qai QQ QG QN QT Qac QeB.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import Qcc Qab QU Qa8 QaT Qau Qae QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy Qan ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QUJ QzX Qtu Qic QrY QTs Qk7 QdDt QdDu QdDv QdDY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition low_kept(start:S)(cell:word 64)(b u:S):=forall a,Yk4L start a ->w2n a<=w2n cell+16 ->memory u a=memory b a.
Definition low_count(start b u:S)bo arr pl rows n bs cell:=count_state start u bo arr pl rows n bs cell/\low_kept start cell b u.
  Definition beacon_low_words(start:S)lower:=forall b sys v z cell,reached QG.entry_call start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Yx1 Yk7 b sys ->reached YaO b sysbody sys ->evaluate(sysbody,sys)=(Some(panSem.Return v),z) ->lower<=clock z ->low_kept start cell b z.
Definition transaction_low_words(start:S)lower:=forall bo arr pl rows n bs cell en last v,YHJ start bo arr pl rows n bs cell ->reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return v),last) ->lower<=clock last ->count_state start en bo arr pl rows n bs cell ->low_kept start cell en last.
Definition beacon_entered(b:S)lower:=exists sys,reached YaO b sysbody sys/\lower<=clock sys.
Lemma low_kept_trans(start b s t:S)cell:low_kept start cell b s ->low_kept start cell s t ->low_kept start cell b t.
Proof. intros A B a L W;exact(eq_trans(B a L W)(A a L W)). Qed.
Lemma low_spot_88(start:S)a:Ydk start a ->88<=w2n a.
Proof. intros(L&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia. Qed.
Section Steps.
Variables(start:S)(bo arr pl rows:word 64)(n:word 64)(bs cell:word 64)(b:S).
Hypothesis CellBs:w2n cell+24<=w2n bs.
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Local Abbreviation W s:=(count_state start s bo arr pl rows n bs cell).
Local Abbreviation V s:=(low_count start b s bo arr pl rows n bs cell).
Lemma low_count_step s t:(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->V s ->W t ->V t.
Proof.
intros K(_&L)Wt;split;[exact Wt|];intros a Spot Le.
pose proof(low_spot_88 start a(proj1 Spot)).
rewrite(K a ltac:(lia)ltac:(lia));exact(L a Spot Le).
Qed.
Lemma low_count_frame s t:mapped s ->Yj t=Yj s ->V s ->V t.
Proof.
intros M E Vs;refine(low_count_step s t _ Vs(count_frame start bo arr pl rows n bs cell BlockLow KeyLo s t M E(proj1 Vs))).
intros a _ _;exact(f_equal(fun u:S=>memory u a)E).
Qed.
Lemma low_count_ancestor s t:mapped s ->evaluate(YrC,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj9y start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
destruct(Yj9v start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&Lim&Room&Low&Bs).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
intros a _ Hi;exact(proj2(YXW en last bs(n2w 1)a v AtBs Offset Fit ltac:(left;lia)Body)).
Qed.
Lemma low_count_balance_index s t:mapped s ->evaluate(YHO,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj9x start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
change YHO with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
reflexivity.
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YB QG.entry_call start lower.
Hypothesis Saved:YA QG.entry_call start lower.
Lemma low_count_fresh s t:lower<=clock t ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj9z start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t Cut At Run(proj1 Vs))).
destruct(Yj9v start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(q&Hq&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ytx start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&_&_&_&_&Keep).
unfold Yn in H,Hq;rewrite H in Hq;injection Hq as<-.
intros a Lo Hi;exact(Keep a Lo ltac:(lia)).
Qed.
Lemma low_count_decoder s t v:lower<=clock t ->reached QG.entry_call start Ym9 s ->evaluate(Ym9,s)=(Some(panSem.Return v),t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(YjA0 start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t v Cut At Run(proj1 Vs))).
destruct(Yj9v start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeAI start s t lower v hp Mapped Base Paired Saved ltac:(lia)At H ltac:(lia)Run)as(_&_&_&_&Words&_).
intros a Lo Hi;exact(Words a Lo ltac:(lia)).
Qed.
Lemma low_count_transactions s t: (forall en last v,reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return v),last) ->lower<=clock last ->V en ->V last) ->reached QG.entry_call start Yet s ->evaluate(Yet,s)=(None,t) ->lower<=clock t ->V s ->V t.
Proof.
intros Tx At Run Cut C.
set(inv:=fun u:S=>mapped u/\V u).
assert(Frame:forall u v,Yj v=Yj u ->inv u ->inv v).
{ intros u v Eq(Mu&Cu);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame u v Mu Eq Cu)]. }
assert(Decode:forall u v ret,reached QG.entry_call start Ym9 u ->evaluate(Ym9,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder u v ret Time Site Eval Cu)]. }
assert(Body:forall u v ret,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YI _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time Cu)]. }
exact(proj2(YeAF inv Frame start lower Decode Body s t Mapped At Run Cut(conj(path_mapped _ _ _ _ Mapped At)C))).
Qed.
End Steps.
Section Block.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let root:=QG.entry_call.
Let lower:=high+1.
Hypothesis U0:YB root start high.
Hypothesis P0:YA root start high.
Hypothesis Seeds:YbR start high.
Hypothesis Txs:Yfx start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.
Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Local Lemma U:YB root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YA root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:YmE start lower.
Proof. exact(YwI input ctxt s0 k high D U0 P0 Seeds). Qed.
  Lemma beacon_return b ret cell:reached root start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->evaluate(YjV,b)=(None,ret) ->lower<=clock ret ->beacon_entered b lower/\low_kept start cell b ret.
Proof.
intros Rb Ws Run Time.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&_&Eq).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(rewrite Eq in Time;exact Time).
pose proof(evaluate_clock _ _ _ _ Body)as Tick.
set(sys:=set_locals ls(dec_clock b))in*.
assert(Rs:reached YaO b sysbody sys).
{ assert(Rc:reached YaO b YjV b)by(change YaO with(Seq YjV Yon);eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite(proj2 beacon_call_shape)in Rc;eapply reached_child;[exact Rc|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look(YkA _ _ _ _ Run))). }
split;[exists sys;exact(conj Rs(N.le_trans _ _ _ Tm Tick))|].
intros a Spot Le;rewrite Eq;change(memory mid a=memory b a).
exact(BeaconLow b sys rv mid cell Rb Ws ltac:(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl)))Rs Body Tm a Spot Le).
Qed.
Lemma witness_room b cell bs:reached root start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->beacon_entered b lower ->w2n cell+128<=w2n bs/\Yk4K start(w2n cell+40).
Proof.
intros Rb Ws Bs(sys&Rs&Time).
destruct(Yk4M input ctxt s0 k b sys lower D U P Rb Rs Time)as(w&bs1&lo&hi&Ws1&Bs1&Room&_).
rewrite Ws in Ws1;injection Ws1 as<-;rewrite Bs in Bs1;injection Bs1 as<-.
split;[exact Room|].
intros b1 w1 Rb1 Ww;pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
rewrite Ws in Ww;injection Ww as<-;lia.
Qed.
  Lemma history_entry_low b h hargs ls rt vs:reached root start YaO b ->QUT.history_cache_origin b h hargs ->reached root start Yju h ->extra.OPT_MMAP(eval h)hargs=Some vs ->lookup_code(panSem.code h)(strlit "process_unchecked_system_transaction")vs=Some(sysbody,(ls,rt)) ->clock h<>0 ->forall v z,evaluate(sysbody,set_locals ls(dec_clock h))=(Some(panSem.Return v),z) ->lower<=clock z ->let sys:=set_locals ls(dec_clock h)in reached root start sysbody sys/\beacon_entered b lower/\exists bo arr pl rows n bs cell,Yk3k s0 k b bo arr pl rows n bs cell/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ low_count start b sys bo arr pl rows n bs cell/\low_count start b z bo arr pl rows n bs cell.
Proof.
intros Rb Origin Rh Vals Look Fuel v z Run Cut sys.
destruct(Yi0p input ctxt s0 k lower D U P Systems b h hargs ls rt vs Rb Origin Rh Vals Look Fuel v z Run Cut)as(Rs&bo&arr&pl&rows&n&bs&cell&Facts&Cs&Cz).
pose proof Facts as(_&Places&_).
pose proof Places as(b1&Rb1&_&Ws&Bs&_).
pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
pose proof Origin as(_&_&z0&RunB&Thz&Fr).
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
destruct(beacon_return b z0 cell Rb Ws RunB ltac:(change(clock z<=clock h-1)in Tick;lia))as(Entered&LowB).
destruct(witness_room b cell bs Rb Ws Bs Entered)as(Room&Top).
assert(LowS:low_kept start cell b sys).
{ intros a Spot Le;change(memory h a=memory b a).
exact(eq_trans(f_equal(fun u:S=>memory u a)Fr)(LowB a Spot Le)). }
split;[exact Rs|split;[exact Entered|]].
exists bo,arr,pl,rows,n,bs,cell;split;[exact Facts|split;[exact Ws|split;[exact Bs|split;[exact(conj Cs LowS)|split;[exact Cz|]]]]].
refine(low_kept_trans start b sys z cell LowS _).
intros a Spot Le.
exact(system_call_keeps_low input ctxt s0 k high D U0 P0 Seeds(Yk4I input ctxt s0 k high D U0 P0 Seeds)bo arr pl rows n bs cell sys z v Places Rs Run Cut(proj1 Cs)(w2n cell+40)ltac:(lia)Top a(proj1 Spot)ltac:(lia)).
Qed.
End Block.
End Qdsx.
Module Qdsy.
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
Import QJZ Qb8 QT Qcc Qai QJ QeJ QY QN QG Qk7.
Import words.
Import Qai1 Qk7 Qbs QaH Qay QaV Qai.
Import QN QT QJ Qaf QaM Qc7 QbV QU ProtectedGlobal.
Import QG QaY QQ QY Qgy QaX Qac Qah QaT Qaw Qan QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qcc Qau Qfw Qa8 QbL QsJ Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qcc Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe Qas Qcc QeJ Qau Qay Qbs QcA QcD Qai QN QT QJ QU QG QQ QY QaX Qac Qah QaT Qaw Qan Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qay QaV QaJ QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qaw Qas Qan QaM QfG Qaf Qfv Qau Qay QU QaV Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln QJZ QN7 Qk7 QdG QJ0.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ Qcy QcA QcfM QcfL QcfK QcfC QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QeD QqU Qas Qcc QeJ Qou Q0Q Qlr Qha QiW QcO QcB Qfv QbV Q5U Q0B Qok Qd3 Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ Qig QcZC QcD QTz.
Import Qw5 QwY QhS.
Import QmG.
Import Qay.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qan Qah Qaw QkC QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qaf QIS QJk QG QdW Qb8 QaH QT QU Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai QaV Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6 QaY.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRo QbRR Qgx Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import QbV Qai Qoz QTO Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import Qan.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL Qbgd QbM Qui QcQ2 Q64 QcQQ QcQ3 Qay QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaY QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qaf Qa4 QaR Qab QU.
Import Qao FrameIterationWork.
Import QY Qex Qcu QjJ QcB Qbs QaV Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import QbV Qc7 QKY Qhx QaJ Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw Qay QKF QEU QdB QDH QLw QaM Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qan Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau Qcy.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Qaw.
Import Q7S QaV QbRZ Qac Qah QU.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 Qaf QaMd QzF QQ QCF Qcu QAx QaY QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb Qai QY QN QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qaf Qnw QaJ Qay QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qkj Qab Qac Qgk Qfs Ql8 Qan Qgx Qa3 Qbq QaR QjW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QmJ QSN.
Import QcXF.
Import FrameIterationWork Qa4 QaR QhQ QoF Qrb.
Import Qqn Qoo QoQ QcQ0 QcQs Qha Qbz Qa3 Qr3 Q0Q Qlr Qok QcSD Q0B Qnt Qd3 QiW QcTn Qp1 Qcu.
Import BBCopy.
Import QoV Qou Qhn Qbq Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB QJ0 Q6j.
Import QbXy QcCW Qc3d QSO Q9x QcHv Qay Qk7 Qiz QTz QcpT Q5Q QTs QcpU.
Import QbV Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QaY Qah Qaw.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qrg QbY Qac QaJ QaV QeV QeB QdB Qab QdG QeW QdW Qlu QaP QT QU Qcc Qan Qmf QQ Qaf QJ QN QEL Qau Qit Qas QG QY QpM Qai QaT QHG Qum Qt8 QPS QcA Qcy QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i QeJ QcD Qa8 Qq7 QQG QqU QeD QaH QwX QXe QPX Qcq4 Qtu QcO QdDa QdDd QdDe QdDo.
Import QdDd.TopKept QdDe.TopOpusRangeRequestReturn.
Import QbXy QcCW Qc3d QHG Q9x QJ0 QdW Qc3h QcpT Q5Q QN7 QcD QqU Qcy QcA QaY QaV Q5U Qc2m QaCr QbV Qaw Qk7 Qcc.
Import QdDd QdE5 QdE8 QdDv Qdsx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem beacon_low_words_hold input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->beacon_low_words start(high+1).
Proof.
intros D start U0 P0 Seeds b sys rv fin cell Rb Wn Entry Site Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YB QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call E0 Time A0;exact(U0 p st f args bd ls sh Full R Call E0 ltac:(lia)A0). }
assert(P:YA QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
assert(Tsys:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Tb:high+1<=clock b)by exact(N.le_trans _ _ _ Tsys(Yay _ _ _ _ Site)).
destruct(YhnU input ctxt s0 k b sys(high+1)D Rb Site Tsys U P)as(bo&arr&pl&rows&n&bs&ws&Ws&Pl&Sw&Low&Cat).
rewrite Wn in Ws;injection Ws as<-.
destruct(YhRy input ctxt s0 k b sys(high+1)bo arr pl rows n bs cell D Rb Pl Root Entry Tsys U P Cat Sw Low)as(_&Frame&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yyf b sys bo arr pl rows n bs cell Mb Frame Cat)as Prior.
pose proof(proj1(proj1 Prior))as Bs.
assert(Gs:globals sys=globals b)by exact(f_equal(fun st:state 64 HostMemory.HostMemory=>globals st)Frame).
assert(Ready:system_entry_ready start sys).
{ destruct(Yj6Z input ctxt s0 k sys(high+1)D U P Root Tsys)as(b1&first&B1&F1&Fr1&Rd&_).
pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
destruct Rd as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&Ent1&Key1&Fit1&Same1).
assert(Eq:Yj sys=Yj first)by exact(eq_trans Frame(eq_sym Fr1)).
exists bo1,arr1,pl1,rows1,n1,bs1,c1.
split;[exact(Yyf first sys bo1 arr1 pl1 rows1 n1 bs1 c1(path_mapped _ _ _ _ Mb F1)Eq Cat1)|].
split;[|exact(conj Key1(conj Fit1 Same1))].
change(YdS start(Yj sys)bs1 arr1);rewrite Eq;exact Ent1. }
destruct(Yj6l input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys Ready)as(_&Seed&Index).
pose proof(Index bs Bs)as Link.
assert(KeyLo:w2n bs+80<=w2n(YD bs)).
{ destruct Ready as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&_&Key1&_).
pose proof(proj1(proj1 Cat1))as Bs1;rewrite Bs in Bs1;injection Bs1 as<-;exact Key1. }
assert(Bsb:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by exact(proj1(proj1 Cat)).
assert(Cache:YdS start sys bs arr).
{ change(YdS start(Yj sys)bs arr);rewrite Frame.
exact(YiqF input ctxt s0 k b sys(high+1)bs arr D U P Rb Site Tsys Bsb). }
pose proof(first_launch_operand input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys)as Miss.
destruct(QJZ.placed_cache_at_beacon input ctxt s0 k sys(high+1)D Root Tsys U P)as(b0&hp&w0&bs0&bo0&item&At0&_&H&_&Bs0&Early&_&Held&_).
pose proof(Yfo start b b0(proj1 M)Rb At0)as<-.
rewrite Bsb in Bs0;injection Bs0 as<-.
pose proof Held as(W0& (_&Ptr0) &_&Above&R0).
rewrite Wn in W0;injection W0 as<-.
assert(Live:forall w q,Yaz sys w q ->q=item).
{ intros w q L;change(Yaz(Yj sys)w q)in L;rewrite Frame in L;change(Yaz b w q)in L.
destruct L as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Wn in W;injection W as<-.
refine(Ya9 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
rewrite Ptr0 in Ptr;now injection Ptr. }
destruct(Yk4M input ctxt s0 k b sys(high+1)D U P Rb Site Tsys)as(w1&bs1&_&_&W1&Bs1&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Bsb in Bs1;injection Bs1 as<-.
set(top:=w2n cell+40).
assert(TopBs:top<=w2n bs)by(unfold top;lia).
assert(TopSys:Yk3q sys top)by(intros w q L;rewrite(Live w q L);unfold top;lia).
assert(TopWs:forall w,FLOOKUP(globals sys)(strlit "ws")=Some(ValWord w) ->top<=w2n w+40).
{ intros w Now;rewrite Gs,Wn in Now;injection Now as<-;unfold top;lia. }
assert(Order:forall key,FLOOKUP(globals sys)Ybw=Some(ValWord key) ->forall w q,Yaz sys w q ->Yiv bs key q).
{ intros key _ w q L c len Seg;rewrite(Live w q L)in Seg;left;exact(Early c len Seg). }
pose proof(first_top_words input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv top D Rb Pl Site U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Low Miss Seeds Link Seed Order)as Kept.
destruct(YXZ start b(high+1)M(Yac _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&_).
destruct(YYg input ctxt s0 k(high+1)D U P before Rbefore ltac:(pose proof(Yay _ _ _ _ ToB);lia))as(be&hpe&Be&_).
rewrite Be in BeB.
pose proof(YhRk input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB)as Room.
pose proof(YgPD Yk7 sys input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)as Band.
destruct(first_join_words top input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>YhgF Yk7 sys j input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)TopBs TopWs)as(_&_& (_&Join&_& (en&mark&Seen&Inc&Words)) &_).
pose proof(YJ _ _(proj1 M)_ _ Root)as Csys.
assert(After:forall e,reached sysbody sys YeJ e ->forall a,w2n YG<=w2n a ->Ybd start a ->w2n a+24<=top ->memory fin a=memory e a).
{ destruct Join as(e1&m1&last&packet&tx&log&buf&dir&floor&msg&fence&tab&stop&Seen1&Out&Inc1&Mark&Exit&Geo&_&Pk&_).
pose proof(YDY sys e1 en Csys Seen1 Seen)as ->.
rewrite Inc in Inc1;injection Inc1 as<-.
intros e At a Sa Na Fa.
pose proof(YDY sys e en Csys At Seen)as ->.
assert(Visit:reached sysbody sys YoK mark)by(eapply reached_child;[exact Seen|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yig _ _ _ _ Inc);exact Out).
assert(Ends:high+1<=clock last).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Mark in T;cbn[snd]in T;exact(N.le_trans _ _ _ Cut T). }
refine(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Exit:memory fin a=memory last a)_).
refine(eq_trans _(Words a(or_intror(conj Fa(conj Sa Na))))).
refine(YhPv start mark last(high+1)packet a rv M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Visit)OutM _ Ends Mark).
pose proof Prior as(_& (_&_&_&_&_&_&_&_&_&_&_&_&_&BoArr&_) &_);lia. }
intros a(Spot&_)Aw.
refine(eq_trans _(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Frame:memory sys a=memory b a)).
refine(low_system_return_passes_addresses input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell rv top D Rb Pl Root Site U P Cut Run Prior KeyLo Kept(ex_intro _ en Seen)After a Spot ltac:(unfold top;lia)ltac:(unfold top in TopBs;lia)).
Qed.
End Qdsy.
Module Qdsz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qaw QaJ Qai Qab QQ QG QN QT Qac QeB Qln QuD Qxb Qb8 Qgd Qre Qiz QwX Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT QY Qaw Qai.
Import QbY Qak Qac Qc7 Qgn QaM Qab QXc QaP QZv QZy Qkp.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy Q4S ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b Q41 Q4P Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4Q Qdu QIg Q5u Q5R Q4Z QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qk7 QdW QZp QCd QcsU Qum Qs9 Qc4 Qmf QwO.
Import alist.
Import QeE QaA Qdm QdG QeW QpL QNg QR3 QLJ QoW.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QY QaT Qau Qas Qab Qac QaP Qaw QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz QeB Qpk Qc4 QbY QbS.
Import extra.
Import SiteTracker QbL.
Import Qb2j QqP Qaw Qah QaJ QdG Qrg Qmf Qvs QCt QeV Qab Qiz QaM Qas QG QN QT QJ QQ Qac QY.
Import QHm Qak Qdm Qai Qpk QbY Qc4 QaA QbS QcsX QcsV Qcsc QrT Qcsb QzM.
Import Qct7 Qcsq QEA Q75 QSr Qwr Qcss QCd QzI QV6 QzH QnI Qms Qcsp QaX Qct8 QzM.
Import QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QSr QZ7 QEA Qcv5 QzM QYS.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qaw Qah QaJ QQ Qai QJ QoW Qre QY QN QG Qak Qac QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS.
Import FunctionalExtensionality PropExtensionality.
Import Q75 Qcsp Qcsr Q9S Qcss QEA Qcsq QCd Qct8 Qct7 QnI Qms Qcv6 QrT.
Import Qcsi Qcsc QF1 QAm QbS QaJ QY.
Import Lia.
Import Ast HostMemory.
Import QcO QCd Q9S QEA QV6 Qwr Q75 Qcv8 Qcv9 QEX Qum Qmf Qq7 Qc4 Qs9.
Import Qxb Qiz QzM.
Import QbM Q1f.
Import Qtu QO2 QnI QqU Qms QrT QzX QsN Qu8 Qnq Qpk QNr QL1 QoW QwO.
Import Qsg Qre.
Import QUU QC9 Qcs3 Q6D Qcry Qcs1 Qcrd QVP Qcrb QDo QM7 QPM Qcro Qcrn QSO Qcsi Qcsc Qcv6 Qcv7 Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 Qai1 Qk7 Qbs QaH Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QG QaA Qak QQ QY Qdm Qgy QaX Qac Qah QaT Qaw QeV Qhf QaJ QiM Qiq QeE QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL QpL QsJ Qfv QfG Qao.
Import Qem QbZ QaP Qas Qt8.
Import SiteTracker.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe.
Import QaT.
Import QsJ.
Import QbL QaX.
Import Qc4 QpL QaJ QNp QY2 Qb0x Qaw Qas QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB QbS Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QdW Qb8 QaH QT QaA Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI Qwf.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 Qdm QBa Qah Qaw Qfv QTP Qgb QbL QpL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab QaA Qak.
Import Qao FrameIterationWork.
Import QY Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qc4 Qfw QKF QEU QdB QDH QLw QaM Qdm Qgy QeV Qhf QiM Qiq QeE QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Qaw.
Import Q7S QbRZ Qac Qah.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW QaA Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QaA QpO QgU QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj Qab Qac Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qpk Qre Qk7 Qiz QbS QUT QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QQ QN QT QJ QaJ QeV QeB QdB Qab QaA Qdm QdG QaP QEL Qau Qit Qas QG QY Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QR3 QwO QeW QLJ QdW QoW QNg Qc4 QbY Qrg Qmf QeE QTs.
Import QQG Qcq9 QwX Qiz Qcq5 Qcq6.
Import Qc4 QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QSY QzX Qtu QTs Qk7 QdDY Qab Qcsi Qcsc Qcv6 Qcv7 Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 QdE3 QdE9 QIS QJk QbS Qdsx Qdsy QdGS QdGU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YB root start high.
Hypothesis P0:YA root start high.
Hypothesis Seeds:YbR start high.
  Theorem loop_code_seed init0:reached root start(Seq Yet YfC)init0 ->lower<=clock init0 ->exists b bo arr pl rows n bs cell,reached root start YaO b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ beacon_entered b lower/\ YHJ start bo arr pl rows n bs cell/\ w2n cell+24<=w2n bs/\ low_count start b init0 bo arr pl rows n bs cell.
Proof.
intros Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycm _ _ _ U0 P0)as(U&P).
pose proof(Yac _ _ _ D)as B.
destruct(YLq start init0 M Seen)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtA _ _ _ _ _ b init0 systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path YlB(Seq Yet YfC)init0(Seq YjV Yon)b)in Way.
destruct(YwL YlB _ init0 b YjV Yon eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(ProofBatch0142.QSY.open_binding YlB _ init0 bret(strlit "lasth")One Ycts(Seq YCq Yju)eq_refl Next)as(val1&Arg&Valid&More).
destruct(YwL YlB _ init0 _ YCq Yju eq_refl More)as(h&Hash&History).
change(caller_path YlB(Seq Yet YfC)init0(Seq YgI YhV)h)in History.
destruct(YwL YlB _ init0 h YgI YhV eq_refl History)as(t&Run&Tail).
assert(Rb:reached Ylt b Yon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Bh:reached Ylt b Yju h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
pose proof(reached_trans _ _ _ _ _ _ At Bh)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(Cut0:clock init0<=clock t)by(exact(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
destruct history_call_is_system as(args&Args).
assert(Rc:reached QG.entry_call start YgI h).
{ eapply reached_child;[exact Rh|];change Yju with(Seq YgI YhV);apply seq_left_run. }
destruct(YZD start h M Rc)as(b1&ret&B1&BeaconRun&_&FrameH&Th&_).
pose proof(Yfo start b b1(proj1 M)At B1)as<-.
assert(Origin:QUT.history_cache_origin b h args).
{ split;[exact Bh|split;[exact Args|exists ret;exact(conj BeaconRun(conj Th FrameH))]]. }
pose proof Run as Run1;rewrite Args in Run1.
destruct(YbM _ _ _ _ _ Run1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as Eq;subst pc.
set(sys:=set_locals ls(dec_clock h))in*.
assert(Entry:Yx1 args h sys)by(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl))).
assert(Rsys:reached QG.entry_call start sysbody sys).
{ eapply reached_child;[exact Rc|];rewrite Args;apply called_run with(rt:=rt);exists vs;split;[exact Vals|split;[exact Look|exact(YkA _ _ _ _ Run1)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
change(clock init0<=clock mid)in Cut0.
assert(Fuel:clock h<>0)by exact(YkA _ _ _ _ Run1).
destruct(history_entry_low input ctxt s0 k high D U0 P0 Seeds(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)b h args ls rt vs At Origin Rh Vals Look Fuel rv mid Body ltac:(lia))as(_&Entered&bo&arr&pl&rows&n&bs&cell& (Pl&Places&Sponge&Cat) &Ws&Bs&_&Cm).
pose proof Places as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(CellBs:w2n cell+24<=w2n bs)by(destruct(Qdsx.witness_room input ctxt s0 k high D U0 P0 b cell bs At Ws Bs Entered)as(Room&_);lia).
assert(Mm:mapped mid)by exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)).
pose proof(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo mid(set_locals(locals h)mid)Mm eq_refl Cm)as Ct.
assert(Same:forall u v,mapped u/\low_count start b u bo arr pl rows n bs cell ->Yj v=Yj u ->mapped v/\low_count start b v bo arr pl rows n bs cell).
{ intros u v(Mu&Cu)E;split;[change(mapped(Yj v));now rewrite E|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo u v Mu E Cu)]. }
set(inv:=fun u:state 64 HostMemory.HostMemory=>mapped u/\low_count start b u bo arr pl rows n bs cell).
assert(Rt:reached QG.entry_call start YhV(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rh|];change Yju with(Seq YgI YhV);apply seq_right_run;exact Run. }
assert(First:inv init0).
{ pose proof(path_mapped _ _ _ _ M Rt)as Mt.
destruct(YwL YlB _ init0 _ panLang.Skip _ eq_refl Tail)as(u0&Sk&Tail1).
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R1:reached QG.entry_call start(Seq fresh_tx_call(Seq YrC YwK))(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rt|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YwL YlB _ init0 _ fresh_tx_call(Seq YrC YwK)eq_refl Tail1)as(v&Fresh&Tail2).
assert(FreshAt:reached QG.entry_call start fresh_tx_call(set_locals(locals h)mid))by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail2))as Tv.
pose proof(low_count_fresh start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M B U P _ v ltac:(lia)FreshAt Fresh Ct)as Cv.
assert(R2:reached QG.entry_call start(Seq YrC YwK)v)by(eapply reached_child;[exact R1|apply seq_right_run;exact Fresh]).
pose proof(path_mapped _ _ _ _ M R2)as Mv.
destruct(YwL YlB _ init0 v YrC YwK eq_refl Tail2)as(w&Anc&Tail3).
pose proof(low_count_ancestor start bo arr pl rows n bs cell b CellBs BoLo KeyLo v w Mv Anc Cv)as Cw.
pose proof(YI _ _ _ _ Anc Mv)as Mw.
change(YwK)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yet YfC)))in Tail3.
destruct(ProofBatch0142.QSY.open_binding YlB _ init0 w _ _ _ _ eq_refl Tail3)as(v1&_&_&Tail4).
destruct(ProofBatch0142.QSY.open_binding YlB _ init0 _ _ _ _ _ eq_refl Tail4)as(v2&_&_&Tail5).
assert(E:init0=set_var(strlit "i")v2(set_var(strlit "ptxs")v1 w)).
{ inversion Tail5;subst;first[reflexivity|match goal with H:YlB _=false|- _=>vm_compute in H;discriminate H end]. }
exact(Same w init0(conj Mw Cw)(f_equal Yj E)). }
exists b,bo,arr,pl,rows,n,bs,cell;exact(conj At(conj Ws(conj Bs(conj Entered(conj(conj Places(ex_intro _ b(conj At Cat)))(conj CellBs(proj2 First))))))).
Qed.
End Loop.
End Qdsz.
Module Qdt0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qau QJ QT QG QaX Qab Qa8 QZ Qan.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT QaoC Qai QJ Qau QG.
Import lemmas.
Import Qbnl Qbnn QbY Qb8 QT Qfw Qai QJ Qau QG QaoC QdDq QdDr.
Open Scope N_scope.
Import QdDv Qdcu QddV QddY.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QddZ Qdsx QddX Qaa.
Theorem code_after_beacon input ctxt s0 k b sys lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body sys ->lower<=clock sys ->memaddrs t=memaddrs b ->be t=be b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals b)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals b)(strlit "bs") ->Qdsx.low_kept start cell b t ->code_db start t.
Proof.
intros D start U P Rb First Time Dom Byte Cell W B Keep.
destruct(YlNB input ctxt s0 k b sys lower D U P Rb First Time)as(ws&bs&lo&hi& (rows&CI) &Ws&Bs&Room&_&Hi&Here&_&Spot&_).
rewrite Ws in Cell;injection Cell as<-.
assert(Next:YlN5 t ws hi rows).
{ apply(YlN8 b t ws hi rows CI Dom Byte).
- unfold Yl;apply Keep;[apply Spot|];rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
- intros a L H;apply Keep;[exact(Spot a L)|lia]. }
destruct Next as(tab&keys&nodes&order&cap&Link&Low&Gap&Top&Index).
exists ws,bs,tab,keys,nodes,order,cap,rows.
split;[now rewrite W|split;[now rewrite B|split;[exact Link|split;[lia|]]]].
split;[exact(proj1(Spot tab Low))|split;[|exact(conj Top(conj Gap Index))]].
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qdt0.
Module Qdt1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qac Qag Qby QeB Qay Qln QuD QfQ Qxb Qez Qb8 Qgd Qat QZ Qcc Qiz QwX QkD QbO Qa8 Qau QaT Q2B QcA Qcy QBs QGi Q3i Qlu.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeL QnM QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qcb QZ Qan QgF Qag QbY Qak Qac Qcr Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy Qkp.
Import QY1 QkD ProtectedGlobal Qbv Qcc.
Import HostMemory.
Import Qag Q15 Q3u Qat Qau QeJ QBs QDo Q3h QpM.
Import QaC Qas QHR QaE Qwn Qkf QlS QaD QbM Qfn Qbs Q2h QTy Qdc QnN Q4S Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa7 QaV Q3Q Qjx QcB Qj5 QgL QfJ QZm Q4m QZd Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b Q41 Q4P Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4Q Qdu QIg Q5u QzG Qp9 QE2 Qd8 Qbg Q5R Q4Z QcD Q3J QFk QyC QQA QTc QhQ QcO Qmq Qpf QMX QU4 QlD QFM QGB QJ5 Q3D QYS QSr QZ7 Q6x QEA Qt9 QHL Qk7 QdW QZp QCd QcsU QcG4 QcA QJb Qa5 QL9 QSq Qum Qs9 Qc4 Qmf QwO QHn.
Import alist.
Import QeE QaA Qdm QdG QeW QpL QR3 QoW.
Import words alignment.
Import QJC QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbO QcA QaT Qau Qat Qay Qas QZ Qab QU Qac QcX QaP Qaw QT QaJ QUb.
Import Q70 Q7f QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QnM Qkp Q8I Q8J QHm Qiz Qp9 QeB Q0I Q55 QcG1 Qpk Qlu Qc4 QbY Qcc Q8N QgF Qag Qez Qa7 QcG3 Q7u Qfn QjP QaV.
Import extra.
Import Qb2o Qb2y Q5r SiteTracker QbL Qcb.
Import Qb2z QIm Qb30 QXx QcF1 Q8N Qag Qez Qa7 QRK Qb2j QcEt QbXX QqP QU Qaw Qah QaJ QdG Qrg Qmf Qvs QCt QZ QeV Qab Qiz QaM QeA Qa5 QjP Qdc Qbv QbV Qas QG QN QT QJ Qaf QQ Qac QY QaV Qae.
Import QHm Qak Qoy Qcc QaD Qdm Qai QcFD QcFC Qb33 QcEx QcFb QcG4 QcG1 QcEq Qpk QbY Qc4 QaA QcEh QgF QaW Qbg QcG3 Qlu Q0I QUb QcA QcGL QcsW QcsX QcsY QcsV Qcsc Qcsh QrT Qcsb QzM QrY.
Import Qg2 QeJ QRq QJb QcD QvC Qct7 Qcsq QEA Q75 QSr Qwr Qcss QCd QzI QV6 QzH QnI QlL Qms QfQ Qcsp QAF QaX Qct8 QaE QrY Qat QcsS QzM QSq.
Import QcD QJb Q3J QFk QyC QQA QTc QhQ QcO Qmq Qpf QMX QU4 QlD QFM QGB QJ5 Q3D QSr QZ7 QcsT QEA Qcv5 QfJ QSq QzM QYS.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QaD QgF QZ Qag Qaw Qah QaJ QQ Qai Qaf QJ QoW QY QN QG Qak Qac QcsV QuD QcsY QCd QcsX QFM QzG QvC QcXQ QzM QEA QV6 Qcsq QSr Qwr QYS QaC.
Import FunctionalExtensionality PropExtensionality.
Import Q75 Qcsp Qcsr Q9S Qcss QEA Qcsq QCd Qct8 Qct7 QRq QnI QlL Qms Qg2 Qcv6 QrT.
Import Qcsi Qcsc QF1 QAm QaJ QY Q84 QkT.
Import Lia.
Import Ast HostMemory.
Import QcO QFM QzG QSq QGB QCd Q9S QEA QV6 Qwr Q75 Qcv8 Qcv9 QEX QT QU Qcc Qum Qmf Qq7 Qai Qc4 QaA Qs9 Qlu Qau Qa8 Qat QaP Qf4 QeA QaV QbV QkD Qxb Qiz QRA Qs6 QzM Qaf QaD QnM QZ QaM QQ QbM Qbv Qac QJ Qwn Qfn Qa5 QN QG Qak Q1f QjP QeJ Qtu Qay QO2 QnI QqU QlL Qms QcD QrT QzX QsN QF0 Qoy Qg2 Qaw Qah Qu8 Qnq Qpk QY QNr QL1 Qcb QoW QwO Qk7 QaJ Qbg QaW Qa7 Qby Qag Qb8 QfQ.
Import QcA Qsg.
Import QcqT QUU QC9 Qae Qcs3 Q6D QE2 Qan Qcr Qcry Qcs1 Qcrd QVP Qcrb QDo QAF QcqC QgF Qd8 Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO QTr Qab Qcsi Qcsc Qcv6 Qcv7 QrY Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 Qdsx QdE2 QdDu.
Open Scope N_scope.
Module LowPrice.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem price_low_words input ctxt s0 k first en site lower bs pl rows n bo arr c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->mapped first ->Yob start first bo arr ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n arr+128 ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->Ygx first bo arr pl rows n bs c en ->forall mid p e,evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->caller_path(Yfv "price")Yf4 p(Ydn false)mid ->caller_path Ye1 Yen e Yf4 p ->Y05 start site e(lower+1) ->forall a,Ydk start a ->w2n a+24<=w2n bs ->memory e a=memory p a.
Proof.
intros D start U P At Mf Output Low Sponge Bo Arr KeyLo Code Sk(_&Inv&Word&Rows)m p e Fresh Head Tail Route.
pose proof Route as(_&_&_&_&_&_&Time&_).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Head));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
destruct(YUt start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yaf en(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YeiS start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1D start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf c dir floor D U P Mid ltac:(lia)Head Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(key&storage&Sender&Fit&Qsmall&Lsmall&C&Sl&Rt&Order).
pose proof CatEn as(_& (idx&hh&sk0&log0&owner&tab&_&Sk0&J0&_&_&JLo&_) &_).
rewrite Sk in Sk0;injection Sk0 as<-;rewrite J in J0;injection J0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as CodeAt.
pose proof Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact J).
pose proof(reached_trans _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
intros a Spot Bs.
set(small:=Ynx(YpN bs pl rows n bo arr ts log buf)key).
set(reg:=fun b len=>small b len \/ (b=a/\len=24)).
pose proof(proj1 Spot)as Sp;change(2701132496<=w2n a)in Sp.
pose proof(YjLS p bs pl rows n bo arr ts log buf _ _ Lsmall(Qcsi.YjLl p bs pl rows n bo arr ts log buf a ltac:(lia)Bs(proj1 Lsmall)))as L.
assert(Q:query_owned reg key).
{ split;[exact(proj1 Qsmall)|]. intros v W;destruct(proj2 Qsmall v W)as(b&len&O&In).
exists b,len;exact(conj(or_introl O)In). }
destruct(YjLk input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Ro SiteOut Tail ltac:(lia)BoP Jp ltac:(lia)ltac:(lia)Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender ltac:(intros b len[[(_&O)|(-> &_)]|(-> &_)];[now left|left;lia|now right])ltac:(intro Lo;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(_&WordsE).
exact(WordsE a 24 a(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia)Spot ltac:(lia)).
Qed.
End LowPrice.
Import LowPrice.
Module LowSite.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem site_low_words input ctxt s0 k lower first en site bo arr pl rows n bs c rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n c+8<=w2n bs ->w2n bs+80<=w2n bo ->mapped first ->Yob start first bo arr ->Yl first bo 32=Word rcs ->reached QG.entry_call start Yaf en ->Ygx first bo arr pl rows n bs c en ->reached Yaf en YcQ site ->YIl start site(lower+1)bs -> (forall mid p e,evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->caller_path(Yfv "price")Yf4 p(Ydn false)mid ->caller_path Ye1 Yen e Yf4 p ->Y05 start site e(lower+1) ->forall a,Ydk start a ->w2n a+24<=w2n bs ->memory e a=memory p a) ->forall a,Ydk start a ->w2n a+24<=w2n bs ->memory site a=memory en a.
Proof.
intros D start U P Low Bo Mf Seed Rcs At Guard Hit(e&pl0&rows0&n0&bo0&arr0&tx&log&buf&Route&_&_&world&item&_&_&_&_&Layout)Bridge.
pose proof(proj1 Layout)as(h&_&_&Hp&_&_&BsTx&TxH&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yaf pre YcQ site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjLb start en pre site M At PreAt Hit PreSite)as<-.
destruct(Yw0(Yfv "price")Ye1 _ _ _ _ _ ToE(ltac:(vm_compute;reflexivity):first_before(Yfv "price")Ye1(Ydn false)=Some Yf4))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
pose proof(YjLd input ctxt s0 k first en mid p lower bs pl rows n bo arr c rcs D U P At Fresh Head ltac:(lia)Mf Seed Rcs Low Bo ltac:(lia)Guard)as Pre.
intros a Spot Bs.
rewrite(Keep h a Hp(proj1 Spot)ltac:(lia)),(Bridge mid p e Fresh Head Tail Route a Spot Bs).
exact(Pre a Spot ltac:(lia)).
Qed.
End LowSite.
Import LowSite.
Module LowCache.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma live_low_clear(start en:S) (bs arr w:word 64)q(a:word 64) (size:N):YdS start en bs arr ->Yaz en w q ->w2n a+size<=w2n w+40 ->forall c k,YV q c k ->YU a size c k.
Proof.
intros(hp&w1&q1&Hp&_&Wc&_&Gap) (h&Hh&_&_&_&Wq)Place c k Sg.
assert(h=hp)by(unfold Yn in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
assert(E:q1=q/\w1=w).
{ pose proof Wc as(N1& (_&A1) &_&_&R1);pose proof Wq as(N2& (_&A2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite A1 in A2;injection A2 as Addr.
split;[exact(Ya9 en hp hp q1 q(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)|reflexivity]. }
destruct E as(-> & ->).
pose proof Wq as(_&_&_&Tab&Ready).
pose proof(proj1(Ydo en hp q c k Ready Sg))as Lo.
unfold YU;lia.
Qed.
End LowCache.
Import LowCache.
Module LowMessage.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem message_low_word input ctxt s0 k lower site ls ret packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->w2n pl+64<=w2n bs ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->YIl start site(lower+1)bs ->YHo site ->YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->QrY.Ydk start a ->w2n pl<=w2n a ->w2n a+24<=w2n bs -> (forall(wide:word 64->N->Prop)(watch:word 64->Prop), (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len) ->wide(n2w 88)(w2n bs+80-88) -> (forall p,watch p ->p=a/\(exists b len,wide b len/\YC b len p) /\ ~(w2n log<=w2n p<w2n log+YP) /\ (w2n p+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n p) /\w2n p+8<=w2n msg) -> (sourceBase<=w2n ptr ->YjL4 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first wide watch) /\ YjL6 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first wide watch/\ YjL7 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first wide watch) ->memory ret a=memory site a.
Proof.
intros D start U P Seeds PlBs RootS Enter Body Tr(env0&pl0&rs0&n0&bo0&arr0&tx0&log0&buf0&Via&TsS&JS&Packet)FeeLinks(Layout& (Sender&SenderCell&SenderAl&SenderOwn) & (Cover&Rec&Vs&RawTop&StTop&HeldTop) & (Tables&Cold&Stor&ScanSeed&Warm&SenderReg&Empty&Dest&Safe) & (Links&Inv&Names&BufG) &Slots&Order) (Sp&NibL&_&DigL)Gap Fit Writers.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&_&_&_& (Sponge&Nib&_&Digit) &_).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_).
assert(tx0=tx)by(pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Q&_);change(FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx))in Q;rewrite TsS in Q;now injection Q).
assert(log0=log)by(pose proof(proj1 Names)as Q;change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Q;rewrite JS in Q;now injection Q).
subst tx0 log0.
assert(Owner:YzZ site tx log).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BsS&_).
destruct Geo as(G1&G2&G3&G4&G5);exact(proj2(FeeLinks bs tx log BsS TsS JS ltac:(lia)ltac:(lia))). }
set(wide:=fun b len=>owns b len \/low_piece pl b len).
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ apply Cover;left;left;right;right;right;right;right;auto. }
pose proof(YjMa(set_locals ls(dec_clock site))bs tx msg fence first owns pl PlBs Area Tables)as Full.
assert(CoverP:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len H;left;exact(Cover b len H)).
set(watch:=fun p:word 64=>p=a).
assert(Fits:forall p,watch p ->p=a/\(exists b len,wide b len/\YC b len p) /\ ~(w2n log<=w2n p<w2n log+YP) /\ (w2n p+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n p) /\w2n p+8<=w2n msg).
{ unfold watch;intros p ->;split;[reflexivity|split].
- exists(n2w 88:word 64),(w2n bs+80-88);split;[left;exact Area|unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Sp;lia].
- pose proof(proj1 Geo);pose proof(proj1 KeyTx);split;[lia|split;[left;lia|lia]]. }
destruct(Writers wide watch CoverP(or_introl Area)Fits)as(Joint&Create&Sources).
destruct(low_children_from_calls pl input ctxt s0 k lower bo arr pl rows n bs c site ls ret(ValWord packet)key msg ptr tx log buf dir floor fence first wide watch D U P Seeds Digit Nib Sponge ltac:(lia)ltac:(destruct Geo as(_&_&G3&_);lia)Links env0 Via Owner(ex_intro _ pl0(ex_intro _ rs0(ex_intro _ n0(ex_intro _ bo0(ex_intro _ arr0(ex_intro _ buf0 Packet))))))Sender SenderCell SenderAl(or_introl SenderOwn)CoverP Digit Nib Sponge ltac:(lia)CoverP(fun p W=>conj(ltac:(unfold watch in W;subst p;lia):w2n pl<=w2n p) (proj2(Fits p W)))RootS Enter Body Tr Layout(conj Names Geo)Full Cold Stor ScanSeed Warm SenderReg Empty Dest Safe Joint Create Sources)as(Pr&Pl&Cl).
assert(Msite:mapped(set_locals ls(dec_clock site)))by exact(path_mapped _ _ _ _ M0 RootS).
assert(Mem:forall a,watch a ->memory ret a=memory site a).
{ pose proof Layout as(LMsg&LIn&LPtr&LKind&_&_&_&_&LBefore).
destruct(Yzc _ ret _(proj1 Msite)Body)as(o&E&PkS&_);injection E as<-.
destruct(Yihi start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first wide watch M0 RootS Enter Body Tr LMsg LIn LPtr LKind PkS CoverP Full LBefore(fun a W=>ltac:(pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia))Pr Pl Cl(Ycc site(set_locals ls(dec_clock site))eq_refl Links))as(_&_&_&_&Keep).
intros p W;exact(Keep p W ltac:(pose proof(proj2(proj2(proj2(proj2(Fits p W)))));lia)). }
exact(Mem a eq_refl).
Qed.
End LowMessage.
Import LowMessage.
Module LowLoop.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem loop_low_words input ctxt s0 k lower b en caller cut bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->QrY.Ydk start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n c+8<=w2n bs ->mapped b ->Yob start b bo arr ->Yl b bo 32=Word rcs -> (forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->reached QG.entry_call start Yaf en ->Ygx b bo arr pl rows n bs c en ->loop_entry start bo arr pl rows n bs c raw stable rcs en ->Yipy start(clock en) -> (exists b0,reached QG.entry_call start YaO b0/\Ya b0(strlit "pl")pl) ->YcO en bs ->YiB en(Yc2(Yic en)) -> (forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc -> (exists e,YC0 start sc e(lower+1)) /\ (YdS start en bs arr ->YdS start sc bs arr/\YIl start sc(lower+1)bs) /\ Y2M sc/\Yiq0 start en sc bo arr pl rows n bs c/\YHo sc) -> (forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc ->Y04 start en sc pl bs) ->reached Yaf en Yd4 caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->YdS start caller bs arr -> (forall site ls ret packet env fee key tx log buf dir floor msg ptr fence first rdata rn rcap sdata sn scap,let owns:=YUq bs pl rows n bo arr tx log buf fence first env key(Yh6 raw rdata rcap stable sdata scap)in reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->3<=rcap ->3<=scap ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns(fee_kept env fee) ->YjM2 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first/\ YjLs ret bs arr tx msg(Yh6 raw rdata rcap stable sdata scap)) ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord c) ->forall a,QrY.Ydk start a ->w2n pl<=w2n a ->w2n a<=w2n c+16 ->w2n c+40<=w2n bs -> (forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc ->memory sc a=memory en a) ->memory caller a=memory en a.
Proof.
intros D start U P Seeds LowPl PlBs CodeBo Bo Low Mb Seed Rcs RawEnd StEnd At Guard Entry Hist Payload Link Seed0 Routes Before Msg Run Cut Cache Rest WsEn a Spot Above Upto RoomC Kept.
pose proof LowPl as(Sponge&Nib&_&Digit).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
assert(Tc:lower<=clock caller)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yiq1 start en caller lower M At Msg Tc)as(site&ls&ret&val&Hit&Ts&Enter&Body&Tr&Eq).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
assert(Child:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Site|eapply bound_run;exact Enter]).
destruct(Yzc _ ret val(YJ _ _(proj1 M)_ _ Child)Body)as(packet& -> &_).
destruct(Routes site Hit Ts)as((e&Admit) &Pack&Reserve&Fee&FeeLinks).
destruct Entry as(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Ready).
destruct(Pack(proj1 Ready))as(_&Packet).
assert(Ten:lower<=clock en)by(pose proof(Yay _ _ _ _ Hit);lia).
destruct(YjLx input ctxt s0 k lower en D U P At Ten Hist)as(env&fee&FeeCell&Names&Credit).
destruct(YTb _ _ start en lower ProofBatch0128.QcXQ.transaction_output_observer M B U P At Ten)as(bo' &out0&BoEn&Out&_&Under).
pose proof(proj1(proj2 Guard))as Inv.
assert(OutPl:exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yaf en)by(destruct Payload as(b0&Rb0&Pl0);exact(YjMC input ctxt s0 k lower en b0 pl D U P Rb0 Pl0 At Ten)).
pose proof Inv as((oh&sk&block&ref&_&_&_&BoArr& (Ob&_) &_) &Cats).
rewrite Ob in BoEn;injection BoEn as<-.
pose proof(proj2(proj2(proj2 Fee)))as FeeWord.
assert(FeeSite:Yl site env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
assert(RawLo:w2n rcs<=w2n raw)by(destruct Seed as(pub&count&txs&rcs' &Pub&Count&_);pose proof(RawEnd pub count Pub Count);lia).
destruct(YjLy input ctxt s0 k lower b en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs D U P LowPl CodeBo Bo Low Mb Seed Rcs RawLo StEnd At Guard RCap SCap Ready Hit ltac:(destruct Packet as(e0& ? & ? & ? & ? & ? & ? & ? & ? &Route&_);exists e0;exact Route)Reserve Fee FeeLinks Enter Body Tr(Names _ _ Hit)FeeSite)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(Rest site ls ret packet env fee key tx log buf dir floor msg ptr fence first rdata rn rcap sdata sn scap Hit Enter Body Tr Eq RCap SCap Ready Facts)as(Writers&CacheR).
pose proof Ready as(_&hp&_&Vat&_).
pose proof(proj1(proj2 Vat))as CatEn.
assert(SiteAt:message_site start site lower msg).
{ split;[exact Site|split;[exact Ts|exists ls;split;[exact Enter|exact(proj1(proj1 Facts))]]]. }
refine(eq_trans _(Kept site Hit Ts)).
rewrite Eq;change(memory ret a=memory site a).
assert(Clear:forall world q,Yaz site world q ->forall c0 k0,YV q c0 k0 ->YU a 24 c0 k0).
{ intros world q LvS.
assert(U1:YB QG.entry_call start(lower+1))by(intros p s f args body loc sh A B0 C E T;exact(U p s f args body loc sh A B0 C E ltac:(lia))).
assert(P1:YA QG.entry_call start(lower+1))by(intros tag s sc fr A T;exact(P tag s sc fr A ltac:(lia))).
pose proof(YjMA input ctxt s0 k(lower+1)en site e bo arr pl rows n bs c D U1 P1 At Hit Admit CatEn(proj1 Ready)Link world q LvS)as Lv.
refine(live_low_clear start en bs arr world q a 24(proj1 Ready)Lv _).
pose proof Lv as(h&_&_&_&_& (Wn&_));rewrite WsEn in Wn;injection Wn as<-;lia. }
pose proof(proj1 Spot)as SpA;change(w2n YG)with 2701132496 in SpA.
refine(message_low_word input ctxt s0 k lower site ls ret packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first _ _ a D U P Seeds PlBs Site Enter Body Tr Packet FeeLinks Facts Spot Above ltac:(lia)_).
pose proof Facts as(_&_&_&_&_&_& (_& (L1&L2&L3&L4&_) &_)).
intros wide watch Cover Area Fits.
refine(YjM3 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first wide watch Writers SiteAt Cover _ _).
- intros p W;destruct(Fits p W)as(-> &Span&Rest0).
exists a,24;split;[|unfold YC;lia].
split;[split;[lia|right;split;[exact Spot|lia]]|].
split;[exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|change(w2n(n2w 88:word 64))with 88;lia]|].
intros world q LvS c0 k0 Sg;exact(Clear world q LvS c0 k0 Sg).
- intros p W;destruct(Fits p W)as(-> &Span&Rest0).
split;[exact Span|split;[unfold YjM0;split;[left;exact Above|split;[left;lia|destruct Rest0 as(Nj&Kb&_);split;[exact Nj|split;[exact Kb|lia]]]]|]].
intros world q LvS c0 k0 Sg;pose proof(Clear world q LvS c0 k0 Sg)as Q;unfold YU in*;lia.
Qed.
End LowLoop.
Import LowLoop.
Module LowPayment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ydk:=QrY.Ydk.
Definition payment_low_words(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,Yk0 start bo pl bs cell ->forall first rcs,reached QG.entry_call start YaO first ->YbT first bo arr pl rows n bs cell ->Yob start first bo arr ->Yl first bo 32=Word rcs ->YhnZ first bs pl rows n bo arr cell ->YjIv start first bo ->reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path YnP YcQ site Yaf en ->reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yaf en Yd4 caller ->evaluate(Yd4,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yd4 caller Yba u ->evaluate(Yba,u)=(None,mark) ->lower<=clock mark -> (exists cut,evaluate(Yb4,caller)=(None,cut) /\Yj cut=Yj u/\clock cut=clock u) ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell) ->w2n cell+40<=w2n bs ->forall a,Ydk start a ->w2n pl<=w2n a ->w2n a<=w2n cell+16 ->memory caller a=memory en a.
Theorem payment_low_from_loop input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yhg start lower ->Yfx start(lower+1) ->Y9K start lower ->payment_low_words start lower.
Proof.
intros D start lower U P Seeds Prior Returns Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix WsEn RoomC a Spot Above Upto.
destruct(Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Scan&Loop).
destruct(YjIw start first bs pl rows n bo arr cell rcs Vectors Ntx Cell)as(raw&stable&Raw&St&RawEnd&StEnd).
destruct(Loop raw stable Raw St)as(V&Writes).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
pose proof(evaluate_clock _ _ _ _ Body)as Tbody.
change(clock mid<=clock site-1)in Tbody.
destruct(payment_history input ctxt s0 k low site first en bo arr pl rows n bs cell D U P Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia)Rb Cat Root ltac:(lia)State)as(Hist&Guard).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YUy input ctxt s0 k low first en bo arr pl rows n bs cell D U P Seeds Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc ->forall a,Ydk start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D U P Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(lia)Order ltac:(lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D U P CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
assert(BeforeAll:forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc ->Y04 start en sc pl bs).
{ intros sc At Ts b1 key1 p1 _ _ _ Sp1 _ Up1;exact(KeptAll sc At Ts p1 Sp1 Up1). }
destruct Prefix as(cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(YjLp input ctxt s0 k lower en caller cut u bs pl rows n bo arr D M(Yac _ _ _ D)Root Visit Reach U P Run ltac:(lia)Frame Scan)as Paid.
pose proof(YjMh start en caller u bs pl rows n bo arr cell M(Yac _ _ _ D)Root State Sel Paid)as Cache.
exact(loop_low_words input ctxt s0 k lower first en caller cut bo arr pl rows n bs cell raw stable rcs D U P Seeds PlSpot PlBs KeyBound Order CellEnd(path_mapped _ _ _ _ M Rb)Seed Cell RawEnd StEnd Root Guard V Hist(ex_intro _ b0(conj R0 Pl0))Link Reads Sites BeforeAll Visit Run ltac:(lia)Cache Writes WsEn a Spot Above Upto RoomC(fun sc At Ts=>KeptAll sc At Ts a Spot ltac:(lia))).
Qed.
End LowPayment.
Import LowPayment.
Module LowMerge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition merge_low_words(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,YHJ start bo arr pl rows n bs cell ->reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path YnP YcQ site Yaf en ->reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yaf en Yd4 caller ->evaluate(Yd4,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yd4 caller Yba u ->evaluate(Yba,u)=(None,mark) ->lower<=clock mark -> (exists cut,evaluate(Yb4,caller)=(None,cut) /\Yj cut=Yj u/\clock cut=clock u) ->low_kept start cell en mark.
Theorem low_words_from_merge(start:S)lower:mapped start ->merge_low_words start lower ->transaction_low_words start lower.
Proof.
intros M Steps bo arr pl rows n bs cell en fin rv Places R Tx Cut C a Spot Upto.
pose proof(proj1 Places)as(b&_&_&_&_&_&_&_&Key&Bound).
destruct(Yhd _ _ _ _ ProofBatch0139.QU8.receipt_invoke_path _ _ _ _ _(reached_root Yaf en)Tx)as(site&exit0&Trail&Seen&_&Return).
destruct(Ykr _ _ _ _ _ Trail _ _ Return)as(final&E&Eq).
rewrite Tx in E;injection E as<-.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Return)as(vs&pc&ls&rt&val&mid&z&Args&Look&Before&Body&After&End&Frame&_).
assert(Tz:lower<=clock z)by(pose proof(Ya8 _ _ _ _ _ _ _ _ After Tx End);lia).
pose proof(evaluate_clock _ _ _ _ End)as Tmid.
change(clock z<=clock mid)in Tmid.
pose proof(evaluate_clock _ _ _ _ Body)as Tsite;change(clock mid<=clock site-1)in Tsite.
assert(Tick:clock site<>0).
{ intro Zero;unfold YcQ in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return.
rewrite Args,Look,Zero in Return;discriminate Return. }
pose proof Look as L;unfold lookup_code in L.
rewrite(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R Seen)),ProofBatch0139.QU8.wrapper_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
assert(Enter:QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One)by(exists vs;exact(conj Args(conj Look Tick))).
set(caller:=set_var(strlit "out")val(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R After))as Mc.
assert(Mz:mapped z)by exact(YI _ _ _ _ End Mc).
refine(eq_trans(f_equal(fun u:S=>memory u a)(eq_trans Eq Frame))_);cbn beta;change(memory z a=memory en a).
pose proof End as Full;rewrite message_settlement_site in Full.
destruct(Yhd _ _ _ _ Yatu _ _ _ _ _(reached_root _ caller)Full)as(u&last&Way&At&_&Suffix).
destruct(Ykr _ _ _ _ _ Way _ _ Suffix)as(done&E2&F2);rewrite Full in E2;injection E2 as<-.
destruct(YaE merge_call YDh u last rv eq_refl Suffix)as(mark&Call&Tail).
assert(Here:reached Yd4 caller Yba u)by(rewrite message_settlement_site;eapply reached_child;[exact At|apply seq_left_run]).
change(evaluate(Yba,u)=(None,mark))in Call.
pose proof(YaP _ _ _ _ Here)as Exit;rewrite End,Call in Exit;cbn[snd]in Exit.
pose proof(YI _ _ _ _ Call(path_mapped _ _ _ _ Mc Here))as Mm.
refine(eq_trans(f_equal(fun u:S=>memory u a)F2)_);cbn beta;change(memory last a=memory en a).
refine(eq_trans(YeiB mark last _(Yja a(memory mark a))(proj1 Mm)Tail eq_refl)_).
enough(Step:low_kept start cell en mark)by exact(Step a Spot Upto).
refine(Steps bo arr pl rows n bs cell en fin rv Places R Tx Cut C site ls mid val caller z Trail Seen Enter Body ltac:(lia)eq_refl After End Tz u mark Here Call ltac:(lia)_).
destruct(YAD _ _ _ _ _ Way)as(cut&Prefix&Same).
destruct(YAb _ _ _ _ _ Way)as(other&Other&Time).
rewrite Prefix in Other;injection Other as<-.
exists cut;exact(conj Prefix(conj Same Time)).
Qed.
End LowMerge.
Import LowMerge.
Module LowTransaction.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transaction_low_from_payment input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YjIx start lower ->payment_low_words start lower -> (forall b cell bs en,reached QG.entry_call start Yaf en ->lower<=clock en ->reached QG.entry_call start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n cell+128<=w2n bs/\Yk4K start(w2n cell+40)) -> (forall b pl en,reached QG.entry_call start Yaf en ->lower<=clock en ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Yk4E start pl) ->transaction_low_words start lower.
Proof.
intros D start U P Work Paid Room PayAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(low_words_from_merge start lower M _).
intros bo arr pl rows n bs cell en fin rv(Places&first&Rb&Cat)Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(YMu input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Scan&Count&After&Init&Layout).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as((PlSpot&WsEn) &KeyBound&Sk).
pose proof Places as(_&_&_&_&_&_&_&_&_&Order).
pose proof State as(((((_&_&PlBs&_) & (idx&hh&key&j&bs0&tab&_&_&_&_&_&_&_&Gap& (Bo&_) &_) &_) &_) &_) &_).
pose proof(low_spot_up start pl bo PlSpot ltac:(lia))as BoSpot.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Above:forall hp,Yn site hp ->w2n arr<=w2n hp).
{ destruct(YjAe start en bo arr pl rows n bs cell M(Yac _ _ _ D)Root State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private& (_&_&_& (top&Pt&_&Max&_) &_) &_).
destruct State as((((_&_& (h&l&buf' &items&index&H&_&_&_&Low&High&_) &_) &_) &_) &_).
unfold Yn in H,Pt;rewrite Pt in H;injection H as<-.
exact(YjAa en site arr top C Seen Pt ltac:(lia)Max). }
pose proof(eq_trans(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)Visit))Bo)as Bc.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Entry]).
destruct(Yzc _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(out& -> &Ptr&_).
destruct Prefix as(cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(YjIk input ctxt s0 k lower caller cut D M(Yac _ _ _ D)Cont U P Run ltac:(lia)en bs pl rows n bo arr cell u Root State Sel Scan)as Steps.
assert(Exits:YjHG start caller lower bs pl rows n bo arr).
{ intros body K x y ret R E T. pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjHQ input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E T(YjHT start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R(Steps body K x R))).
intros ->;exact(YjIt start caller x(proj1 M)Cont R). }
assert(Leaves:forall tx outer src,YjII caller tx outer src).
{ intros tx0 outer src body K x y ret R E.
pose proof(YaP _ _ _ _ R)as Cost;rewrite Run,E in Cost;cbn[snd]in Cost.
pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjI8 input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E ltac:(lia) (YjHT start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R(Steps body K x R))tx0 outer src).
intros ->;exact(YjIt start caller x(proj1 M)Cont R). }
assert(Scratch:Yb6 caller Yc1 Yc0 YG).
{ rewrite Name;exact(proj2(YdUJ start _ mid out M(Yac _ _ _ D)Msg Body)). }
pose proof(proj1 PlSpot)as Front.
destruct(YjIj start en caller u bo arr pl rows n bs cell M(Yac _ _ _ D)Root State(reached_trans _ _ _ _ _ _ Visit Reach)Order KeyBound Reach ltac:(lia)Scratch(path_mapped _ _ _ _ M Cont)cut Run Frame Leaves(YjHw input ctxt s0 k lower caller cut D M(Yac _ _ _ D)Cont U P Run ltac:(lia)u Frame bs pl rows n bo arr)Sel Scan)as(Sites&Link).
pose proof(Paid bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid _ caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark(ex_intro _ cut(conj Run(conj Frame Clock)))WsEn)as Low.
pose proof(YjHH start caller cut lower bs pl rows n bo arr(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Visit))Run ltac:(lia)Exits)as Accounts.
subst caller.
pose proof(YjHD start first site mid cut u ls out lower bo arr pl rows n bs rcs M(Yac _ _ _ D)U P RSite Entry Body Time(reached_trans _ _ _ _ _ _ Root Visit)Run Frame Bc BoSpot Order(Above out Ptr)Seed Cell Init Layout Accounts)as Keep.
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
set(caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)mid))in*.
pose proof State as(((CatS&CacheS&_) &_) &_).
assert(BeforeU:YdS start u bs arr).
{ destruct(YJX start u(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init0&To).
exact(YjIo start en o u u bs pl rows n bo arr M Root Route(ex_intro _ cell CatS)CacheS(YjIg start en o u u bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init0 Route Sel Sites)). }
assert(RoomC:w2n cell+128<=w2n bs).
{ pose proof Places as(b1&Rb1&_&Wb1&Bb1&_).
destruct(Room b1 cell bs en Root ltac:(lia)Rb1 Wb1 Bb1)as(Q&_);exact Q. }
intros a(Spot&Origin)Upto.
assert(AboveA:w2n pl<=w2n a).
{ pose proof Places as(b1&Rb1&Pl1&_).
exact(Origin pl(PayAt b1 pl en Root ltac:(lia)Rb1 Pl1)). }
refine(eq_trans _(Low ltac:(lia)a Spot AboveA Upto)).
refine(eq_trans _(Keep a Spot(or_introl _)));[|lia].
refine(QdE2.TopOutSites.top_out_scan_low(w2n cell+40)input ctxt s0 k en u mark bs pl rows n bo arr lower D M(Yac _ _ _ D)U P Root Route Inc Tmark(proj1(proj2 PlSpot))Front PlBs _ KeyBound Order ltac:(lia) (ex_intro _ cell CatS)_ ltac:(lia)_ BeforeU a(proj1 Spot) (proj1(proj2 Spot))ltac:(lia)).
- pose proof Places as(_&_&_&_&_&_&_&_&K0&_);exact K0.
- intros o Init0 To world Key Workspaces b final Build FrameB RunB hp item Ptr0 WC SeedB.
exact(YjIg start en o u b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init0 Route Sel(YjIf en u b bs pl rows n bo arr FrameB Sites)).
- intros w Ww;rewrite WsEn in Ww;injection Ww as<-;lia.
Qed.
End LowTransaction.
Import LowTransaction.
Import QeJ Qai1 Qay Qk7 Qbs QaC QaH QaV Qai.
Import QN QT QJ Qaf QaM Qag Qc7 QbV Qbv Qd8 QU ProtectedGlobal Qby.
Import Qa7 Qbg QG QaA Qak QQ QY QaW Qdm Qgy QaX Qa5 Qae Qac Qah QaT Qaw QZ Qan QeV Qhf QaJ QaD QiM Qiq QeE QbY QiI Qcb Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw QaE QbO Qa8 Qat QbL QpL QsJ QAz QcX Qfv QfG Qao.
Import QjP Qem QbZ Qdc QaP QavS Qcc Qas Qfn Qt8 Qazj Qazk.
Import SiteTracker QanY.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRH QaRJ QaRc QaRh QaYH Qabt.
Import QeA QvB Qcr QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QQw Qcc QaE QeJ Qat QcA QcD.
Import Qag.
Import QaT.
Import QsJ QAz.
Import QbL QaX.
Import Qc4 QcX QpL Qj9 QaJ QNp QY2 Qb0x Qaw Qas QjP QZ Qan QaM QfG Qaf Qfv Qau Qay QU QaV Qbs QhS QcYL QcYM QaC QT Qah QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import pan_commonProps.
Import Qfn QY7 QcoS QNp QdB Qln Qk7 QdG QbO.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Qcy Q77 QtQ QcA QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq QaC Q8M Qcb Qas Qcc QeJ Qou Q0Q Qlr Qha QiW QcO QjB Qjx QcB Qfv QbV Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd QMD Q7m QfY QcWu Qat Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QlL QoI QnY QhQ Qig QcZC Qsg QcD QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QaE Qay Qby QcX.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qa5 Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 Qf4 QSV Qak QvO Qzk QaR QfR Qa3.
Import QeA.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qan Qcr Qah Qaw QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qaf QIS QaW QJk QG QdW Qb8 Qbg QaH QT QU QaA Qao QN QQ QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai QaV Qem QRI Qwf.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import QbV Qbv Qai Qoz QTO Qhl Qhx Qj7 Qdm QBa Qah Qaw Qfv QTP Qgb QbL QpL Qrl Qg7 Qa8 Qat Qeg.
Import QcZF Qan QbsZ.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qay Qiv QaT Qko Qdu QpN QRU Qzt QaE Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaH QJ Qaf Qa4 QaR Qab QaD QaA Qak QU QaC.
Import Qao FrameIterationWork.
Import QY Qex Qag Qcu QjJ QcB Qbs Qae QaV Q7R Q2I QQ2 QcF Q6I Qac.
Import Q91 QbRD Q8e Q92.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import QbV Qc7 QKY Qhx QgF Qcb QaJ Qd8 Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qc4 Qfw Qay Qfn QKF QcX Qbg QEU QdB QDH QGh Qj9 QLw QaM Qdm Qgy Qa5 QeV Qhf QiM Qiq QeE QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW QbO Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU QeA Qgb QvB QBW QzD QBy QBX QCD QNF QNT Qdc QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QvC QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qcr Qan Qv8 QDD Qbv QL7 Qby QaE QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QaC Qcy Qez Qa7 QDN Qat.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 QaD Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 QaW.
Import Qeg.
Import Qaw.
Import Q7S Qae QaV QbRZ Qac Qah Qag QU.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW QaA Qab Qex QaX QT Qo3 Qaf QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG QkT.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qaf Qnw Qak QaA QpO QgU QaJ Qay QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qnd Qkj QZ Qab Qac Qgk Qfs Ql8 Qae Qan Qgx Qa3 Qpe Qbq QaR QjW Qbg Qa7 QaD QaW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QnM Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qch7.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import QaC FrameIterationWork Qa4 QaR QqQ QhQ Qpr QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QMD QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY Qjx QcB Q6j QgF Q8f.
Import QRq QJb Qc3d QHL Qp9 Qt9 QcHv Qpk QXx Qay QcHy QcI2 Qk7 Q7v Q2P Qc3c QkT Qiz QzG Q6g QUT QcpU QcpV.
Import QbV Qfy QZK QCN QMw QWU Qeg Qj9 QcX QZL QZh QVa QaM Qc7 Qbv Qd8 ProtectedGlobal Qgy QaX Qa5 Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qag Qby QaW Qah Qaw Qan QaD.
Import QYL QZl QvC.
Import QZB.
Import QOZ QZP QZ5 Qcc QUG Qvs Qak QU Qac QQ QN QT Qaf QJ QaJ QaV QeV QeB QdB Qab QaA Qdm QdG Qlu QaP QEL Qau Qat Qit QaE QZ Qcb Qas QG QY QpM Qae Qai QaT Qa7 QbO QDz Qum Qbg Qt8 QPS QXt QcA QlL Qcy QZ2 QVi Qg2 QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i QeJ QcD Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QfQ QK4 Qcpb QXe QPX Qcq4 Qtu QrT Q9k Q6Q Q9z Qic QSO QR3 QwO QeW QdW QHn QoW Qc4 QbY Qrg Qmf QeE QTs.
Import QQG Qcq9 QaE QwX Qiz Qcq5 Qcq6.
Import Qc4 QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QF0 Q6Q QcvH QdDc QdDd QdDe QdDo.
Import Qcpi QsN Qci2 Qcv5 Q2P QfQ Qcpb QPX Qcq4 QcqR.
Import Qcc QcvI QK4 Qg2 QZ QU Qa8 QaT Qau Qae QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy QbV Qat Qan ProtectedGlobal Qag.
Import Qc3b Qc3O.
Import SiteTracker Q9z QrT QXe Qrg.
Import QUJ QSY QzX Qtu QTs Qk7 QdDt QdDY QTr Qab Qcsi Qcsc Qcv6 Qcv7 QrY Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 Qdsx QdE2 QdDu.
Module LowTransactionHold.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma transaction_after_beacon(start b en:S)lower:mapped start ->reached root start YaO b ->reached root start Yaf en ->lower<=clock en ->beacon_entered b lower.
Proof.
intros M Rb0 Ren Time.
destruct(YIM start en M Ren)as(init0&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Ti.
destruct(YLq start init0 M Seen)as(b1&At&Path).
pose proof(Yfo start b b1(proj1 M)Rb0 At)as<-.
pose proof(path_mapped _ _ _ _ M At)as Mb.
pose proof(YtA _ _ _ _ _ b init0 systems_loop_route(proj1 system_effects_checked) (proj1 Mb)Path)as Way.
change(caller_path YlB(Seq Yet YfC)init0(Seq YjV Yon)b)in Way.
destruct(YwL YlB _ init0 b YjV Yon eq_refl Way)as(ret&Run&Next).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Next))as Tr.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&_&Eq).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(rewrite Eq in Tr;change(clock init0<=clock mid)in Tr;lia).
pose proof(evaluate_clock _ _ _ _ Body)as Tick.
exists(set_locals ls(dec_clock b));split;[|exact(N.le_trans _ _ _ Tm Tick)].
assert(Rc:reached YaO b YjV b)by(change YaO with(Seq YjV Yon);eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite(proj2 beacon_call_shape)in Rc;eapply reached_child;[exact Rc|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look(YkA _ _ _ _ Run))).
Qed.
  Theorem transaction_low_words_hold input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YB root start lower ->YA root start lower ->YbR start lower ->Yhg start lower ->Yfx start(lower+1) ->Y9K start lower ->transaction_low_words start lower.
Proof.
intros D start lower U P Seeds Prior Returns Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(transaction_low_from_payment input ctxt s0 k lower D U P(YjN3 input ctxt s0 k low D U P Seeds Prior Returns Work) (payment_low_from_loop input ctxt s0 k low D U P Seeds Prior Returns Work)_ _).
- intros b cell bs en Ren Ten Rb Ws Bs.
destruct(transaction_after_beacon start b en lower M Rb Ren Ten)as(sys&Rs&Time).
destruct(Yk4M input ctxt s0 k b sys lower D U P Rb Rs Time)as(w&bs1&lo&hi&Ws1&Bs1&Room&_).
rewrite Ws in Ws1;injection Ws1 as<-;rewrite Bs in Bs1;injection Bs1 as<-.
split;[exact Room|].
intros b1 w1 Rb1 Ww;pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
rewrite Ws in Ww;injection Ww as<-;lia.
- intros b pl en Ren Ten Rb Pl.
destruct(transaction_after_beacon start b en lower M Rb Ren Ten)as(sys&Rs&Time).
destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b lower pl D U P Rb ltac:(pose proof(Yay _ _ _ _ Rs);lia)Pl)as(ws&_&_&Org);exact Org.
Qed.
End LowTransactionHold.
End Qdt1.
Module Qdt2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qde QJ QaM Qdc Qdo6 QWs Qak QbY Qaz Qap QG Qdo9 Qaf QQ QY QU.
Local Opaque evaluate Yi.
Import QdoC.
Import Parameters.
Import QdoD QdoE QdoF QVe QaV Qai.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition live_inputs:=forall st entry z ret bo a b settled pay last out gas left bank fee delta floor,reached QG.entry_call start YdI st ->reached YdI st Yaf entry ->evaluate(Yaf,entry)=(Some(panSem.Return ret),z) ->2<=clock z ->counters entry bo a b ->w2n a<=limit ->w2n b<=limit ->reached Yaf entry(Yadp charge_tail)pay ->evaluate(Yadp charge_tail,pay)=(Some(panSem.Return ret),last) ->reached Yaf entry Yao9 settled ->Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->Yl settled out 0=panSem.Word left ->Yl settled out 56=panSem.Word bank ->Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->Ya pay(strlit "out")out ->Yl pay out 72=panSem.Word delta ->eval pay(RField 1(loc "intrinsic"))=Some(ValWord fee) ->eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->exists intrinsic regular,counters pay bo a b/\YlaW limit a b gas/\ w2n intrinsic<=w2n gas/\w2n regular<=w2n intrinsic/\w2n regular<=16777216/\ w2n floor<=YlaV gas/\on_return gas left bank intrinsic regular fee delta/\ debit st(w2n(Yadu gas intrinsic regular)-w2n left).
Definition YljV:=forall entry z ret pay last v fin bo a b,reached QG.entry_call start Yaf entry ->evaluate(Yaf,entry)=(Some(panSem.Return ret),z) ->2<=clock z ->reached Yaf entry(Yadp charge_tail)pay ->evaluate(Yadp charge_tail,pay)=(Some(panSem.Return ret),last) ->reached(Yadp charge_tail)pay charge_tail v ->evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->counters v bo a b ->counters z bo a b.
Theorem live_iteration:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->limit<=200000000 ->YljV ->live_inputs ->forall s t fuel,funded limit s fuel ->reached QG.entry_call start YdI(dec_clock s) ->evaluate(YdI,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ funded limit t(fuel-used).
Proof.
intros M Base Prior Saved Cap Post Inputs s t fuel(bo&a&b&Old&La&Lb&R)Row E Time.
destruct(YaB YE YdI(dec_clock s))as(k&W).
destruct(Ylal _ _ _ _ _ M Base Prior Saved Row(N.le_0_l _)E W)as(entry&z&ret&Hit&Run&Keep&EndMem).
pose proof(YaP _ _ _ _ Hit)as Tz;rewrite E,Run in Tz;change(clock t<=clock z)in Tz.
assert(Live:2<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Row Hit)as At.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ylaj _ _ _ Run)as(settled&pay&last&out&gas&left&bank&fee&delta&Rset&G&O&L&B&P&Gross&Op&Delta&Fee&State&Body).
pose proof(YJ _ _ C _ _ P)as Cp.
destruct(YaoB _ _ _ Cp Body)as(sg&floor&_&Floor).
destruct(Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row Hit Run Live(proj2(Keep bo a b)Old)La Lb P Body Rset G O L B Gross Op Delta Fee Floor)as(intrinsic&regular&Pair&Room&Paid&Part&Reg&Min&Bank&D).
destruct(Ylac _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap Room Paid Part Reg Min(Ylak _ _ _ _ _ _ _ Bank)Cp Pair Gross State Floor Body)as(v&fin&x&y&Next&End&After&Small&X&Y&Sum).
exists(w2n(Yadu gas intrinsic regular)-w2n left);split;[exact Small|split;[lia|split;[exact D|]]].
exists bo,x,y;split;[|split;[exact X|split;[exact Y|lia]]].
unfold counters,Yl;rewrite(f_equal fst EndMem:memory t=memory z),(f_equal snd EndMem:globals t=globals z).
exact(Post _ _ _ _ _ _ _ _ _ _ At Run Live P Body Next End After).
Qed.
End LocalCharge.
End Qdt2.
Module Qdt3.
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
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBF Q4l QahK QVH QWR Q4A Q2U QSX QXN QVh QEP QGy QwE QQR Qqs Qd76 QcH0 Qcm0 QaY3 Q2B Q3i QXc QY1 Q3u QTy Q3Q QVJ Q4Z Q3J QTc QhQ Qmq Qpf QJ5 Q3D QuD QYS QIg QCd QcrY Qcsj QcrV Q0s ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqo Qcqq Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QaeY QcXS ReceiptHistoryRelocationStep Qcqn Q8t Qcqj Qcqp QcrX Qav4 Qb7l QbZt Qt8 Qq7 Qxb Q1f QzX QSO Qcmm Qcin Qms QcnO QL1 Qfy QAN QFr QEm QHm Q6D Qcs3 QcO Qd1B Qtf Qd0p Qd0m Q1b QIS QxV QVe QJk QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb14 Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QbCU QbCY QbCX QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QdB QqP Qb2s Qadp Qgb QvB QdL QfR QU2 QDC QRI QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT Qfw Qoa QLu QIL Q0h QaR QLT QCI Qmk MessageFields QG5 QbZ QSV Qbq Qg7 QSK QfG QaCn Qhf QhS QkC QaMl QWM Qaqw Q7L QaT QsC QDU QbIU Qhx QpN ProtectedGlobal Qau Qa8 QlD Qgv QcB QHR Qas QcDL QaX Qo3 Qrl Qit Qao FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QuY Qj4 Qow Qa6 QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qdu Qko QbL QDL Q6N Qe7 QiP Qc7 QaM Qak Qbs QTe QxB QeL QcF Qi7 QbM QbY Qqm SiteTracker Qab QaMt Qa4 QaH Qex Qa3 QT QN QJ QgV QmJ QdEr QdEp Qtu.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QdFf.
Local Example low_index_path:prefix_target(encoder_mark false)[strlit "index"]Yaf=Some YxT.
Proof. vm_compute;reflexivity. Qed.
End Qdt3.
Module Qdt4.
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
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBF Q4l QahK QVH QWR Q4A Q2U QSX QXN QVh QEP QGy QwE QQR Qqs Qd76 QcH0 Qcm0 QaY3 Q2B Q3i QXc QY1 Q3u QTy Q3Q QVJ Q4Z Q3J QTc QhQ Qmq Qpf QJ5 Q3D QuD QYS QIg QCd QcrY Qcsj QcrV Q0s ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqo Qcqq Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QaeY QcXS ReceiptHistoryRelocationStep Qcqn Q8t Qcqj Qcqp QcrX Qav4 Qb7l QbZt Qt8 Qq7 Qxb Q1f QzX QSO Qcmm Qcin Qms QcnO QL1 Qfy QAN QFr QEm QHm Q6D Qcs3 QcO Qd1B Qtf Qd0p Qd0m Q1b QIS QxV QVe QJk QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb14 Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QbCU QbCY QbCX QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QdB QqP Qb2s Qadp Qgb QvB QdL QfR QU2 QDC QRI QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT Qfw Qoa QLu QIL Q0h QaR QLT QCI Qmk MessageFields QG5 QbZ QSV Qbq Qg7 QSK QfG QaCn Qhf QhS QkC QaMl QWM Qaqw Q7L QaT QsC QDU QbIU Qhx QpN ProtectedGlobal Qau Qa8 QlD Qgv QcB QHR Qas QcDL QaX Qo3 Qrl Qit Qao FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QuY Qj4 Qow Qa6 QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qdu Qko QbL QDL Q6N Qe7 QiP Qc7 QaM Qak Qbs QTe QxB QeL QcF Qi7 QbM QbY Qqm SiteTracker Qab QaMt Qa4 QaH Qex Qa3 QT QN QJ QgV QmJ QdEr QdEp Qtu.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QdFf.
Local Example low_index_path:prefix_target(encoder_mark false)[strlit "index"]Yaf=Some YxT.
Proof. vm_compute;reflexivity. Qed.
End Qdt4.
Module Qdt5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End LocalCharge.
End Qdt5.
Module Qdt6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N).
Variable debit:state 64 F ->N ->Prop.
End LocalCharge.
End Qdt6.
Module Qdt7.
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
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBF Q4l QahK QVH QWR Q4A Q2U QSX QXN QVh QEP QGy QwE QQR Qqs Qd76 QcH0 Qcm0 QaY3 Q2B Q3i QXc QY1 Q3u QTy Q3Q QVJ Q4Z Q3J QTc QhQ Qmq Qpf QJ5 Q3D QuD QYS QIg QCd QcrY Qcsj QcrV Q0s ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqo Qcqq Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QaeY QcXS ReceiptHistoryRelocationStep Qcqn Q8t Qcqj Qcqp QcrX Qav4 Qb7l QbZt Qt8 Qq7 Qxb Q1f QzX QSO Qcmm Qcin Qms QcnO QL1 Qfy QAN QFr QEm QHm Q6D Qcs3 QcO Qd1B Qtf Qd0p Qd0m QIS QVe QJk QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb14 Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QbCU QbCY QbCX QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QdB QqP Qb2s Qadp Qgb QvB QdL QfR QU2 QDC QRI QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT Qfw Qoa QLu QIL Q0h QaR QLT QCI Qmk MessageFields QG5 QbZ QSV Qbq Qg7 QSK QfG QaCn Qhf QhS QkC QaMl QWM Qaqw Q7L QaT QsC QDU QbIU Qhx QpN ProtectedGlobal Qau Qa8 QlD Qgv QcB QHR Qas QcDL QaX Qo3 Qrl Qit Qao FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QuY Qj4 Qow Qa6 QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qdu Qko QbL QDL Q6N Qe7 QiP Qc7 QaM Qbs QTe QxB QeL QcF Qi7 QbM QbY Qqm SiteTracker Qab QaMt Qa4 QaH Qex Qa3 QT QN QJ QgV QmJ QdEr QdEp Qtu.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  End Qdt7.
Module Qdt8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import ProtectedGlobal.
Import SourceSemantics.
Local Opaque guestAst.
Section Reads.
Context {F:Type} (start:state 64 F) (limit:N).
End Reads.
End Qdt8.
Module Qdt9.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qav QT QWD.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_suffix_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_suffix_spine b|Dec _ _ _ b=>checked_suffix_spine b|DecCall _ _ f _ b=>allowed f&&checked_suffix_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
End Spine.
Import words.
Import string.
Import QbY Qab.
Open Scope N_scope.
End Qdt9.
Module QdtA.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qav QT QWD.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint gas_spine(p:prog 64):bool:=if mark p then match p with Dec _ _ _ b=>excludes_site mark allowed b|DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&gas_spine b|Dec _ _ _ b=>gas_spine b|DecCall _ _ f _ b=>allowed f&&gas_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
End Spine.
Import words.
Import string.
Import QbY Qak Qab.
Open Scope N_scope.
Import Qa3D Qdt9 Qb33.
Definition YljW(p:prog 64):=match p with|Dec k _ _(DecCall n _ _ _ _)=>bool_decide(k=strlit "gas") &&bool_decide(n=strlit "egf")|_=>false end.
Definition YljX:=Dec(strlit "gas")One Yadm after_gas.
End QdtA.
Module QdtB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QN QJ QaT Qau Qas Qab QaP.
Import panLang.
Import QT.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QHm Qiz QU6.
Import extra.
Import SiteTracker QbL.
Import QIm.
Import QRK QHm QqP QU6 QJ QN QT Qak QbY Qab Qoy Qiz Qas QaM.
Import Parameters.
Import Qas QN QT QJ.
Import QHm Qak Qoy QcG9.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfv "price")Ye1(Ydn false)=Some Yf4/\ spine_slot Ye1(strlit "tx")(Ydn false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Import QdtA Q1f.
End QdtB.
Module QdtC.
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
Import Qc3d QSO QbY QT QU QHL Qp9 Qt9 QcHv QJ Qab QXx QN QcHy QcI2 Q7v Q2P QK4 Qc3c QkT QZ Qiz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUT Q6g QcvA QSY.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdOe.
Import Qbs QFk QaP QdB QN QJ QaT Qau Qas QZ Qab QU ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 Qic QdjM.
Definition funded_count {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,Ya u(strlit "tx")tx/\priced_rows u tx/\Yl u tx 0<>panSem.Word(n2w 0) /\Yl u tx 216=panSem.Word(n2w m)).
Import QaM.
End QdtC.
Module QdtD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qde QJ QaM Qak QbY QU.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import QVe.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
Definition YljY(s t:machine) (r g:word 64):Prop:=evaluate(YdI,dec_clock s)=(None,t) /\ exists entry z ret pay last gross floor,reached YdI(dec_clock s)Yaf entry/\ evaluate(Yaf,entry)=(Some(panSem.Return ret),z) /\ reached Yaf entry(Yadp charge_tail)pay/\ evaluate(Yadp charge_tail,pay)=(Some(panSem.Return ret),last) /\ Ya pay(strlit "used_before_refund")gross/\ Ya pay(strlit "tx_state_gas_nat")g/\ eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) /\ r=YTw false(gross-g)%w floor.
Inductive charge_trace(initial:machine):machine ->list(word 64*word 64) ->Prop:= |gas_nil:charge_trace initial initial nil|gas_next s t rs r g:charge_trace initial s rs ->YljY s t r g ->charge_trace initial t((r,g)::rs).
Fixpoint total(project:(word 64*word 64)->word 64) (rs:list(word 64*word 64)):word 64:=match rs with nil=>n2w 0|cons item tail=>(total project tail+project item)%w end.
End QdtD.
Module QdtE.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import QVe QdtD.
Fixpoint nat_total(project:(word 64*word 64)->word 64) (rs:list(word 64*word 64)):N:=match rs with nil=>0|cons item tail=>nat_total project tail+w2n(project item)end.
End QdtE.
Module QdtF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import QdtD QVe.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
  End QdtF.
Module QdtG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 Qmz QJ Qaw QaJ Qai Qab QQ QG QN QT Qac QeB Qln QuD Qxb Qb8 Qgd Qiz QwX Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT Qaw Qai.
Import QbP QbY Qak Qac Qc7 Qgn QaM Qab QXc QaP QZv QZy.
Import QY1 ProtectedGlobal Qbj.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy QnN Q4S ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b Q41 Q4P Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4Q Qdu QIg Q5u Q5R Q4Z QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QdW QZp QCd QcsU Qum Qs9 Qmf QLq.
Import alist.
Import QdG QeW QoW.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QaT Qau Qas Qab Qac QaP Qaw Qbj QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz QeB QbY Qmz QbS.
Import extra.
Import SiteTracker QbL.
Import Qb2j QqP Qaw Qah QaJ QdG Qrg Qmf Qvs QCt QeV Qab Qiz QaM Qas QG QN QT QJ QQ Qac.
Import QHm Qak Qai QbY Qmz QbS QcsX QcsV Qcsc QrT Qcsb QzM.
Import Qct7 Qcsq QEA Q75 QSr Qwr Qcss QCd QzI QV6 QzH QnI Qms Qcsp QaX Qct8 QzM.
Import QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QSr QZ7 QEA Qcv5 QzM QYS.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qaw Qah QaJ QQ Qai QJ QoW QN QG Qak Qac QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS.
Import FunctionalExtensionality PropExtensionality.
Import Q75 Qcsp Qcsr Q9S Qcss QEA Qcsq QCd Qct8 Qct7 QnI Qms Qcv6 QrT.
Import Qcsi Qcsc QF1 QAm QbS QaJ.
Import Lia.
Import Ast HostMemory.
Import QcO QCd Q9S QEA QV6 Qwr Q75 Qcv8 Qcv9 QEX Qum Qmf Qq7 Qs9.
Import Qxb Qiz QzM.
Import QbM Q1f.
Import Qtu QO2 QnI QqU Qms QrT QzX QsN Qu8 Qnq QNr QL1 QoW.
Import Qsg.
Import QUU QC9 Qcs3 Q6D Qcry Qcs1 Qcrd QVP Qcrb QDo QM7 QPM Qcro Qcrn QSO Qcsi Qcsc Qcv6 Qcv7 Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 Qai1 Qbs QaH Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QG QbP Qak QQ Qgy QaX Qac Qah QaT Qaw QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL QsJ Qfv QfG Qbj Qao.
Import Qem QbZ QaP Qas Qt8.
Import SiteTracker.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe.
Import QaT.
Import QsJ.
Import QbL QaX.
Import QaJ QNp Qb0x Qaw Qas Qbj QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QN QG.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB QbS Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qbj Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QbP QIS QJk QG QdW Qb8 QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK Quz.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac Qbj.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QbP QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Qaw.
Import Q7S Qbj QbRZ Qac Qah.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QpO QgU QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qac Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qiz QbS QcpU.
Import Qfy Qeg Qyo QaM Qc7 ProtectedGlobal QbP Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QQ QN QT QJ QaJ QeV QeB QdB Qab QdG QaP QEL Qau Qit Qas QG Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QLq QeW QdW QoW QbY Qrg Qmf QTs.
Import QQG Qcq9 QwX Qiz Qcq5 Qcq6.
Import Qmz QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu QTs QdDY Qab Qcsi Qcsc Qcv6 Qcv7 Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 QdE3 QdE9 QbP QIS QJk QbS Qdsx Qdsy QdGS QdGU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY Qmz QaX QoW QVe QUQ QaR QbP Qab QaJ QLq QH7 Qdcu Qdsz Qdt0 Quz Qdsx.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YB root start high.
Hypothesis P0:YA root start high.
Hypothesis Seeds:YbR start high.
Hypothesis Txs:Yfx start lower.
Hypothesis TxLow:Qdsx.transaction_low_words start lower.
Theorem transaction_code_db en:reached root start Yaf en ->lower<=clock en ->code_db start en.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycm _ _ _ U0 P0)as(U&P).
pose proof(Yac _ _ _ D)as Base.
destruct(Ycp7 start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yef9 start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkT _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycoz start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(YcpG _ _ _ Hist)as Loop0.
pose proof(Yay _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ Qdsx.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Ym9 a ->evaluate(Ym9,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yaf a ->evaluate(Yaf,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(Qdsx.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(YefA start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Ym9(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
pose proof State as(((CatS&_) &_) &_).
refine(code_after_beacon input ctxt s0 k b sys lower en cell D U P Rb First TimeSys _ _ Ws _ _ Keep).
- exact(eq_trans(proj2 Men)(eq_sym(proj2(path_mapped _ _ _ _ M Rb)))).
- exact(eq_trans(Quz.reached_byte_order _ _ _ _ Root)(eq_sym(Quz.reached_byte_order _ _ _ _ Rb))).
- now rewrite WsEn,Ws.
- rewrite Bs;exact(proj1(proj1 CatS)).
Qed.
End Loop.
End QdtG.
Module QdtH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM Qak QbY QG.
Local Opaque evaluate Yi.
Import Parameters.
Import QcK Qdk QeT Qaw QcE Qb7.
Import GasLimit.
Import QbS QdtD QVe.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
Import QdtF QaJ Qdcu QdtG Qdt1.
Theorem transaction_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start Yaf en ->2<=clock en ->code_db start en).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycw input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(YeF input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Pairs))as[U P].
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
intros start en Site Time.
pose proof(Yay _ _ _ _ Site)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
exact(transaction_code_db input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdt1.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Site Time).
Qed.
End QdtH.
Module QdtI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 Qmz QJ Qaw QaJ Qai Qab QQ QG QN QT Qac Qag QeB Qln QuD Qxb Qb8 Qgd Qat Qcc Qiz QwX Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT QY Qaw Qai QcE Qb7.
Import QbP Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc QaP QZv QZy.
Import QY1 ProtectedGlobal Qbj Qcc.
Import HostMemory.
Import Qag Q15 Q3u Qat Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy QnN Q4S Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b Q41 Q4P Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4Q Qdu QIg Q5u Q5R Q4Z QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qk7 QdW QZp QCd QcsU Qa5 Qum Qs9 Qmf QLq.
Import alist.
Import QdG QeW QoW.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QY QaT Qau Qat Qas Qab Qac QaP Qaw Qbj QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz QeB QbY Qmz Qcc Qag QbS.
Import extra.
Import SiteTracker QbL.
Import Qag Qb2j QqP Qaw Qah QaJ QdG Qrg Qmf Qvs QCt QeV Qab Qiz QaM Qa5 Qas QG QN QT QJ QQ Qac QY.
Import QHm Qak Qcc Qai QbY Qmz QbS QcsX QcsV Qcsc QrT Qcsb QzM QrY.
Import Qct7 Qcsq QEA Q75 QSr Qwr Qcss QCd QzI QV6 QzH QnI Qms Qcsp QaX Qct8 QrY Qat QzM.
Import QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QSr QZ7 QEA Qcv5 QzM QYS.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qag Qaw Qah QaJ QQ Qai QJ QoW QY QN QG Qak Qac QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS.
Import FunctionalExtensionality PropExtensionality.
Import Q75 Qcsp Qcsr Q9S Qcss QEA Qcsq QCd Qct8 Qct7 QnI Qms Qcv6 QrT.
Import Qcsi Qcsc QF1 QAm QbS QaJ QY Q84.
Import Lia.
Import Ast HostMemory.
Import QcO QCd Q9S QEA QV6 Qwr Q75 Qcv8 Qcv9 QEX Qum Qmf Qq7 Qs9.
Import Qxb Qiz QzM.
Import QbM Q1f.
Import Qtu QO2 QnI QqU Qms QrT QzX QsN Qu8 Qnq QNr QL1 QoW.
Import Qsg.
Import QUU QC9 Qcs3 Q6D Qcry Qcs1 Qcrd QVP Qcrb QDo QcqC QM7 QPM Qcro Qcrn QOY QSO Qcsi Qcsc Qcv6 Qcv7 QrY Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 Qai1 Qk7 Qbs QaH Qai.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Import QG QbP Qak QQ QY Qgy QaX Qa5 Qac Qah QaT Qaw QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 Qat QbL QsJ Qfv QfG Qbj Qao.
Import Qem QbZ QaP Qcc Qas Qt8.
Import SiteTracker.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe Qcc Qat.
Import Qag.
Import QaT.
Import QsJ.
Import QbL QaX.
Import QaJ QNp Qb0x Qaw Qas Qbj QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qcc Qou Q0Q Qlr Qha QiW QcO QjB QcB QbS Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qat Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV Qb7.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import QcE Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qa5 Qbj Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QbP QIS QJk QG QdW Qb8 QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 Qb7 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK Quz.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO QcE Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qat Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao FrameIterationWork.
Import QY Qex Qag Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac Qbj.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QbP QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy Qa5 QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau Qat.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import QcE Qb7 Qaw.
Import Q7S Qbj QbRZ Qac Qah Qag.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QpO QgU QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qkj Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qbq QaR QjW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT Qb7 QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ Qpr QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qk7 Qiz QbS QcpU.
Import Qfy Qeg Qyo QaM Qc7 ProtectedGlobal QbP Qgy QaX Qa5 Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qag Qah Qaw.
Import QYL QZl.
Import QZB.
Import QZP QZ5 Qcc QUG Qvs Qak Qac QQ QN QT QJ QaJ QeV QeB QdB Qab QdG QaP QEL Qau Qat Qit Qas QG QY Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QLq QeW QdW QoW QbY Qrg Qmf QTs.
Import QQG Qcq9 QwX Qiz Qcq5 Qcq6.
Import Qmz QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import Qcc Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy Qat ProtectedGlobal Qag.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu QTs Qk7 QdDY Qab Qcsi Qcsc Qcv6 Qcv7 QrY Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 QdE3 QdE9 QbP QIS QJk QbS Qdsx Qdsy QdGS QdGU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY Qmz QaX QoW QVe QUQ QY QaR QbP Qab QaJ QLq QH7 Qdcu Qdsz Quz Qdsx Qdt1 QdtH Qa5 QOY Q84 QAm QcqC QrY Qdcs Qag QcK Qdk QeT Qaw QcE Qb7 Qk7.
Import Qdt1.LowPrice Qdt1.LowSite.
Example invoke_pins:keeps_key(strlit "ws")past_start Yaf=true/\keeps_key(strlit "bs")past_start Yaf=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YB root start high.
Hypothesis P0:YA root start high.
Hypothesis Seeds:YbR start high.
Hypothesis Txs:Yfx start lower.
Hypothesis TxLow:Qdsx.transaction_low_words start lower.
Theorem transaction_code_context en:reached root start Yaf en ->lower<=clock en ->exists b bo arr pl rows n bs cell,reached root start YaO b/\ YbT b bo arr pl rows n bs cell/\Yk0 start bo pl bs cell/\ count_state start en bo arr pl rows n bs cell/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell) /\ w2n cell+128<=w2n bs.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycm _ _ _ U0 P0)as(U&P).
pose proof(Yac _ _ _ D)as Base.
destruct(Ycp7 start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yef9 start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkT _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycoz start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(YcpG _ _ _ Hist)as Loop0.
pose proof(Yay _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ Qdsx.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Ym9 a ->evaluate(Ym9,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yaf a ->evaluate(Yaf,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(Qdsx.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(YefA start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Ym9(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
exists b,bo,arr,pl,rows,n,bs,cell.
destruct(proj2 Places)as(b0&At0&Cat0).
pose proof(Yfo start b b0(proj1 M)Rb At0)as<-.
exact(conj Rb(conj Cat0(conj(proj1 Places)(conj State(conj WsEn(proj1(Qdsx.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bs(ex_intro _ sys(conj First TimeSys))))))))).
Qed.
End Loop.
Theorem invoke_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yaf en ->reached Yaf en YcQ site ->3<=clock site ->code_db start site).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycw input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(YeF input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Pairs))as[U P].
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yay _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yay _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdt1.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YMu input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YUy input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc ->forall a,Ydk start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
refine(code_db_step start en site DB(eq_trans(proj2 Ms)(eq_sym(proj2 Me))) (Quz.reached_byte_order _ _ _ _ Seen) (proj2(Yai(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen)) (proj2(Yai(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))_).
intros ws tab W0 T0 b len a[-> ->]InA.
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&_&_&Gap&_).
rewrite WsEn in W0,W1;injection W0 as<-;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
unfold YC in InA.
exact(KeptAll site Seen Ts0 a(QcqC.low_spot_up start tab a Spot(proj1 InA))ltac:(lia)).
Qed.
End QdtI.
Module QdtJ.
Import Qhz QtJ Qgq Qoa.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QU QhS QaM QaX Qa3 Qa6 Qgq Qbb QbL.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH QG.
Import SourceSemantics.
Import Qak Qag QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qac Qa3 Qyf QcE Qb7 Qaw Qa5 QU QHz Qfa QcoA QAA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import Qcy4 Qgq QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdsM QcL Qdk QeT QcK Qb7 QcE QbS QAA.
Import Qdsu Qdsv Qdsw QdtI Qdcu Qag Qdcs.
Theorem YljZ:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys wrapper base proc msg,reached QG.entry_call start Yaf sys ->reached Yaf sys YhK wrapper ->Ya wrapper(strlit "msg")base ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->forall a,YljU start sys a ->w2n a+8<=w2n base+176 ->memory proc a=memory wrapper a).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&_)start sys wrapper base proc msg Top Wrapper Name R N Cut a Band Size.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).
destruct(Late(N.le_0_l _))as(_&Setters&Auth&_).
set(lower:=0+1).
pose proof(Qdsu.range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YLY start lower M(Yac _ _ _ D)U1 P1)as Sources.
pose proof(Qdsv.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)as Deploy.
pose proof(Qdsv.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&_&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
refine(proj2(Qdsw.process_exact start sys lower M Top Sources Warm Deploy Child wrapper base Wrapper Name a Size _ proc msg Cut R N)).
intros q u At;destruct Band as(Pl&Lo&Hi).
split;[exact Pl|split;[exact Lo|]].
intros bs Bsu;apply(Hi bs).
destruct code_pins as(_&W&_&K).
rewrite<- (proj2(Yai(strlit "bs")past_start K _ _ _ _(proj1(path_mapped _ _ _ _ M Top))(proj2 invoke_pins)At)).
exact Bsu.
Qed.
End QdtJ.
Module QdtK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 Qmz QJ Qaa Qaw QaJ Qai Qab QQ QG QN QT Qac QeB Qln QuD Qxb Qb8 Qgd QZ Qiz QwX Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT Qaw Qai.
Import QbP QZ Qaa QbY Qak Qac Qc7 Qgn QaM Qab QXc QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy QnN Q4S ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b Q41 Q4P Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4Q Qdu QIg Q5u Q5R Q4Z QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QdW QZp QCd QcsU Qum Qs9 Qmf QLq.
Import alist.
Import QdG QeW QoW.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QaT Qau Qas Qaa QZ Qab Qac QaP Qaw QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz QeB QbY Qmz QbS.
Import extra.
Import SiteTracker QbL.
Import Qb2j QqP Qaw Qah QaJ QdG Qrg Qmf Qvs QCt QZ QeV Qab Qiz QaM Qas QG QN QT QJ QQ Qac.
Import QHm Qak Qai QbY Qmz QbS QcsX QcsV Qcsc QrT Qcsb QzM.
Import Qct7 Qcsq QEA Q75 QSr Qwr Qcss QCd QzI QV6 QzH QnI Qms Qcsp QaX Qct8 QzM.
Import QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QSr QZ7 QEA Qcv5 QzM QYS.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QZ Qaw Qah QaJ QQ Qai QJ QoW QN QG Qak Qac QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS.
Import FunctionalExtensionality PropExtensionality.
Import Q75 Qcsp Qcsr Q9S Qcss QEA Qcsq QCd Qct8 Qct7 QnI Qms Qcv6 QrT.
Import Qcsi Qcsc QF1 QAm QbS QaJ.
Import Lia.
Import Ast HostMemory.
Import QcO QCd Q9S QEA QV6 Qwr Q75 Qcv8 Qcv9 QEX Qum Qmf Qq7 Qs9.
Import Qxb Qiz QzM.
Import QbM Q1f.
Import Qtu QO2 QnI QqU Qms QrT QzX QsN Qu8 Qnq QNr QL1 QoW.
Import Qsg.
Import QUU QC9 Qcs3 Q6D Qcry Qcs1 Qcrd QVP Qcrb QDo QM7 QPM Qcro Qcrn QSO Qcsi Qcsc Qcv6 Qcv7 Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 Qai1 Qbs QaH Qai Qaa.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QG QbP Qak QQ Qgy QaX Qac Qah QaT Qaw QZ QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL QsJ Qfv QfG Qao.
Import Qem QbZ QaP Qas Qt8.
Import SiteTracker.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe.
Import QaT.
Import QsJ.
Import QbL QaX.
Import QaJ QNp Qb0x Qaw Qas QZ QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT Qaa Qah QQ QaH Qac Qai QJ Qab QN QG.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB QbS Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QbP QIS QJk QG QdW Qb8 QaH QT Qaa Qao QN QQ QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao Qaa FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QbP QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Qaw.
Import Q7S QbRZ Qac Qah.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qaa Qbz Qui Qao Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QpO QgU QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj QZ Qaa Qab Qac Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qiz QbS QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal QbP Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QQ QN QT QJ QaJ QeV QeB QdB Qab QdG QaP QEL Qau Qit QZ Qaa Qas QG Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QLq QeW QdW QoW QbY Qrg Qmf QTs.
Import QQG Qcq9 QwX Qiz Qcq5 Qcq6.
Import Qmz QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import QZ Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy Qaa ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu QTs QdDY Qab Qcsi Qcsc Qcv6 Qcv7 Qic QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 QdE3 QdE9 QbP QIS QJk QbS Qdsx Qdsy QdGS QdGU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY Qmz QaX QoW QVe QUQ QaR QbP Qab QaJ QLq QH7 Qdcu Qdsz Qdsx QdDv QddZ Qaa.
Definition Ylja(start en:S):Prop:=forall ws tab,FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yl en ws 16=panSem.Word tab ->Yk4L start tab.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YB root start high.
Hypothesis P0:YA root start high.
Hypothesis Seeds:YbR start high.
Hypothesis Txs:Yfx start lower.
Hypothesis TxLow:Qdsx.transaction_low_words start lower.
Theorem Yljb en:reached root start Yaf en ->lower<=clock en ->Ylja start en.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycm _ _ _ U0 P0)as(U&P).
pose proof(Yac _ _ _ D)as Base.
destruct(Ycp7 start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yef9 start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkT _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycoz start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(YcpG _ _ _ Hist)as Loop0.
pose proof(Yay _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ Qdsx.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yj v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Ym9 a ->evaluate(Ym9,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yaf a ->evaluate(Yaf,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(Qdsx.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(YefA start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Ym9(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
pose proof State as(((CatS&_) &_) &_).
destruct(YlNB input ctxt s0 k b sys lower D U P Rb First TimeSys)as(ws&bs0&lo&hi& (rows0&tab&keys&nodes&order&cap&Link&Low&Gap&Rest) &Wb&_&_&_&_&Hier&_&Spot&_).
rewrite Ws in Wb;injection Wb as<-.
intros x y X Y;rewrite WsEn in X;injection X as<-.
unfold Yl in Y,Link.
rewrite Keep in Y;[rewrite Link in Y;injection Y as<-;exact(Spot _ Low)|apply Spot|];rewrite Yo by(pose proof(w2n_lt cell);pose proof(w2n_lt bs);lia);lia.
Qed.
End Loop.
End QdtK.
Module QdtL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qaa Qaw QaJ Qab QG QN QT Qac Qag QeB Qln QuD Qxb Qb8 Qgd QZ Qiz QwX Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QN QT QY Qaw QcE Qb7.
Import QZ Qag Qaa QbY Qak Qac Qc7 Qgn QaM Qab QXc QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy Q4S Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b Q41 Q4P Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4Q Qdu QIg Q5u Q5R Q4Z QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QdW QZp QCd QcsU Qa5 Qum Qs9 Qmf.
Import alist.
Import QdG QeW.
Import words alignment.
Import QdB QG QN QJ QY QaT Qau Qas Qaa QZ Qab Qac QaP Qaw QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz QeB QbY Qag QbS.
Import extra.
Import SiteTracker QbL.
Import Qag Qb2j QqP Qaw QaJ QdG Qrg Qmf Qvs QCt QZ QeV Qab Qiz QaM Qa5 Qas QG QN QT QJ Qac QY.
Import QHm Qak QbY QbS QcsX QcsV Qcsc QrT Qcsb QzM QrY.
Import Qct7 Qcsq QEA Q75 QSr Qwr Qcss QCd QzI QV6 QzH QnI Qms Qcsp QaX Qct8 QrY QzM.
Import QbS Q3J QyC QQA QTc QhQ QcO Qmq Qpf QU4 QlD QJ5 Q3D QSr QZ7 QEA Qcv5 QzM QYS.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QZ Qag Qaw QaJ QJ QY QN QG Qak Qac QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS.
Import FunctionalExtensionality PropExtensionality.
Import Q75 Qcsp Qcsr Q9S Qcss QEA Qcsq QCd Qct8 Qct7 QnI Qms Qcv6 QrT.
Import Qcsi Qcsc QF1 QAm QbS QaJ QY Q84.
Import Lia.
Import Ast HostMemory.
Import QcO QCd Q9S QEA QV6 Qwr Q75 Qcv8 Qcv9 QEX Qum Qmf Qq7 Qs9.
Import Qxb Qiz QzM.
Import QbM Q1f.
Import Qtu QO2 QnI QqU Qms QrT QzX QsN Qu8 Qnq QL1.
Import Qsg.
Import QUU QC9 Qcs3 Q6D Qcry Qcs1 Qcrd QVP Qcrb QDo QcqC QM7 QPM Qcro Qcrn QOY QSO Qcsi Qcsc Qcv6 Qcv7 QrY QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 Qbs QaH Qaa.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Import QG Qak QY QaX Qa5 Qac QaT Qaw QZ QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem QbZ QaP Qas Qt8.
Import SiteTracker.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe.
Import Qag.
Import QaT.
Import QbL QaX.
Import QaJ QNp Qb0x Qaw Qas QZ QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT Qaa QaH Qac QJ Qab QY QN QG.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB QbS Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV Qb7.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import QcE Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qa5 Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qaw QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QdW Qb8 QaH QT Qaa Qao QN QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 Qb7 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO QcE Qhl Qhx Qj7 QBa Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QZ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao Qaa FrameIterationWork.
Import QY Qex Qag Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qa5 QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import QcE Qb7 Qaw.
Import Q7S QbRZ Qac Qag.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QCF Qcu QAx QbLV QcZG QcZH Qaa Qbz Qui Qao Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QY QN QgU QG.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QpO QgU QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qkj QZ Qaa Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qbq QaR QjW Qaw Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT Qb7 QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ Qpr QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q8f.
Import QcHv Qiz QbS QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal QaX Qa5 Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qag Qaw.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QN QT QJ QaJ QeV QeB QdB Qab QdG QaP QEL Qau Qit QZ Qaa Qas QG QY QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k QSO QeW QdW QbY Qrg Qmf QTs.
Import QQG Qcq9 QwX Qiz Qcq5 Qcq6.
Import QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import QZ Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy Qaa ProtectedGlobal Qag.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu QTs QdDY Qab Qcsi Qcsc Qcv6 Qcv7 QrY QCn QAK QH7 QU8 QIw QW2 QdDr QdDv QdE0 QdDw QdE2 QdE3 QdE9 QIS QJk QbS Qdsx Qdsy QdGS QdGU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbY QaX QVe QY QaR Qab QaJ QH7 Qdcu Qdsz Qdsx Qdt1 QdtH Qa5 QOY Q84 QAm QcqC QrY Qdcs Qag QcK Qdk QeT Qaw QcE Qb7.
Import Qdt1.LowPrice Qdt1.LowSite.
Import QdtK QdtI QdDv.
Theorem Yljc:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yaf en ->reached Yaf en YcQ site ->3<=clock site ->Ylja start site/\ forall ws bs,FLOOKUP(globals site)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->w2n ws+128<=w2n bs).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(Ycw input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(YeF input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Pairs))as[U P].
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yay _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yay _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdt1.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YMu input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YUy input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yaf en YcQ sc ->lower+1<=clock sc ->forall a,Ydk start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
pose proof(Yljb input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdt1.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as O.
pose proof(proj2(Yai(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen))as Ws.
pose proof(proj2(Yai(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))as Bs.
pose proof State as(((Cs&_) &_) &_).
pose proof(proj1(proj1 Cs))as BsEn.
rewrite WsEn in Ws;rewrite BsEn in Bs.
split.
- intros w tb W0 T0;rewrite Ws in W0;injection W0 as<-.
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&_&_&Gap&_).
rewrite WsEn in W1;injection W1 as<-.
assert(Off:w2n(cell+n2w 16)%w=w2n cell+16)by(rewrite Yo by(pose proof(w2n_lt bs);lia);reflexivity).
apply(O cell tb WsEn);unfold Yl in*.
rewrite<-T0;symmetry;apply KeptAll;[exact Seen|exact Ts0|exact(QcqC.low_spot_up start tab1(cell+n2w 16)%w Spot ltac:(lia))|lia].
- intros w b K J;rewrite Ws in K;rewrite Bs in J;injection K as<-;injection J as<-;exact Room.
Qed.
End QdtL.
Module QdtM.
Import Qhz QtJ Qba Qgq Qoa.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QU QhS QaM QdV QaX Qa3 Qa6 Qgq Qbb QbL Qba.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qba QG.
Import SourceSemantics.
Import Qak Qag QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QdV QcT0 Qac Qa3 QcE Qb7 Qaw QU Qfa QcoA QAA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import Qcy4 Qgq QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdsM QcL Qdk QeT QcK Qb7 QcE QbS QAA.
Import Qdsu Qdsv Qdsw QdtI Qdcu Qag Qdcs QdtJ Qat QdtL QdtK QdDv Quz.
Theorem process_database:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys wrapper base proc msg,reached QG.entry_call start Yaf sys ->reached Yaf sys YhK wrapper ->Ya wrapper(strlit "msg")base ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->2<=clock wrapper ->code_db start proc).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YeF(Yad _ _ invoke_code_covered(Yad _ _ Yljc YljZ)))))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Given&Extra&Keep)start sys wrapper base proc msg Top R Msg At N T Tw.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
destruct(Yl2R start sys(proj1 M)Top _ _ _ _ _ _ _ route_callers R Msg eq_refl)as(p&u&Earlier&Call&Seen&Arg&Same).
destruct Call as[<-|[<-|[]]];[destruct(Yl2V start sys(proj1 M)Top u Seen)|].
pose proof(Given sys u Top Seen ltac:(lia))as DB.
destruct(Extra sys u Top Seen ltac:(lia))as(Origin&Room).
pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(Qdsu.range_payload_package input ctxt s0 k 0 D U1 P1 Res u(YPa _ _ Top _ _ Seen)ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&_&Catalog&_).
destruct Catalog as(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&Own&m&first&Named&Warm&_).
unfold Ya in Arg,Named;rewrite Arg in Named;injection Named as<-.
destruct(Own base first Warm)as((hp&os&fs&ws0&_&_&_&BX&XF&FM&_&_&Bkey&_) &_).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
pose proof(proj2(Yai(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)Seen))as Bs.
refine(code_db_step start u proc DB _ _ _ _ _).
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Seen);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Seen);reflexivity.
- rewrite(proj2(Yai(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)Seen)).
exact(proj2(Yai(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)At)).
- rewrite Bs;exact(proj2(Yai(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)At)).
- intros ws tab Name Link b len a[-> ->]InA.
specialize(Room ws bs Name Bkey).
destruct(Origin ws tab Name Link)as(_&Lo).
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&Low&_&Gap&_).
rewrite Name in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
unfold YC in InA.
rewrite(Keep sys wrapper base proc msg Top R Msg At N T a);[now rewrite(f_equal fst Same:memory wrapper=memory u)| |lia].
split;[intros pl0 H;specialize(Lo pl0 H);lia|split;[lia|]].
intros bs0 E;rewrite<-Bs,Bkey in E;injection E as<-;lia.
Qed.
End QdtM.
Module QdtN.
Import QVH QWR Qhx Qd6 Q4A Q2U Qas QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH QfG QyC Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QaQ QN QG Qbs Qco QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR QwE QRs Q37 QWk Q3B Qxj QcvP QcvT QclO Qcli Q1l Qcx3 Qcm1 Qcx2 Qc7 QcwX Qcx4 Qcx5 Qcx1 Qcm0 Qcx6 QnI Qnq Qms Qln Qau Qa8 QaQ Qcwa Qcvy Qcvw Qcx7 Qd1C Qcvz Qckt Qclc Qckc Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qqs Qa3 Qcks.
  Import QcxT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvy QcxS QcxU QcxY QcxZ QcyE QcyF QcyI QcyG Qd1G Qd6A Qd69 Qd6e Qd72 Qd73 Qd74 QlH Qd76 Qd8U Qd8V QzJ Qclc Qau.
  Definition created_tail_data(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)(floor:N)(fence first packet stop:word 64)(owns:word 64->N->Prop)(last:S):Prop:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\ Yaw last/\ (exists address,Ykf last bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) /\ install_key bs msg tx fence first last.
Theorem Yljd input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child(W:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->reached QG.entry_call start YaA p ->YAK start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child -> (forall b len,W b len ->owns b len/\Y0Q start bs log tx b len) ->Yf5 W p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->forall b len a,W b len ->YC b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Orders Open Regions ClearC Prep PX Store Same Snap Txs Call Hf CutY.
pose proof Orders as(Nib0&SpPl0&PlBs0&Protect0&Geo0&BsKey0&KeyLog0&Room0&Span0&Rest0).
pose proof Open as(Origin0&Names0&_).
pose proof(evaluate_clock _ _ _ _ Call)as Ty.
assert(CutS:lower+1<=clock s)by lia.
destruct(YjNp input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib0 SpPl0 PlBs0 Protect0 Geo0 BsKey0 KeyLog0 Room0 Span0 Rp Open Prep CutS)as(StateS&BackS&_&_).
pose proof(YjoE input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child W D U P Rp Orders Open Regions Prep CutS)as WordsS.
assert(ClearI:Yf5 W s)by(intros v q Lv;exact(ClearC v q(BackS v q Lv))).
pose proof Geo0 as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof StateS as(LiveS&FieldsS&FeeS&BagS&ActiveS).
pose proof LiveS as((Tables&Packet) &Cache&Exit).
destruct Cache as(w&item&_&Placed&LiveP&_&OwnC).
pose proof OwnC as(hp&_&_&_&Php&_&HpHi&BsTx&_).
pose proof LiveP as(h1&Ph1&_&_&WLow&Wn&_&_&Gap1&ItemR).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&childs&CellT&EndT&_).
assert(TabE:tab=Yq item).
{ destruct LiveP as(_&_&_&_&_&_& (_&Sl) &_);unfold Yl in Sl;rewrite Sl in CellT;now injection CellT as<-. }
subst tab.
set(low:=YjNV w item).
set(R:=YXG start s W w item bs).
assert(LowB:forall b len,low b len ->88<=w2n b/\24<=len/\w2n w<=w2n b/\w2n b+len<=w2n bs).
{ intros b len[(-> & ->)|(-> & ->)];unfold sourceBase in WLow;lia. }
set(wide:=fun b len=>owns b len \/low b len).
assert(TablesW:Y7 s bs tx msg fence first wide).
{ refine(Y4f s bs tx msg fence first owns low Tables _).
refine(YVR s bs tx msg fence first low _ OwnC _).
intros b len Pc;right;destruct Pc as[Pc|(-> & ->)];[left;exact Pc|right;left;auto]. }
assert(OrdersW:YAK start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib0(conj SpPl0(conj PlBs0(conj(fun b size I=>or_introl(Protect0 b size I))(conj Geo0(conj BsKey0(conj KeyLog0(conj Room0(conj Span0 Rest0))))))))). }
assert(Mono:forall q,Yca 20 owns q ->Yca 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(StateW:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide child s).
{ destruct FieldsS as(RowsF&Link& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj(conj(conj TablesW Packet)(proj2 LiveS))(conj(conj RowsF(conj Link(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))(conj FeeS(conj BagS ActiveS)))). }
assert(BsN:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ destruct Tables as(? & ? & ? & ? &_&_&_&_&_&_&_&_&Nb&_);exact Nb. }
assert(Kept:@reads_kept R log wide tx s).
{ split;[|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]].
intros b len[Pc|Pc].
- destruct(Regions b len Pc)as(Ow&_&Side);split;[left;exact Ow|split;[|destruct Side;lia]].
destruct Side as[(L1&_)|(L1&L2)];[left;lia|right;right;exists b;exact(conj L1(conj(N.le_refl _)L2))].
- destruct(LowB b len Pc)as(_&_&L1&L2);split;[right;exact Pc|split;[right;left;exact(conj L1 L2)|lia]]. }
pose proof(@created_launched_reads R input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child _ D U P Seeds Rp OrdersW Origin0 Names0 StateW Kept Prep PX Store Same Snap Txs Call Hf CutY)as(_& (_&_& (_&Values&WsH&_))).
cbn[read_piece YR5 read_world R YXG]in Values,WsH.
intros b len a Q C;rewrite<-(WordsS b len a Q C);exact(Values b len a(or_introl Q)C).
Qed.
End QdtN.
Module QdtO.
Import QVH QWR Qhx Qd6 Q4A Q2U Qas QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH QfG QyC Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QaQ QN QG Qbs Qco QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR QwE QRs Q37 QWk Q3B Qxj QcvP QcvT QclO Qcli Q1l Qcx3 Qcm1 Qcx2 Qc7 QcwX Qcx4 Qcx5 Qcx1 Qcm0 Qcx6 QnI Qnq Qms Qln Qau Qa8 QaQ Qcwa Qcvy Qcvw Qcx7 Qd1C Qcvz Qckt Qclc Qckc Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qqs Qa3 Qcks.
  Import QcxT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvy QcxS QcxU QcxZ QcyE QcyF QcyI QcyG Qd1G Qd6A Qd69 Qd6e Qd72 Qd73 Qd74 QlH Qd76 Qd8U Qd8V QzJ Qclc Qau.
  Definition created_tail_data(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)(floor:N)(fence first packet stop:word 64)(owns:word 64->N->Prop)(last:S):Prop:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\ Yaw last/\ (exists address,Ykf last bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) /\ install_key bs msg tx fence first last.
Import Qdcu QdtN Qat QaQ.
Theorem created_head_database input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->reached QG.entry_call start YaA p ->YAK start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->code_db start p ->forall w tab,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w) ->Yl p w 16=panSem.Word tab ->forall b len a,code_words tab w b len ->YC b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY Db w tab Wn Link.
destruct Db as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
destruct Open as(Origin&Names&Layout& ((Tables&Packet) &Cache) &FieldsS&Rest).
pose proof Orders as(Nib0&SpPl0&PlBs0&Protect0&Geo0&BsKey0&KeyLog0&Room0&Span0&Rest0).
pose proof Tables as(hp&os&fs&ws1&Hp&Al&Max&BX&XF&FM&MF&FH&Bp&Ts&Bl&Tr&Wa& (Items&Peer) &Nodup&Sz).
rewrite Bp in B1;injection B1 as<-.
set(low:=code_words tab w).
set(wide:=fun b len=>owns b len \/low b len).
assert(Pref:owns(n2w 88)(w2n bs+80-88)).
{ apply Protect0;left;left;left;right;right;right;right;right;auto. }
assert(TablesW:Y7 p bs tx msg fence first wide).
{ apply(Y4f p bs tx msg fence first owns low Tables).
exists hp,os,fs,ws1;do 13(split;[assumption|]).
split;[split;[|exact Peer]|split;[exact Nodup|]].
- intros r In;destruct(Items r In)as(Rd&Clear);split;[exact Rd|].
intros b len c k0[-> ->]Seg;pose proof(Clear _ _ _ _ Pref Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
- intros b len[-> ->];lia. }
assert(OrdersW:YAK start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib0(conj SpPl0(conj PlBs0(conj(fun b size I=>or_introl(Protect0 b size I))(conj Geo0(conj BsKey0(conj KeyLog0(conj Room0(conj Span0 Rest0))))))))). }
assert(Mono:forall q,Yca 20 owns q ->Yca 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(OpenW:YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child).
{ destruct FieldsS as(RowsF&Lk& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj Origin(conj Names(conj Layout(conj(conj(conj TablesW Packet)Cache) (conj(conj RowsF(conj Lk(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))Rest))))). }
refine(Yljd input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child low D U P Seeds Rp OrdersW OpenW _(code_words_clear p w tab Wn ltac:(lia))Prep PX Store Same Snap Txs Call Hf CutY).
intros b len H;split;[right;exact H|];destruct H as[-> ->];split;[lia|right;split;[exact Spot|lia]].
Qed.
End QdtO.
Module QdtP.
  Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak Qag QEP QJ QT6 QGy QwE QQR.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaH QfG QyC Qac Qai QJ QaV Qab QO1 QcB Qj5 Qfv QY QN QG Qbs Qba QuW Qiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QSJ QcvO QUI Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg.
Import QcwZ Qcwa Qcx7 QSJ Qcvw Qgq QaX QaV QUI QY7 Qnq Qic QkT Qbx QaJ.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyB QdtO Qcx9 QcxW QcxZ QcxS QdtM Qkp Qba QaX Qdcu QdtI Qdcs Qag Quz Qnh Qat Q2a Qoy Qgq QJc Qdsw.
Theorem created_launch_database input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QY7.Y9O start x p msg ->reached Yce x driver head -> (forall sys wrapper base proc m,reached QG.entry_call start Yaf sys ->reached Yaf sys YhK wrapper ->Ya wrapper(strlit "msg")base ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")m ->1<=clock proc ->2<=clock wrapper ->code_db start proc) ->code_db start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch XH Db.
assert(Mx:mapped x)by exact(path_mapped _ start _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))Rx).
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj24 x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
destruct(YjNl input ctxt s0 k lower x p msg D U P Systems Txs Rest TimeX Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(Y9N start(lower+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&midD&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yay _ _ _ _ EP)as TimeEP.
pose proof(Yay _ _ _ _ WP)as T2.
pose proof(Yay _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yay _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
set(en:=set_locals lw(dec_clock w))in*.
destruct(Yh89 start sc M Rsc)as(sys&mid&Top&Fresh&Path0).
assert(ToM:reached Yaf sys(Ydn false)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path0))as Site.
pose proof(reached_trans _ _ _ _ _ _ Site CE)as Wrap.
pose proof(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)WP))))as ToEn.
pose proof(reached_trans _ _ _ _ _ _ Wrap ToEn)as Proc.
pose proof(reached_trans _ _ _ _ _ _ Site ToP)as TxP.
pose proof(reached_trans _ _ _ _ _ _ TxP(reached_trans _ _ _ _ _ _ PX XH))as ToH.
pose proof(Yay _ _ _ _ ToEn)as Early.
change(clock p<=clock en)in TimeEP.
pose proof(Db sys e msg en msg Top Wrap Me Proc Men ltac:(lia)ltac:(lia))as Index.
pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&Bp&_).
change(w2n Yy)with scratchStart in Max.
assert(TimeT:lower<=clock t)by(rewrite Ep in TimeP;change(lower+1+1<=clock t)in TimeP;lia).
destruct(YTc input ctxt s0 k o ls rt t child lower D U P Ro Ent Open TimeT msg Mo ltac:(lia))as(_&Older).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
assert(Step:forall a b,reached Yaf sys a b ->FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals sys)(strlit "ws") /\ FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals sys)(strlit "bs")).
{ intros a b R;exact(conj(proj2(Yai(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)R)) (proj2(Yai(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)R))). }
assert(Lift:forall a u b v,reached Yaf sys a u ->reached Yaf sys b v ->code_db start u -> (forall w0 tab,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w0) ->Yl u w0 16=panSem.Word tab ->forall l len addr,code_words tab w0 l len ->YC l len addr ->memory v addr=memory u addr) ->code_db start v).
{ intros a u0 b v A B C;destruct(Step _ _ A)as(Wa&Ba);destruct(Step _ _ B)as(Wb&Bb).
refine(code_db_step start u0 v C _ _ ltac:(congruence)ltac:(congruence)).
- rewrite(YbJ _ _ _ _ A),(YbJ _ _ _ _ B);reflexivity.
- rewrite(reached_byte_order _ _ _ _ A),(reached_byte_order _ _ _ _ B);reflexivity. }
assert(Idx:code_db start p).
{ apply(Lift _ _ _ _ Proc TxP Index).
intros w0 tab W0 T0 l len a[-> ->]InA.
destruct Index as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite W0 in W1;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
rewrite(proj2(Step _ _ Proc)),<-(proj2(Step _ _ TxP)),Bp in B1;injection B1 as<-.
unfold YC in InA;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by lia;exact(f_equal(fun d=>fst d a)Gen). }
exact(Lift _ _ _ _ TxP ToH Idx(created_head_database input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head f D U P Seeds Rp Orders OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut Idx)).
Qed.
End QdtP.
Module QdtQ.
Import QVH QWR Qhx Q4A Q2U Qas QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH QfG QyC Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QN QG Qbs QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR QwE QL9 QRs Q37 QWk Q3B Qxj QcvP QcvT QclO Qcli Q1l Qcx3 Qcm1 Qcx2 Qc7 QcwX Qcx4 Qcx5 Qcx1 Qcm0 Qcx6 QnI Qnq Qms Qln Qau Qa8 Qcwa Qcvy Qcvw Qcx7 Qd1C Qcvz Qckt Qclc Qckc Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qqs Qa3 Qcks.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6A Qd69 Qd6e Qd6f Qd72 Qd73 Qd74 Qd75 QlH Qd76 Qdcu Qd7x QcwY.
Theorem ordinary_head_database input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->QSJ.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->code_db start p ->forall w tab,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w) ->Yl p w 16=panSem.Word tab ->forall b len a,code_words tab w b len ->YC b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Open Prep PX Store Same Snap Txs Call Hf CutY Db w tab Wn Link.
destruct Db as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &Hp&Al&Max&_&_&_&_&_&Bp&_).
rewrite Bp in B1;injection B1 as<-.
set(W:=code_words tab w).
assert(Regions:forall b len,W b len ->Y0Q start bs log tx b len).
{ intros b len[-> ->];split;[lia|right;split;[exact Spot|lia]]. }
assert(ClearT:region_clear W bs tx msg p).
{ set(owns:=QSJ.ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
assert(Pref:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;left;left;right;right;right;right;right;auto. }
assert(L:later_words p p).
{ split;[exists hp,hp;split;[exact Hp|split;[exact Hp|split;[exact Al|split;[lia|intros;reflexivity]]]]|auto]. }
pose proof Open as((_&_&Sp&Le&_) &_).
pose proof(Yjma p p bs tx msg fence first owns owns Tables Pref L ltac:(lia)(fun _ _ X=>X))as Sep.
intros top old fresh warm Ht Bo Fo Wo r In Rd b len c k0[-> ->]Seg.
pose proof(Sep top old fresh warm Ht Bo Fo Wo r In Rd _ _ c k0 Pref Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
pose proof(code_words_clear p w tab Wn ltac:(lia))as ClearC.
destruct(Yjld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child W Open Regions ClearT ClearC)as(w0&item&LiveP&ClearI&OpenW&Kept).
set(R:=YXG start p W w0 item bs)in*.
destruct(@ordinary_launched_journal R input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child _ D U P Seeds Rp OpenW Kept Prep PX Store Same Snap Txs Call Hf CutY)as(Live&Fee&St&_&Values&WsH&_).
cbn[read_piece YR5 read_world R YXG]in Values,WsH.
intros b len a Q Cell;exact(Values b len a(or_introl Q)Cell).
Qed.
End QdtQ.
Module QdtR.
  Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak Qag QEP QJ QT6 QGy QwE QQR.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaH QfG QyC Qac Qai QJ Qab QO1 QcB Qj5 Qfv QY QN QG Qbs Qba QuW Qiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qaf.
Import Qcvv.
Import QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg.
Import QcwZ Qcwa Qcx7 QSJ Qcvw Qgq QdV QaX Qa5 QY7 Qnq Qic QkT Qbx QaJ.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyB QdtQ QdtM Qkp Qpl Qba QaX Qdcu QdtI Qdcs Qag Quz Qnh Qat Q2a Qoy Qgq QJc Qdsw.
Theorem ordinary_launch_database input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QY7.YapU start x p msg ->reached Yce x driver head -> (forall sys wrapper base proc m,reached QG.entry_call start Yaf sys ->reached Yaf sys YhK wrapper ->Ya wrapper(strlit "msg")base ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")m ->1<=clock proc ->2<=clock wrapper ->code_db start proc) ->code_db start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch XH Db.
destruct(YjQU input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch)as(f&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
destruct(Yh89 start sc M Rc)as(sys&mid&Top&Fresh&Path).
assert(ToM:reached Yaf sys(Ydn false)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as Site.
assert(Wrap:reached Yaf sys YhK e).
{ assert(Shape:exists key sh q,YcQ=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
eapply reached_trans;[exact Site|];destruct Shape as(k0&sh&q&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
pose proof(reached_trans _ _ _ _ _ _ Wrap(YdH _ _ _ _ _ Route))as Wr.
pose proof(reached_trans _ _ _ _ _ _ Wr WP)as Proc.
pose proof(reached_trans _ _ _ _ _ _ Proc EP)as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(reached_trans _ _ _ _ _ _ PX XH))as ToH.
pose proof(Yay _ _ _ _ PX)as TP.
pose proof(Yay _ _ _ _ EP)as TE.
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Route))as TW.
assert(Emsg:Ya e(strlit "msg")msg).
{ change(follows_route(Ypo++[seq_first;conditional_no])YhK e(YrQ(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(q&u&Prefix&Suffix).
destruct(YVP e u q(YJ _ _(proj1(path_mapped _ _ _ _ M Top))_ _ Wrap)Prefix)as(Slot& ->).
apply YbSe in Suffix;subst w;unfold Ya;rewrite<-Slot;exact Mw. }
change(clock p<=clock en)in TE.
change(clock w<=clock e)in TW.
assert(Te:clock en=clock w-1)by reflexivity.
pose proof(evaluate_clock _ _ _ _ StartRun)as Ty.
assert(Tp:lower+1<=clock p)by lia.
pose proof(Db sys e msg en msg Top Wrap Emsg Proc Men ltac:(lia)ltac:(lia))as Index.
pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&Bp&_).
change(w2n Yy)with scratchStart in Max.
assert(TimeT:lower<=clock t)by(rewrite Ep in Tp;exact(N.le_trans _ _ _(N.le_add_r _ _)Tp)).
destruct(YTc input ctxt s0 k o ls rt t child lower D U P Ro Ent Open TimeT msg Mo ltac:(lia))as(_&Older).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
assert(Step:forall a b,reached Yaf sys a b ->FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals sys)(strlit "ws") /\ FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals sys)(strlit "bs")).
{ intros a b R;exact(conj(proj2(Yai(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)R)) (proj2(Yai(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)R))). }
assert(Lift:forall a u b v,reached Yaf sys a u ->reached Yaf sys b v ->code_db start u -> (forall w0 tab,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w0) ->Yl u w0 16=panSem.Word tab ->forall l len addr,code_words tab w0 l len ->YC l len addr ->memory v addr=memory u addr) ->code_db start v).
{ intros a u b v A B C;destruct(Step _ _ A)as(Wa&Ba);destruct(Step _ _ B)as(Wb&Bb).
refine(code_db_step start u v C _ _ ltac:(congruence)ltac:(congruence)).
- rewrite(YbJ _ _ _ _ A),(YbJ _ _ _ _ B);reflexivity.
- rewrite(reached_byte_order _ _ _ _ A),(reached_byte_order _ _ _ _ B);reflexivity. }
assert(Idx:code_db start p).
{ apply(Lift _ _ _ _ Proc ToP Index).
intros w0 tab W0 T0 l len a[-> ->]InA.
destruct Index as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite W0 in W1;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
rewrite(proj2(Step _ _ Proc)),<-(proj2(Step _ _ ToP)),Bp in B1;injection B1 as<-.
unfold YC in InA;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by lia;exact(f_equal(fun d=>fst d a)Gen). }
exact(Lift _ _ _ _ ToP ToH Idx(ordinary_head_database input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head f D U P Seeds Rp OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut Idx)).
Qed.
End QdtR.
Module QdtS.
Import QdB Qms QcoO Qbs QaH Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QG Qgy QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qb8 Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qfv QfG Qao.
Import Qcd Qem.
Import extra.
Import option.
Import QbZ QaP Qcc Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QcC QdI Qc9 QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Q6j Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qcc QeJ Qau Qay Qbs QN QT QJ QU QG QaX QaT Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qay QNp Qb0x QaH QfG QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qay QU Qbs QhS QcYL QcYM QT QaH QJ Qab Qcd QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas Qau QhS Qab QN QT QJ Qaq QcC Qcd QaH QdI QG QY7 QcoS Q6j QNp Qb8 Qao Qcoc Qcod.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=exists bo arr pl rows n bs cell,YbT sys bo arr pl rows n bs cell/\YdS start sys bs arr/\ w2n bs+80<=w2n(YD bs) /\w2n cell+8<=w2n bs/\ (forall b pl0,reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl0 ->pl0=pl).
  Theorem Ylje {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Yb6O en ->exists x y,reached QG.entry_call start Yce x/\evaluate(start_call,x)=(None,y) /\ Yj en=Yj y/\reached Yce x Yb6O en/\clock en<=clock x/\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygi _ _ _ D P QG.entry_call start en Yb6O Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
unfold Yb6Q in N;apply bool_decide_spec in N;subst f.
assert(I:Yb6R p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygi _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6Y in T;subst q.
assert(S:u=v).
{ unfold YpM in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygi _ _ _ D2 P2 QG.entry_call start v YpM Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6Z in T;subst q;unfold Yce in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
split.
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Before]|exact Link]|exact Edge]. }
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E)end.
change(clock v-1<=clock x/\clock v-1<=clock v);lia.
Qed.
End QdtS.
Module QdtT.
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
Import Qoy QqP QEU Qcc Qas Qai1 QHK QjY Qc4 QavQ QaY Qan Qcb QG QN QT QJ QQ Qac QY Qai QU Qab Qah Qaw Qun Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy5:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Import Qaw7 QfQ Qb8 Qae Qchj QdB QaJ QjO.
Open Scope N_scope.
Import QrY QdDf QKM QNp QdV Qbx QQi QaX Qc2h Qc2g.
Theorem route_low input ctxt s0 k b out sys sc lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sc ->reached body sys YhS sc ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->QrY.Ydk start cell ->memory sc cell=memory sys cell.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit Spot.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YedA sys sc(proj1 Ms)Run)as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Way).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
set(ent:=set_locals ls(dec_clock mid))in*.
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Way))as Cr;change(clock sc<=clock post)in Cr.
assert(PostTime:lower<=clock post)by lia.
assert(Time:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;change(clock post<=clock mid-1)in T;lia).
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTB true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(YeAO start sys mid lower bo arr pl rows n bs cell M Base U P Time FreshSite Fresh S)as Prior.
pose proof S as((B0&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&buf&floor&Dir&Views&Address&Bound0&Buf&KeyEnd0&Block&Cell&Buffer&Key0).
destruct(YeDu start sys mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor M Base FreshSite U P TimeSys Fresh ltac:(lia)B0 Ix Dir Views Address(proj2 Bound0)Buf CellFit KeyEnd0 Block Cell Buffer Key0)as(tx&log&_&JournalName&Al&Early&BufFit&Group&Catalog).
pose proof(proj1 Bound0)as ArrFloor.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
destruct(YedB mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
assert(Visit:reached body sys ext_body ent).
{ eapply reached_child;[exact Mid|change(child_run Yy5 mid ext_body(set_locals ls(dec_clock mid)));apply bound_run with(rt:=rt);exact Ent]. }
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yig _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycup input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y7b start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx&hp2&key&j&owner&tab&_&_&_&_&_&StartLog&LogEnd&BoEnd&_).
pose proof Prior as(_&_&_&h&dir&parts2&records2&zones2&keybuf&top&_&_&_&_&_&KeyEarly&_).
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_&_&_&h0&dir&parts2&records2&zones2&keybuf&top&_&_&_&_&_&KeyEarly&_).
pose proof(YHL bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(YeE8 bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit)EntryCat Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables&_).
destruct PostTables as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Ranges).
assert(BsTop:w2n bs+80<=w2n h).
{ destruct(Ranges(n2w 88:word 64)(w2n bs+80-88)ltac:(left;do 5 right;split;reflexivity))as(_&_&E).
change(w2n(n2w 88:word 64))with 88 in E;lia. }
destruct(Y3y sys ready sc h Ms(path_mapped _ _ _ _ Ms Next)Hp High Next Way)as(msg&Name&Low&_&Keep0).
rewrite Keep0 by lia.
change(memory post cell=memory sys cell).
transitivity(memory mid cell).
- exact(Yk3u input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime Spot).
- destruct(Ytx start sys mid lower M Base FreshSite U P TimeSys Fresh)as(base&H&_&_&_&_&Keep).
pose proof(proj1 Spot)as SpLo.
assert(88<=w2n YG)by(vm_compute;discriminate).
pose proof S as(_&_&_&hs&dir1&parts1&records1&zones1&keybuf1&top1&Dir1&_&_&_&_&_&Reg1&_).
destruct(proj1 Reg1)as(p1&n1&Seg1&Lo1&Hi1).
pose proof(proj1(proj2(proj2(proj2 Dir1)))p1 n1 Seg1)as(_&_&End1).
pose proof(proj1 Dir1)as Hs;unfold Yn in H,Hs;rewrite H in Hs;injection Hs as<-.
apply Keep;lia.
Qed.
End QdtT.
Module QdtU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qau QJ QN QT QG Qaf QaX Qab Qbj Qa8.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QaoC Qai Qaf QJ QN Qau QG.
Import lemmas.
Import Qbnl Qbnn Qaf QbY Qbj Qb8 QT Qag Qfw Qai QJ QN Qau QG QaoC QdDq QdDr.
Open Scope N_scope.
Import QdDv Qdcu QddV QddY.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QddZ Qdsx Qdcu Qdcs Qag Quz Qba Qdt0 QcO.
Example system_pins:keeps_key(strlit "ws")past_start YaO=true/\keeps_key(strlit "bs")past_start YaO=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_code_from_low input ctxt s0 k b lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->beacon_entered b lower ->low_kept start cell b t ->code_db start t.
Proof.
intros D start U P Rb Rt W(sys&First&Time)Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ Rb)as C.
destruct code_pins as(_&Ws&_&Bs).
exact(code_after_beacon input ctxt s0 k b sys lower t cell D U P Rb First Time(YbJ _ _ _ _ Rt)(reached_byte_order _ _ _ _ Rt)W(proj2(Yai _ _ Ws _ _ _ _ C(proj1 system_pins)Rt)) (proj2(Yai _ _ Bs _ _ _ _ C(proj2 system_pins)Rt))Keep).
Qed.
End QdtU.
Module QdtV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qau QJ QN QT QG Qaf QaX Qab Qbj Qa8.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QU QaoC Qai Qaf QJ QN Qau QG.
Import lemmas.
Import Qbnl Qbnn Qaf QbY Qbj Qb8 QT Qag Qfw Qai QJ QY QN Qau QG QaoC QdDq QdDr.
Open Scope N_scope.
Import QdDv Qdcu QddV QddY.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QddZ Qdsx Qdcu Qdcs Qag Quz Qba Qdt0 QcO QdtT QdtU Qcc Qat Qay Q6j Qfv QdV Qcpy QcqC.
Theorem route_database input ctxt s0 k b sys sc p lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached YaO b body sys ->reached body sys YhS sc ->reached body sys YaA p ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sc ->w2n bs+80<=w2n(YD bs) ->YbT sys bo arr pl rows n bs cell -> (forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) ->code_db start sys ->code_db start p.
Proof.
intros D start B Pl R Route Rp U P T KeyLow Cat Keep Db.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ B)as C.
destruct code_pins as(_&W&_&G).
pose proof(reached_trans _ _ _ _ _ _ R Rp)as Bp.
refine(code_db_step start sys p Db(YbJ _ _ _ _ Rp)(reached_byte_order _ _ _ _ Rp)_ _ _).
- rewrite(proj2(Yai _ _ W _ _ _ _ C(proj1 system_pins)Bp)).
symmetry;exact(proj2(Yai _ _ W _ _ _ _ C(proj1 system_pins)R)).
- rewrite(proj2(Yai _ _ G _ _ _ _ C(proj2 system_pins)Bp)).
symmetry;exact(proj2(Yai _ _ G _ _ _ _ C(proj2 system_pins)R)).
- intros ws tab Ws Slot base len a(-> & ->)Inside;unfold YC in Inside.
destruct Db as(w&bs1&tab1&keys&nodes&ord&cap&stored&Ww&Bs&Link&Room&Low&Lo&Top&Gap&Index).
rewrite Ws in Ww;injection Ww as<-;rewrite Slot in Link;injection Link as<-.
pose proof(proj1(proj1 Cat))as Bsys;rewrite Bsys in Bs;injection Bs as<-.
pose proof Cat as(_&_&_&h&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyHigh&_).
destruct(YUY start sys body C0 eq_refl eq_refl(reached_trans _ _ _ _ _ _ B R))as(out&Out&Site).
rewrite Keep by lia.
exact(route_low input ctxt s0 k b out sys sc lower bs pl rows n bo arr a D B Pl Out Site U P T Route(Yj9A sys bo arr pl rows n bs cell a ltac:(lia)ltac:(lia)Cat)ltac:(lia) (QcqC.low_spot_up start tab a Low ltac:(lia))).
Qed.
End QdtV.
Module QdtW.
Import QaC QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac Qhf Qan Qag QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import QbG QbC QcX.
Import alignment.
Import Qj9 Qa9 QQf QAz Qdl QbU QZs QacC QER Qg7 QacG QacN QZU QhA QFK QcoG.
Theorem Yljf input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\YaW post bs tx msg fence first owns/\ (forall a,Yll dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YOK start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(QcoG.Yj1q input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
Import Qas.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFK QacN QacH QacG QacK Qmm Qace QhA Qlh QaC Qdl Qacc QbC Qau QbG QaT QMu Qa8 Qat Qa9 Qca Qao Qbm QaL QZ Qai QQ QG QaV QJ Qaf QN QT Qac QY Qah Qaw Qae Qab QU Qan Qaa Q2s QacC QZs QbU Qbb.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:YaW s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->Yl s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_)Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(Ybq _ _ _ _ _ Rows Member)as(pre&item&post&Where& ((_&Word) &_)).
change(Yl s msg 152=panSem.Word(Yq item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready&Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart(n2w 88)(w2n bs+80-88)(Yq item)88 Prefix(or_introl(conj eq_refl eq_refl)))as Sep.
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
Theorem delegation_low input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=panSem.Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) ->forall a,YOK start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(YaP _ _ _ _ At)as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h&old&fresh&warm&H&_&Max&BsFit&TxFit&Fence&Message&Header&_).
assert(Lo:112<=w2n bs)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
assert(Room:forall a,YOK start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,YOK start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,YOK start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,YOK start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)Prior Saved Root Ev Cells Fr Link Site(Room a A) (AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia))Ret Tm). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg Group Run)as[(_&Site&Ret)|(arm&key&stop&copied&last&Where&Rest&Frame&Key& (Al&Gap&Copy) &Gc&Next&Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=Yaj base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc(or_introl Prefix)Lo Field)).
set(observe:=fun(b:word 64)len=>b=n2w 88/\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart).
{ intros b len(-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(Yd7D copied last child tab key bs tx msg fence first owns observe Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Ranges Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yljf input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&_&_&CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(Yj arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:YC(n2w 88)(w2n bs+80-88)a).
{ unfold YC;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7X _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a(conj eq_refl eq_refl)Cell).
destruct Copy as(Before&_&Keep).
unfold Yn in Before,H;rewrite H in Before;injection Before as<-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFK Qbny QZU Q7l QND QDm QMu Qod QhA Qlh QkG Qmm QaC QZ QaL Qca Qao Qa9 QbG QbC Qat Qa8 Qai Qag QQ QG QaV QJ Qaf QN QT Qac QY Qah Qaw Qae Qau Qab Qan QU QpL QEC Qck Qaa Qcw.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem dispatch_low input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->forall a,YOK start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned.
destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(QcoG.Yj1q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word&Earlier).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split.
- rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yl;rewrite Obs;try assumption.
+right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(delegation_low input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(Yj ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End QdtW.
Module QdtX.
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
Import Qbj QQ QaH QfG QJ Qab Qaj Qfv QN Qbs.
Import Base.
Import words.
Import Qas QT Qbj QaM QaH QfG Qaf QJ Qab Qcd Qfv QN Qau QG Qba QaN Qbs QhS QQ QhD QcYL QcYM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import QFK.
Import QcY Qd1 QaH Qdcu Qdcs Qag Quz Qba Qat Qcd.
Lemma startup_db(start p s z x head:state 64 HostMemory.HostMemory)bs:mapped start ->reached QG.entry_call start YaA p ->reached QG.entry_call start Yce x ->reached QG.entry_call start driver head ->reached Yce x driver head ->evaluate(preparation,p)=(None,s) ->Yx z=Yx s ->evaluate(Yrg,z)=(None,x) ->FLOOKUP(globals p)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart -> (exists nib,FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib)) -> (forall a,YOK start bs a ->w2n a<scratchStart ->memory x a=memory p a) -> (forall a,w2n a+8<=scratchStart ->memory head a=memory x a) ->code_db start p ->code_db start head.
Proof.
intros M Rp Rx Rh XH Prep Same Store Bp Max(nib&Nib)Keep Head Db.
pose proof(YJ _ _(proj1 M)_ _ Rp)as Cp.
pose proof(YJ _ _(proj1 M)_ _ Rx)as Cx.
destruct(Ybm _ _ _ _ Store)as(_&Gs).
assert(G:globals x=globals s)by(rewrite Gs;exact(f_equal snd Same)).
destruct code_pins as(_&W&_&K).
refine(code_db_step start p head Db _ _ _ _ _).
- rewrite(YbJ _ _ _ _ Rh),(YbJ _ _ _ _ Rp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Rh),(reached_byte_order _ _ _ _ Rp);reflexivity.
- rewrite(proj2(Yai _ _ W Yce x driver head Cx ltac:(vm_compute;reflexivity)XH)),G.
exact(Yap _ _ W(preparation,p)Cp ltac:(vm_compute;reflexivity)_ _ Prep).
- rewrite(proj2(Yai _ _ K Yce x driver head Cx ltac:(vm_compute;reflexivity)XH)),G.
exact(Yap _ _ K(preparation,p)Cp ltac:(vm_compute;reflexivity)_ _ Prep).
- intros ws tab Ws Slot base len a(-> & ->)Inside;unfold YC in Inside.
destruct Db as(w&bs1&tab1&keys&nodes&ord&cap&stored&Ww&Bs&Link&Room& (Lo&Order&_) &_&_&Gap&Index).
rewrite Ws in Ww;injection Ww as<-;rewrite Slot in Link;injection Link as<-.
rewrite Bp in Bs;injection Bs as<-.
rewrite Head by lia;apply Keep;[|lia].
split;[lia|split;[lia|exists nib;split;[exact Nib|specialize(Order nib Nib);lia]]].
Qed.
End QdtX.
Module QdtY.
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
Import QaC QmC Qjo Qhc QDm QZ Qmm QxQ Qbj QaL QQ QaH Qdg QfG Qnh Qac Qbm QhA QJ Qab Qaj QZo Q5a Qfv QY QN Qae Qbs Qct.
Import Base.
Import words.
Import Qaw Qah Qac Q5a QkG QaC QmC Qjo Qhc QDm Qas QZ QT Qmm Qan Qbj QaM QaH Qa9 QfG Qnh Qai QJ QbX Qab Qcd Qfv QY QN Qau QG Qay Qae Qct QU QaI Qam Qaz Qap QhN QA0 Qca Qbm QaV QZo Qbs Qaa QhS QQ Qdg QxQ QhD QVq QcYL QcYM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import QdtW QFK.
Theorem Yljg input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(preparation,s)=(None,post) ->lower<=clock post ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx post ->Ya z(strlit "snapshot")snap ->reached QG.entry_call start Yce x ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->Yhv s msg te ->Ygt s msg bs ->Ydu s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=Ynn ws item bs pl rows n bo arr tx log builder fence first in Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya6 start ws ->Yb0 s tx ws item ->Ych s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall a,YOK start bs a ->w2n a<scratchStart ->memory x a=memory s a.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached YaA s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YB QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YA QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
  intros a Old Small.
assert(Ready:memory post a=memory s a).
{ destruct(YaB YE preparation s)as(work&W).
destruct(YCC s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- now rewrite(f_equal fst Data:memory post=memory s).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yl depth child 112=panSem.Word msg)by(unfold Yl;now rewrite Mem).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Record);[lia|reflexivity]).
destruct(YRE false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)as(dispatch&ended&val&Here&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(QZo.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Cdis&Pd).
pose proof(YicM s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(YDs s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YicF dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
assert(Args:Ygt dispatch msg bs)by(unfold Ygt,Yl in*;now rewrite Dt).
assert(Handle:Ydu dispatch child msg)by(unfold Ydu,Yl in*;now rewrite G,Dt).
assert(Slot:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:Yd9 child).
{ apply Ylw;rewrite<-(proj2 Mc);apply(Ycn dispatch child _ Mc Record); [lia|reflexivity|lia|reflexivity]. }
assert(Ord:YgG dispatch(child+n2w 168)%w).
{ apply(Yu1 start s depth dispatch lower child _ M(Yac _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaM,dispatch)))).
{ pose proof(YaP _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
pose proof(dispatch_low input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Site Prior Saved Done Cells Record Slot Handle Args Act Order Floor Ord Eval a Old)as Keep.
rewrite(f_equal fst Data:memory post=memory finish).
rewrite(f_equal(fun u:state 64 HostMemory.HostMemory=>memory u a)End:memory finish a=memory ended a).
now rewrite Keep,Dt. }
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd8P input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMO s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(YfH(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbQ _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
rewrite<-Ready,<-Mz;apply Keep;intro Eq;subst a.
rewrite Yo in Small by lia;lia.
Qed.
End QdtY.
Module QdtZ.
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
Import Qb8 QT Qcc Qai QJ QY QN QG Qk7.
Import words.
Import Qk7 Qbs QaH Qai.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Import QG QaA Qak QQ QY Qdm QaX Qaq Qac Qah QaT Qaw QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qcc Qau Qfw Qa8 QbL QpL Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qcc Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP QcY Qks Qjb Qgv.
Import ffi.
Import Qc4 QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe Qas Qcc Qau Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qaw Qab QbL QpL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qc4 QpL QaJ QNp QY2 Qb0x QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qaw Qas QaM QfG Qaf Qfv Qau QU Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qcc Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import QcV Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC Qaq QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qaf QIS QJk QG QdW Qb8 QaH QT QU QaA Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 Q8K QRo Q4E QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 Qdm QBa Qah Qaw Qfv QTP Qgb QbL QpL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qaf Qa4 QaR Qab QaA Qak QU.
Import Qao FrameIterationWork.
Import QY Qex Qag Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac Qaq.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QGD QaJ QcY Qgv QhS QIy QK9 Qjb QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qc4 Qfw QKF QEU QdB QDH QLw QaM Qdm QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 Qno Qd1 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qks Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 QcV Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Qaw.
Import Q7S QbRZ Qac Qah Qag QU.
Import QPa QPO Qoz Qaq Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW QaA Qab Qex QaX QT Qo3 Qaf QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qaf Qnw Qak QaA QpO QgU QaJ QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj Qab Qac Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qah Qaw QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q8f.
Import QcHv Qk7 Qiz QUT QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal QaX Qaq Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QcY.
Import QYL QZl.
Import QZB.
Import QZP Qjb QZ5 QUG Qvs Qak QcV Qac QaJ QeV QeB QdB Qab Qdm QdG QaP QT Qag QU Qcc QQ Qaf QJ QN QaA QEL Qau Qit Qas QG QY Qai QaT Qd1 Qks Qum Qno Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX Qcpa Qb1j QAo QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QeW QLJ QdW QNg Qc4 QbY Qrg Qmf QTs.
Import QQG Qcq9 QcqA QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QcV QaJ Qak QdG QbY Qrg Qmf Qc4 Qcc Qvs QCt QeV QwX Qiz Qcq5 Qcq6.
Import Qc4 QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe QdB Qq7 QJ Qaw QaJ Qai QQ QG QN QT Qaf Qac QeB.
Import Qcpi QsN Qcv5 QAo QPX Qcq4.
Import Qcc Qab QU Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy Qd1 QcY Qno ProtectedGlobal Qag Qks Qjb.
Import Qcpa Qb1j Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QUJ QzX Qtu Qic QTs Qk7 QdDv QdDY Qcpy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qdsx.
Section Block.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let root:=QG.entry_call.
Let lower:=high+1.
Hypothesis U0:YB root start high.
Hypothesis P0:YA root start high.
Hypothesis Seeds:YbR start high.
Hypothesis Txs:Yfx start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.
Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Local Lemma U:YB root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YA root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:YmE start lower.
Proof. exact(YwI input ctxt s0 k high D U0 P0 Seeds). Qed.
  Lemma transactions_low b bo arr pl rows n bs cell:reached root start YaO b ->Yk0 start bo pl bs cell ->YbT b bo arr pl rows n bs cell ->forall e last r,reached root start Yaf e ->evaluate(Yaf,e)=(Some(panSem.Return r),last) ->lower<=clock last ->low_count start b e bo arr pl rows n bs cell ->low_count start b last bo arr pl rows n bs cell.
Proof.
intros Rb Places Cat e last r A E T(C&L).
assert(Tp:YHJ start bo arr pl rows n bs cell)by exact(conj Places(ex_intro _ b(conj Rb Cat))).
split;[exact(Txs bo arr pl rows n bs cell e last r Tp A E T C)|].
exact(low_kept_trans start b e last cell L(TxLow bo arr pl rows n bs cell e last r Tp A E T C)).
Qed.
  Lemma request_entry_low b site caller f args:reached root start YaO b ->lreach YaO b site caller ->YN site f args ->lower<=clock caller ->mentions f YvV||mentions f Yu7=true ->mentions f YjV=false ->mentions f YCq=false ->mentions f YgI=false ->mentions f fresh_tx_call=false ->mentions f YrC=false ->mentions f Yet=false ->mentions f YHO=false ->mentions f YiM=false ->beacon_entered b lower/\exists w bo arr pl rows n bs cell,Yk3k s0 k b bo arr pl rows n bs cell/\reached YaO b request_site w/\ low_count start b w bo arr pl rows n bs cell/\lreach request_site w site caller.
Proof.
intros Rb L Here Time _ N1 N2 N3 N4 N5 N6 N7 N8.
change YaO with(Seq YjV Yon)in L.
destruct(YD3 _ _ _ _ _ _ _ L Here N1)as(t0&Run0&L0).
rewrite(proj1 history_prefix_shape)in L0.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L0 Here)as(v&Ev&Sh&L1).
destruct(YD3 _ _ _ _ _ _ _ L1 Here N2)as(h&Hash&L2).
change Yju with(Seq YgI YhV)in L2.
destruct(YD3 _ _ _ _ _ _ _ L2 Here N3)as(s&Hist&L3).
assert(Bh:reached YaO b Yju h).
{ change YaO with(Seq YjV Yon).
eapply reached_child;[|exact(seq_right_run _ _ _ _ Hash)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ Ev Sh)].
rewrite<-(proj1 history_prefix_shape);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run0)]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Bh)as Rh.
assert(Origin:exists hargs,QUT.history_cache_origin b h hargs).
{ destruct(YZD start h M ltac:(eapply reached_child;[exact Rh|change Yju with(Seq YgI YhV);apply seq_left_run]))as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
destruct history_call_is_system as(hargs&Args).
exists hargs;split;[exact Bh|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
destruct Origin as(hargs&Origin).
assert(Bs1:reached YaO b YhV s)by(eapply reached_child;[exact Bh|change Yju with(Seq YgI YhV);exact(seq_right_run _ _ _ _ Hist)]).
pose proof(reached_trans _ _ _ _ _ _ Rb Bs1)as At.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ L3))as Ts.
pose proof Hist as Hist1;rewrite(proj1(proj2 Origin))in Hist1.
destruct(YbM _ _ _ _ _ Hist1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick&Es).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Rh)Fn Look)as Eq;subst pc.
destruct(history_entry_low input ctxt s0 k high D U0 P0 Seeds BeaconLow b h hargs ls rt vs Rb Origin Rh Vals Look(YkA _ _ _ _ Hist1)rv mid Body ltac:(rewrite Es in Ts;change(clock caller<=clock mid)in Ts;lia))as(Rsys&Entered&bo&arr&pl&rows&n&bs&cell&Facts&Wcell&Bcell&_&Cm).
pose proof Facts as(Pl&Places&Sponge&Cat0).
pose proof(proj1(witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Wcell Bcell Entered))as Room.
pose proof Places as(b1&Rb1&_&_&Bsb&CSp&CellBs&SpPl&KeyLo&BlockLow).
pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
pose proof(Yac _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Cat:low_count start b s bo arr pl rows n bs cell).
{ rewrite Es;refine(low_count_frame start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo mid(set_locals(locals h)mid)_ eq_refl Cm).
exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)). }
pose proof(Yj7b start b s pl M Rb Pl At)as PlS.
  change YhV with(Seq panLang.Skip(Seq fresh_tx_call(Seq YrC YwK)))in L3.
destruct(YD3 _ _ _ _ _ _ _ L3 Here eq_refl)as(x&Sk&L4);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YD3 _ _ _ _ _ _ _ L4 Here N4)as(v1&Fresh&L5).
destruct(YD3 _ _ _ _ _ _ _ L5 Here N5)as(t&Anc&L6).
assert(B1:reached YaO b(Seq fresh_tx_call(Seq YrC YwK))s).
{ eapply reached_child;[exact Bs1|];change YhV with(Seq panLang.Skip(Seq fresh_tx_call(Seq YrC YwK)));apply seq_right_run;rewrite evaluate_eqn;reflexivity. }
assert(B2:reached YaO b(Seq YrC YwK)v1)by(eapply reached_child;[exact B1|exact(seq_right_run _ _ _ _ Fresh)]).
assert(B3:reached YaO b YwK t)by(eapply reached_child;[exact B2|exact(seq_right_run _ _ _ _ Anc)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B1)as R1;pose proof(reached_trans _ _ _ _ _ _ Rb B2)as R2;pose proof(reached_trans _ _ _ _ _ _ Rb B3)as R3.
assert(FreshAt:reached root start fresh_tx_call s)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(low_count_fresh start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo lower M B U P s v1 ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L5));lia)FreshAt Fresh Cat)as Cv.
pose proof(low_count_ancestor start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo v1 t(path_mapped _ _ _ _ M R2)Anc Cv)as Ct.
assert(PlT:Ya t(strlit "pl")pl).
{ unfold Ya in*;refine(eq_trans(YeN(strlit "pl")(YrC,v1)eq_refl _ _ Anc(or_introl eq_refl))_).
exact(eq_trans(YeN(strlit "pl")(fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))PlS). }
change(YwK)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yet YfC)))in L6,B3.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L6 Here)as(w1&E1&S1&L7).
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L7 Here)as(w2&E2&S2&L8).
assert(B4:reached YaO b(Seq Yet YfC)(set_var(strlit "i")w2(set_var(strlit "ptxs")w1 t))).
{ eapply reached_child;[eapply reached_child;[exact B3|exact(dec_run _ _ _ _ _ _ E1 S1)]|exact(dec_run _ _ _ _ _ _ E2 S2)]. }
set(en:=set_var(strlit "i")w2(set_var(strlit "ptxs")w1 t))in*.
pose proof(reached_trans _ _ _ _ _ _ Rb B4)as LoopAt.
assert(PlE:Ya en(strlit "pl")pl)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact PlT).
pose proof(low_count_frame start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo t en(path_mapped _ _ _ _ M R3)eq_refl Ct)as Cen.
destruct(YD3 _ _ _ _ _ _ _ L8 Here N6)as(fin&Run&L9).
assert(Loop:reached root start Yet en)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(B5:reached YaO b YfC fin)by(eapply reached_child;[exact B4|exact(seq_right_run _ _ _ _ Run)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B5)as RootF.
pose proof(low_count_transactions start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo lower M B U P en fin(transactions_low b bo arr pl rows n bs cell Rb Places Cat0)Loop Run ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L9));lia)Cen)as Cfin.
assert(PlF:Ya fin(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeN(strlit "pl")(Yet,en)eq_refl _ _ Run(or_introl eq_refl))PlE). }
change YfC with(Seq YHO(Seq panLang.Skip(Seq YiM(Seq panLang.Skip request_site))))in L9,B5.
destruct(YD3 _ _ _ _ _ _ _ L9 Here N7)as(u&SetIndex&L10).
assert(B6:reached YaO b(Seq panLang.Skip(Seq YiM(Seq panLang.Skip request_site)))u)by(eapply reached_child;[exact B5|exact(seq_right_run _ _ _ _ SetIndex)]).
pose proof(low_count_balance_index start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo fin u(path_mapped _ _ _ _ M RootF)SetIndex Cfin)as Cu.
assert(PlU:Ya u(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeN(strlit "pl")(YHO,fin)eq_refl _ _ SetIndex(or_introl eq_refl))PlF). }
destruct(YD3 _ _ _ _ _ _ _ L10 Here eq_refl)as(x&Sk&L11);rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(B7:reached YaO b(Seq YiM(Seq panLang.Skip request_site))u)by(eapply reached_child;[exact B6|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
destruct(YD3 _ _ _ _ _ _ _ L11 Here N8)as(w&Withdraw&L12).
assert(B8:reached YaO b(Seq panLang.Skip request_site)w)by(eapply reached_child;[exact B7|exact(seq_right_run _ _ _ _ Withdraw)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B7)as R7.
assert(Wroot:reached root start YiM u)by(eapply reached_child;[exact R7|apply seq_left_run]).
destruct(YehZ input ctxt s0 k b _ lower cell bs D Rb Rsys ltac:(pose proof(evaluate_clock _ _ _ _ Body);rewrite Es in Ts;change(clock caller<=clock mid)in Ts;lia)U P ltac:(destruct Places as(b2&Rb2&_&Wsb&_);pose proof(Yfo start b b2(proj1 M)Rb Rb2)as<-;exact Wsb)Bsb)as(_&_&nib&Nib&NibC).
assert(Tb:lower<=clock b)by(pose proof(Yay _ _ _ _ Bs1);lia).
destruct(Yn4 input ctxt s0 k b lower D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Nu:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ pose proof(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Rb) (eq_refl:keeps_key YaG Ytq YaO=true)B7))as K1.
pose proof(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Rb) (eq_refl:keeps_key YaG Ytq YaO=true)Bh))as K2.
pose proof(Yka input ctxt s0 k _ sysbody _ D Rsys(reached_root _ _))as K3.
change(FLOOKUP(globals h)YaG=FLOOKUP(globals(YcJ start))YaG)in K3.
rewrite K1,<-K2,K3;exact Nib. }
destruct Cu as((StateU&ZeroU) &LowU).
assert(Arr:w2n bs+80<=w2n arr)by(pose proof(proj1(proj1 StateU))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia).
destruct(Yj9t start u bo arr pl rows n bs cell Arr StateU)as(_&Cat48&Cat56).
destruct(Yj9E input ctxt s0 k u w lower bo arr pl rows n bs cell nib D U P Wroot Withdraw ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L12));lia)PlU CSp CellBs Nu Nib NibC SpPl(Order nib Nib)KeyLo Cat48 Cat56 StateU)as(Cw&Count&_).
assert(LowW:low_kept start cell b w).
{ refine(low_kept_trans start b u w cell LowU _);intros a Spot Le.
pose proof(proj1 Spot)as(SpA&NibA&_).
pose proof(low_spot_88 start a(proj1 Spot))as A88.
assert(BsArr:w2n bs+8<=w2n arr+128)by lia.
assert(BaseA:Yj7T start u bo arr pl rows n bs a).
{ split;[exact(Yj9A u bo arr pl rows n bs cell a ltac:(lia)ltac:(lia)(proj1(proj1 StateU)))|exact(proj2(proj1 StateU))]. }
exact(proj2(proj2(Yj7X input ctxt s0 k u w lower bo arr pl rows n bs a nib D U P Wroot Withdraw ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L12));lia)PlU SpA ltac:(lia)Nu(NibA nib Nib)SpPl(Order nib Nib)KeyLo Cat48 Cat56 BaseA))). }
destruct(YD3 _ _ _ _ _ _ _ L12 Here eq_refl)as(x&Sk&L13);rewrite evaluate_eqn in Sk;injection Sk as<-.
split;[exact Entered|];exists w,bo,arr,pl,rows,n,bs,cell;split;[exact Facts|split;[|split;[exact(conj(conj Cw(eq_trans Count ZeroU))LowW)|exact L13]]].
eapply reached_child;[exact B8|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
End Block.
End QdtZ.
Module Qdta.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qax Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY Qac QeV QeB QdB Qab Qbp QdG QeW QdW QaP QT QU Qmf QQ QJ QN QEL Qau Qit Qas QG QY Qa8 Qae QaT Qad Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7.
Import Qc3Q QdB Qc3S.
Import QaYk Qrg Qc3O QaZQ Qid QaY3 QeB Qc3P Qc3N.
Import Qaam.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qgy Qae Qad QaT QG QU Qax Qbp Qac QaX Qb8 QeV QdW QeW Qab QdG QaYQ QaYi Qmf Qc3A Qc37 Qc3C Qc3B Qc3E Qc3F Qc3G Qc3U QkC Qc7 Q6j Qc3b QqP Qc3T QQG QPX Qcq3 QrT.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Import Q6j QqP QwX Qc3b Qc3F QXe Qcq4 QPX Qcq3 QcO QdDy Qgy.
Import QdE0.
Theorem deposit_path_low(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell lg0 m0 top:let alloc:=DecCall(strlit "dep")One(strlit "alloc")[panLang.Const(n2w 8)]YhRJ in top<=w2n bo ->w2n bs+80<=w2n(YD bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start alloc s ->reached alloc s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached alloc s Ysu t/\reached Ysu t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj9i s t bo arr.
Proof.
intros alloc TopBo KeyLo Base M Site R Catalog;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycvt BlockAllocate(strlit "dep")[panLang.Const(n2w 8)]YhRJ s sys Ms eq_refl R)as(pc&ls&sh&value&fin&Ent&Body&At&Rest).
destruct Ent as(vs&Args&Look&Tick);change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms)in Look;change(YPp BlockAllocate)with(strlit "alloc")in Look;rewrite YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdX entry fin(n2w 8)(ValWord value)(proj1 Ms)eq_refl Body)as(hp&H&Grow&Hi&Eq&Mem&G)end;injection Eq as<-.
destruct Catalog as(Catalog&J0&W0).
pose proof Catalog as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(old&key&log&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s value)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
set(b:=set_var(strlit "dep")(ValWord value)(set_locals(locals s)fin))in*.
destruct(YhRK _ _ b sys Rest)as(A&R1).
destruct(YhRK _ _ _ sys R1)as(B&R2).
destruct(YhRK _ _ _ sys R2)as(C&R3).
lazymatch type of R3 with reached _ ?st _ _=>set(en:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site At)as E0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ E0 A)B)C)as E.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M E)).
assert(Inv:Yd32 s en value).
{ exists value,(n2w 0),(n2w 0),(Yab value(n2w 8)).
split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
destruct(Ycvn en sys QaYk.request_loop Ysu ltac:(discriminate)eq_refl Men R3)as(t&Run&Sub&Visit).
destruct(YhRH HostMemory.HostMemory s en t value Men Inv Run)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists t;split.
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ A(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ C Visit)))).
- split;[exact Sub|].
assert(Count:Yj9i s t bo arr).
{ intros limit(j&Small&State);exists j;split;[exact Small|].
apply(Yd33 s t bo arr j value next H State Frame);[destruct Bounds;lia| |].
- rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
- rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
split;[|exact Count].
destruct Frame as(Globals&Keep).
assert(Top:Yn t next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 value)by exact(Yj9h start s alloc M Base ltac:(vm_compute;reflexivity)Site value H).
split;[|split].
2:{ rewrite Globals,FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact J0]. }
2:{ intros a L Limit;exact(eq_trans(Keep a ltac:(lia))(W0 a L Limit)). }
apply(Yj9D start s t bo arr pl rows n bs cell value next Ms H Top).
+destruct Bounds;lia.
+intros _;exact Alv.
+exact KeyLo.
+rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
+rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
+intros a _ Below _;exact(Keep a Below).
+intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
+exact Catalog.
Qed.
Local Lemma through_request_decl(start:state 64 HostMemory.HostMemory)k sh expr q bo arr pl rows n bs cell lg0 m0 top:w2n bs+80<=w2n(YD bs) ->mapped start -> (forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached q s Ysu t/\reached Ysu t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj9i s t bo arr) ->forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->reached(Dec k sh expr q)s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached(Dec k sh expr q)s Ysu t/\reached Ysu t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj9i s t bo arr.
Proof.
intros KeyLo M Tail s sys At R Cat.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next(kept_state_frame start bo arr pl rows n bs cell lg0 m0 top KeyLo s(set_var k val s)(path_mapped _ _ _ _ M At)eq_refl Cat))as(t&To&Rest&Ct&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
Theorem request_deposit_low(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell lg0 m0 top:top<=w2n bo ->w2n bs+80<=w2n(YD bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start Yha s ->reached Yha s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached Yha s Ysu t/\reached Ysu t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj9i s t bo arr.
Proof.
intros TopBo KeyLo B M;revert s sys.
do 3(apply through_request_decl;[exact KeyLo|exact M|]).
intros s sys;apply(deposit_path_low start s sys bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo B M).
Qed.
Section RequestSuffix.
Local Abbreviation F:=HostMemory.HostMemory.
Context(start:state 64 F)(lower:N)(bo arr pl rows n bs cell lg0:word 64)(m0:word 64 ->word_lab 64)(top:N).
Hypothesis TopBo:top<=w2n bo.
Local Definition catalog(s:state 64 F):= (low_kept_state start bo arr pl rows n bs cell lg0 m0 top s).
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Hypothesis BlockLow:w2n(YD bs)<=w2n bo.
Hypothesis Base:base_addr start=n2w sourceBase.
Local Abbreviation counted s cap:=(Ysr s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;assert(M0:mapped s)by exact M;split;[exact(counted_same bo arr s t cap W G A B Count)|].
destruct Cat as(Cat&J0&W0);split;[|split;[now rewrite G|intros a L E;rewrite W;exact(W0 a L E)]].
pose proof Cat as(((_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_) &_) &_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
refine(Yj9D start s t bo arr pl rows n bs cell hp hp M H' ltac:(unfold Yn;now rewrite G) (conj(N.le_refl _)(proj2 Range)) (fun A=>A)KeyLo A B _ _ Cat).
- intros a _ _ _;now rewrite W.
- intros nm _;now rewrite G.
Qed.
Theorem request_suffix_low:mapped start ->w2n pl+64<=w2n bo -> (forall s sys,reached QG.entry_call start checked_body s ->reached checked_body s sysbody sys ->lower<=clock sys ->catalog s ->catalog sys) -> (forall cap s t rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->catalog s ->counted t cap/\catalog t) ->forall s sys,reached QG.entry_call start Ysu s ->reached Ysu s sysbody sys ->lower<=clock sys ->counted s 0 ->catalog s ->catalog sys.
Proof.
intros M Earlier Inside Returned.
assert(Stable:forall s t cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->inv s cap ->inv t cap).
{ intros s t cap W G A B I z Wz Gz Az Bz;apply I;congruence. }
assert(Checked:forall cap key args q,cap<=4 ->YhRM start lower inv catalog cap q ->YhRM start lower inv catalog cap(DecCall key One(strlit "process_checked_system_transaction")args q)).
{ intros cap key args q Bound Tail.
apply(YhRO start lower inv Stable M catalog _ _ _ _ _ _[(strlit "target",One)]checked_body One).
- vm_compute;reflexivity.
- intros s sys At Reach Cut I;exact(Inside s sys At Reach Cut(proj2(use_inv s cap I))).
- intros s ls sh t rv e _ _ At Run Cut I;destruct(use_inv e cap I)as(C&V).
destruct(Returned cap e t rv Bound At Run Cut C V)as(Ct&Vt).
exact(put_inv t cap(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))Ct Vt).
- exact Tail. }
assert(Guard:forall cap g args,cap<8 ->YhRL start lower inv cap(cap+1)(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)).
{ intros cap g args Bound s t At Run Cut I;destruct(use_inv s cap I)as(C&V).
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(put_inv t(cap+1)(YI _ _ _ _ Run Ms)).
- exact(YhQi s t bo arr cap g args Ms Bound C Run).
- exact(QdE0.guarded_append_kept start bo arr pl rows n bs cell lg0 m0 top KeyLo BlockLow Earlier TopBo s t cap g args Ms Bound C(Yj9h start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)At)V Run). }
assert(Tail:YhRM start lower inv catalog 0 Ysu).
{ repeat first[eapply(YhRN start lower inv M catalog);[discriminate|reflexivity|apply Guard;lia|] |apply Checked;[lia|]].
apply(YhRP start lower inv M catalog);reflexivity. }
intros s sys At Reach Cut C V;exact(Tail s sys At Reach Cut(put_inv s 0(path_mapped _ _ _ _ M At)C V)).
Qed.
End RequestSuffix.
Theorem request_body_low(start s sys:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell lg0 m0 top:top<=w2n bo ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)<=w2n bo ->base_addr start=n2w sourceBase ->mapped start ->w2n pl+64<=w2n bo -> (forall e dest,reached QG.entry_call start checked_body e ->reached checked_body e sysbody dest ->lower<=clock dest ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top e ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top dest) -> (forall cap e t rv,cap<=4 ->reached QG.entry_call start checked_body e ->evaluate(checked_body,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysr e bo arr cap ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top e ->Ysr t bo arr cap/\low_kept_state start bo arr pl rows n bs cell lg0 m0 top t) ->reached QG.entry_call start Yha s ->reached Yha s sysbody sys ->lower<=clock sys ->Ysr s bo arr 0 ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top sys.
Proof.
intros TopBo KeyLo BlockLow Base M Pl Inside Ret At Reach Cut C V.
destruct(request_deposit_low start s sys bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo Base M At Reach V)as(t&To&Rest&Cat&Count).
exact(request_suffix_low start lower bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo BlockLow Base M Pl Inside Ret t sys(reached_trans _ _ _ _ _ _ At To)Rest Cut(Count 0 C)Cat).
Qed.
End Qdta.
Module Qdtb.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qg4 QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qmf QQ Qc4 QJ QN QEL Qau Qit QaE QZ Qas QG QY Qa8 Qai QaT Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7.
Import Qc3Q QdB Qc3S.
Import QaYk Qrg Qc3O QaZQ Qid QaY3 QeB Qc3P.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qg4 Qah QaT QG Qaw QU Qac QaX Qb8 QeV QdW QeW Qab QdG Qc4 QaJ Qai QaYQ QaNR QaYi Qmf Qc3A Qc37 Qc3C Qc3B Qc3E Qc3G Qc3U QZ QkC Qc7 Q6j Qc3b QqP Qc3T QaE QQG QPX Qcq3 QrT.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Import Qk7 Qc3V Q6j QqP QaE QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QAo QdDx QdDy QdDu QrY.
Import QdE0 Qdta.
Theorem reached_request_low input ctxt s0 k high b s t bo arr pl rows n bs cell log top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->YjMw start(high+1) ->Yk0 start bo pl bs cell ->reached QG.entry_call start YaO b ->reached YaO b Yha s ->reached Yha s sysbody t ->high+1<=clock t ->top<=w2n bs ->Yk4K start top ->Yl s bo 64=panSem.Word(n2w 0) ->YnA start s bo arr pl rows n bs cell ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YnA start t bo arr pl rows n bs cell/\ forall a,QrY.Ydk start a ->w2n a+24<=top ->memory t a=memory s a.
Proof.
intros D start U0 P0 Seeds Inputs Places Rb0 Path Run Cut TopBs TopReady Zero State Log.
pose proof(YjMx input ctxt s0 k high D U0 P0 Seeds Inputs)as Systems.
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(Yfo start b b1(proj1 M)Rb0 Rb)as<-.
assert(U:YB QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YA QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yay _ _ _ _ Path);pose proof(Yay _ _ _ _ Run);lia).
destruct(Yn4 input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Geo:w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(Yo1 input ctxt s0 k out Yha s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
rewrite Log in J1;injection J1 as<-;exact(conj K1(conj K2 PlB)). }
destruct Geo as(G1&G2&G3).
pose(m0:=memory s).
assert(Ks:low_kept_state start bo arr pl rows n bs cell log m0 top s)by exact(conj State(conj Log(fun a _ _=>eq_refl))).
assert(Ext:forall e,reached QG.entry_call start checked_body e ->ext_keeps_state start bo arr pl rows n bs cell log m0 top e(high+1)).
{ intros e AtC x y w Direct Visit RunX CutX(Sx&Jx&Wx).
destruct(YUY start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(Yj9a input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell D Out Site U P SpPl Order Low KeyLo Direct Visit RunX CutX Sx)as(Sy&Ly).
split;[|exact Ly].
pose proof(path_mapped _ _ _ _ M AtC)as Me.
split;[exact Sy|split].
+destruct Direct as(mid&ls&rt&Fresh&Ent& ->).
refine(eq_trans(journal_run(Yh guestFn_ext_code_of)_ y _ _ ltac:(vm_compute;reflexivity)RunX)_).
*exact(proj1(path_mapped _ _ _ _ Me Visit)).
*change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(journal_run Qc4.fresh_tx_call e mid _(proj1 Me)ltac:(vm_compute;reflexivity)Fresh);exact Jx.
+destruct(YhRV start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yay _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj9Z start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
intros a L H;refine(eq_trans(checked_ext_keeps_low input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target log top D Out Site U P Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX Sx Jx TopBs a L H)(Wx a L H)).
}
refine((fun V:low_kept_state start bo arr pl rows n bs cell log m0 top t=>conj(proj1 V)(proj2(proj2 V)))_).
refine(request_body_low start s t(high+1)bo arr pl rows n bs cell log m0 top ltac:(lia)KeyLo ltac:(lia)Base M ltac:(lia)_ _ At Run Cut(YhRf s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks).
- intros e dest AtC PathC T C;exact(checked_prefix_kept start bo arr pl rows n bs cell log m0 top KeyLo e dest(high+1)M Base U P(Ext e AtC)AtC PathC T C).
- intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(low_checked_return_kept input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell log m0 top cap D KeyLo AtC RunC CutC U P(Ext e AtC)_ Ce Ke).
intros q g w Vq Eq Tq Cq(Sq&Jq&Wq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj9I input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
destruct(Inputs bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(_&Operand).
split;[|split;[exact Sg|split]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YPw g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(Yedo q bo arr idx Out))).
+rewrite(journal_run sysbody q g _(proj1(path_mapped _ _ _ _ M Rq))ltac:(vm_compute;reflexivity)Eq);exact Jq.
+intros a L H;exact(eq_trans(system_call_keeps_low input ctxt s0 k high D U0 P0 Seeds Inputs bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq top TopBs TopReady a L H)(Wq a L H)).
Qed.
End Qdtb.
Module Qdtc.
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
Import Qb8 QT Qai QJ QY QN QG Qk7.
Import words.
Import Qai1 Qk7 Qbs QaH Qay Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Import QG Qak QQ QY Qgy QaX Qaq Qac Qah QaT Qbp QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL QsJ Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe Qas Qav Qau Qay Qbs Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import Qay QaJ QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qay Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import Qay.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qbp Qah QkC Qaq QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qav QIS QJk QG QdW Qb8 QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 QBa Qah Qfv QTP Qgb QbL Qbp Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qay Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao FrameIterationWork.
Import QY Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac Qaq.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qbp Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw Qay QKF QEU QdB QDH QLw QaM Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 Qav.
Import Qeg.
Import Q7S QbRZ Qac Qah.
Import QPa QPO Qoz Qaq Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QpO QgU QaJ Qay QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj Qab Qac Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qay Qk7 Qiz QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qaq Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QaJ QeV QeB QdB Qab Qbp QdG QaP QT QQ QJ QN QEL Qau Qit Qas QG QY Qai QaT Qav Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QeW QdW QbY Qrg Qmf QTs.
Import QQG Qcq9 QG QJ QN QT QQ Qac QY Qah Qbp Qai QaJ Qak QdG QbY Qrg Qmf Qvs QCt QeV Qav QwX Qiz Qcq5 Qcq6.
Import QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe QdB Qq7 QJ QaJ Qai QQ QG QN QT Qac QeB.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import QcvI Qab Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu Qic QTs Qk7 QdDv QdDY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qdsx QdtZ Qdtb QdtU Qdcu QdE0 SiteTracker QdDY.
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Lemma count_request_entry_frame(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YD bs) ->mapped s ->reached request_site s sysbody sys ->count_state start s bo arr pl rows n bs cell ->exists en,reached request_site s Yha en/\reached Yha en sysbody sys/\count_state start en bo arr pl rows n bs cell/\memory en=memory s.
Proof.
intros KeyLo M R(Cat&Z);destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq YvV Yu7)in E;inversion E;subst.
- destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold YvV in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yha,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact In]|].
split;[exact Rest|split;[split;[|exact Z]|reflexivity]].
exact(Yj9J start u(set_locals ls(dec_clock u))bo arr pl rows n bs cell KeyLo M eq_refl Cat).
- pose proof(YaU _ _(proj1 header_excludes_system)Yu7 _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E)))eq_refl Next)as Bad;discriminate Bad.
Qed.
Lemma request_system_db input ctxt s0 k high b w sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->YjMw start(high+1) ->Yfx start(high+1) ->beacon_low_words start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaO b ->lreach YaO b request_site w ->reached request_site w sysbody sys ->high+1<=clock sys ->code_db start sys.
Proof.
intros D start U0 P0 Seeds Inputs Txs BeaconLow TxLow Rb L Path Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Tc:high+1<=clock w)by(pose proof(Yay _ _ _ _ Path);lia).
assert(L0:lreach YaO b YvV w)by(eapply lrs;[exact L|apply l_seql]).
assert(Here:YN YvV(strlit "process_general_purpose_requests")[])by(split;reflexivity).
destruct(QdtZ.request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b YvV w _[]Rb L0 Here Tc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))as(Entered&x&bo&arr&pl&rows&n&bs&cell& (_&Places&_) &Rw& (Cw&LowW) &Lw).
assert(w=x)as ->.
{ change request_site with(Seq YvV Yu7)in Lw.
destruct(lreach_seq _ _ _ _ _ _ _ Lw Here)as[A|(t&_&A)]; [exact(proj2(lreach_plain _ _ _ _ _ A))|pose proof(Yk3i _ _ _ _ _ _ A Here)as No;vm_compute in No;discriminate No]. }
pose proof Places as(b1&Rb1&_&Ws&Bsb&_&_&_&KeyLo&BlockLow).
pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
destruct(count_request_entry_frame start x sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Rw)Path Cw)as(en&Ren&Way& (Se&Ze) &Mem).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_) &_).
destruct(Qdsx.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bsb Entered)as(Room&Top).
destruct(reached_request_low input ctxt s0 k high b en sys bo arr pl rows n bs cell log(w2n cell+40)D U0 P0 Seeds Inputs Places Rb(reached_trans _ _ _ _ _ _ Rw Ren)Way Cut ltac:(lia)Top Ze Se Log)as(_&Keep).
assert(U:YB QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YA QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P Rb(reached_trans _ _ _ _ _ _ Rw Path)Ws Entered _).
intros a Spot Le;rewrite(Keep a(proj1 Spot)ltac:(lia)),Mem;exact(LowW a Spot Le).
Qed.
End Qdtc.
Module Qdtd.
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
Import Qb8 QT QJ QN QG.
Import words.
Import Qai1 Qbs QaH.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Import QG Qak QQ Qgy QaX Qac QaT Qbp QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL QpL QsJ Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import Qc4 QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas Qav Qau Qbs QN QT QJ QG QQ QaX Qac QaT Qab QbL QpL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import Qc4 QpL QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT QQ QaH Qac QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qbp QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qav QIS QJk QG QdW Qb8 QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qbp QpL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qbp Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qc4 Qfw QKF QEU QdB QDH QLw QaM Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel QHc.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 Qav.
Import Qeg.
Import Q7S QbRZ Qac.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QpO QgU QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qjl Qkj Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qbq QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qiz QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QeV QeB QdB Qab Qbp QdG QaP QT QQ QJ QN QEL Qau Qit Qas QG QaT Qav Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k QSO QeW QLJ QdW Qc4 QbY Qrg Qmf QTs.
Import QQG Qcq9 QG QJ QN QT QQ Qac Qbp Qak QdG QbY Qrg Qmf Qc4 Qvs QCt QeV Qav QwX Qiz Qcq5 Qcq6.
Import Qc4 QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe QdB Qq7 QJ QQ QG QN QT Qac QeB.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import Qab Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu QTs QdDv QdDY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import SiteTracker QeW QdG Qmf Qrg.
Section Routes.
Context(b sys:state 64 HostMemory.HostMemory).
Local Abbreviation body0:=(Yh guestFn_process_unchecked_system_transaction).
Definition branches:=memory sys=memory b \/ (exists h,reached YaO b Yju h/\ reached Yju h body0 sys/\ memory sys=memory h) \/exists w,lreach YaO b request_site w/\reached request_site w body0 sys.
Definition locates(p:prog 64):=forall s,mapped s ->lreach YaO b p s ->reached p s body0 sys ->branches.
Lemma Yljh p q:Seq p q<>body0 ->excludes_site YIR YXe p=true ->locates q ->locates(Seq p q).
Proof.
intros Diff No Continue s M L R.
destruct(Ycvn s sys p q Diff No M R)as(t&Run&Rt&At).
exact(Continue t(path_mapped _ _ _ _ M At)(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Run))Rt).
Qed.
Lemma Ylji key sh e q:locates q ->locates(Dec key sh e q).
Proof.
intros Continue s M L R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst;apply(Continue(set_var key val s));[exact M|eapply lrs;[exact L|apply l_dec;[assumption|reflexivity]]|exact Rest].
Qed.
Lemma call_to args q: (forall s,lreach YaO b(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q)s ->reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q)s body0 sys ->memory sys=memory s ->branches) ->locates q ->locates(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q).
Proof.
intros Here Continue s M L R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body0,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(part&z&CE&Body)];[discriminate Bad|].
inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(Here _ L R);lazymatch type of Body with reached _ ?en _ _=>rewrite<-(Yctp en sys(proj1 M)Body);reflexivity end.
- apply(Continue t);[eapply path_mapped;[exact M|eapply reached_child;[apply reached_root|exact E]]|eapply lrs;[exact L|apply l_seqr;assumption]|exact Rest].
Qed.
Lemma Yljj:locates Yju.
Proof.
change Yju with(Seq YgI YhV).
destruct history_call_is_system as(args&A);rewrite A.
apply call_to.
- intros h L R W;right;left;exists h;change Yju with(Seq YgI YhV);rewrite A;exact(conj(Yaa _ _ _ _ L)(conj R W)).
- change YhV with(Seq panLang.Skip(Seq Qc4.fresh_tx_call(Seq YrC YwK))).
do 3(apply Yljh;[discriminate|reflexivity|]).
change YwK with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yet YfC))).
do 2 apply Ylji.
change YfC with(Seq YHO(Seq panLang.Skip(Seq YiM(Seq panLang.Skip request_site)))).
do 5(apply Yljh;[discriminate|reflexivity|]).
intros w _ L R;right;right;exists w;auto.
Qed.
Lemma Yljk:mapped b ->reached YaO b body0 sys ->branches.
Proof.
intros M R.
change YaO with(Seq YjV Yon)in R.
rewrite(proj2 beacon_call_shape)in R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(part&z&CE&Body)];[discriminate Bad|].
inversion CE;subst.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body0,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
left;lazymatch type of Body with reached _ ?en _ _=>rewrite<-(Yctp en sys(proj1 M)Body);reflexivity end.
- assert(L:lreach YaO b Yon t).
{ change YaO with(Seq YjV Yon);rewrite(proj2 beacon_call_shape);eapply lrs;[apply lr0|apply l_seqr;assumption]. }
assert(H:locates Yon).
{ rewrite(proj1 history_prefix_shape);apply Ylji;apply Yljh;[discriminate|exact(proj1(proj2 history_prefix_shape))|exact Yljj]. }
apply(H t);[eapply path_mapped;[exact M|eapply reached_child;[apply reached_root|exact E]]|exact L|exact Rest].
Qed.
End Routes.
End Qdtd.
Module Qdte.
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
Import Qb8 QT Qai QJ QY QN QG Qk7.
Import words.
Import Qai1 Qk7 Qbs QaH Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QG QQ QY Qgy QaX Qac Qah QaT QeV Qhf QaJ QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qau Qfw Qa8 QbL QsJ Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QaRc QaRh QaYH Qabt.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe Qas Qau Qbs Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import QaJ QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP Qoo QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah QkC QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QdW Qb8 QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI Qwf.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 QBa Qah Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQ2 Q64 QcQQ QcQT Q8s QcQ3 Qiv QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import QY Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ Qac Qah.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qkj Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qs3 QgV QsT QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import QcXF.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH Qoo QoQ QcQ0 QpV QcQs Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q6j Q8f.
Import QcHv Qk7 Qiz QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal Qgy QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qac QaJ QeV QeB QdB Qab QdG QaP QT QQ QJ QN QEL Qau Qit Qas QG QY Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QwX QXe QPX Qcq4 Qtu QrT Q9k Qic QSO QeW QdW QNg QbY Qrg Qmf QTs.
Import QQG Qcq9 QG QJ QN QT QQ Qac QY Qah Qai QaJ QdG QbY Qrg Qmf Qvs QCt QeV QwX Qiz Qcq5 Qcq6.
Import QCt Qvs Q0S Qcq2 QcvB QcvD QctM QcO QdDc QdDd QdDe QdB Qq7 QJ QaJ Qai QQ QG QN QT Qac QeB.
Import Qcpi QsN Qcv5 QPX Qcq4.
Import Qab Qa8 QaT Qau QdDs.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu Qic QTs Qk7 QdDt QdDv QdDY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QddZ QcO QNg Qdcu Qdsx QdtU Qdsy Qdtc Qdtd QdDt.
Theorem system_database input ctxt s0 k high b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yfx start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaO b ->reached YaO b sysbody sys ->high+1<=clock sys ->code_db start sys.
Proof.
intros D start U0 P0 Seeds Txs TxLow B R Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YB QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R0 Call Entry T A0;exact(U0 p st f args bd ls sh Full R0 Call Entry ltac:(lia)A0). }
assert(P:YA QG.entry_call start(high+1)).
{ intros tag st scratch frame R0 T X Y;exact(P0 tag st scratch frame R0 ltac:(lia)X Y). }
destruct(YlNB input ctxt s0 k b sys(high+1)D U P B R Time)as(cell&bs&lo&hi&_&Ws&_).
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as Beacon.
destruct(Yljk b sys(path_mapped _ _ _ _ M B)R)as[Same|[(h&Bh&Hs&W)|(w&L&Path)]].
- refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P B R Ws(ex_intro _ sys(conj R Time))_).
intros a _ _;now rewrite Same.
- pose proof(reached_trans _ _ _ _ _ _ B Bh)as Rh.
assert(Rc:reached QG.entry_call start YgI h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq YgI YhV)h YgI h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YZD start h M Rc)as(b1&ret&B1&Run&_&FrameH&Th&_).
pose proof(Yfo start b b1(proj1 M)B B1)as<-.
assert(TH:high+1<=clock h)by(pose proof(Yay _ _ _ _ Hs);lia).
destruct(Qdsx.beacon_return input ctxt s0 k high D Beacon b ret cell B Ws Run ltac:(lia))as(Entered&Keep).
refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P B R Ws Entered _).
intros a Spot Le;rewrite W,<-(Keep a Spot Le);exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)FrameH).
- exact(request_system_db input ctxt s0 k high b w sys D U0 P0 Seeds(Yk4I input ctxt s0 k high D U0 P0 Seeds)Txs Beacon TxLow B L Path Time).
Qed.
End Qdte.
Module Qdtf.
Import QdB Qms QcCo QcoO QcoP Qbs QaH Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QG Qaj Qam QY Qbx Qgy Qg4 QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ Qan Qhf QaJ QbY Qb8 QdW Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ QsR Qfv QfG QhN QaG Qao.
Import QVq Qd7 Qem.
Import extra.
Import option.
Import QbZ QaP Qcc Qas Qt8.
Import SiteTracker QaN QaI.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QvO.
Import QTP Q6j Qaa QaN QaI Qam QcCo QcoC QhN QVq QYy Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qcc Qbx QeJ Qau Qay Qbs QN QT QJ QU QG QY QaX Qac QaT Qaw Qan Qab QbL QsJ QsR.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qay QaJ QNp QY2 Qb0x QZ QaH QfG Qac QJ Qab Qaj Qfv QY QN Qbs.
Import Base.
Import Qaw Qas QZ Qan QaM QfG Qfv Qau Qay QU QaI Qam QaN QhN Qbs QhS QVq QcYL QcYM QT Qaa QaG QaH Qac Qd7 QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas QZ QaG Qd7 Qau QhS Qab QN QT QJ QaH QG Qaj QY7 QcoS Q6j Qaa QaN QaI Qam QcoC QhN QVq QYy QNp Qb8 Qao QcCo Qcoc QjS Qcod.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=exists bo arr pl rows n bs cell,YbT sys bo arr pl rows n bs cell/\YdS start sys bs arr/\ w2n bs+80<=w2n(YD bs) /\w2n cell+8<=w2n bs/\ (forall b pl0,reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl0 ->pl0=pl).
  Import Qaa.
Import QhN Qhz QtJ Qoa QY.
Import QaJ Qbx Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QhS QaM QaX QZ Qa3 Qa6 Qaj Qam Qbb QbL QaN QaI Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk Qam QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qaa Qaj Qab QaH QG.
Import SourceSemantics.
Import QaI QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS QaN QaI Qdu QY QzD Qbx QcT0 Qac Qa3 Qd7 QcE Qb7 Qaw QU Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import Qcy4 QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdsM QcL Qdk QeT Qb7 QcE QbS.
Import Qdsv Qdsw QdtI Qdcs QdtJ QdtL QdtK QdDv QdtM QdtP QdtR QdtS QY7 QcyB QeT QdFY QdBI QdBX Qds0 QjS Qfv QaH QcO QdtV QdtX QdtY Qdte Qdt1 QdI0 QcpT QAo Qdsx QTz.
Theorem first_heads_database:first_heads_code.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YeF process_database)))).
intros input ctxt s0 k(D&Facts& ((Transfer&Meter) &Runs&_) &Db)start head At Time Open.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6 start M Base(Yf7 start(proj1 M)Sites))as(U0&P0).
destruct(Ycm QG.entry_call start 0 U0 P0)as(U1&P1).
destruct(Ycm QG.entry_call start(0+1)U1 P1)as(U&P).
destruct(Meter 0 U1 P1)as(((_&_&Later) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds& (Systems&Txs&Rest&_) &_) &_).
assert(Seeds2:YbR start(1+1))by(intros high H;apply Seeds;lia).
pose proof(Yay _ _ _ _ At)as Tk;change(clock head<=k)in Tk.
destruct(Meter 1 U P)as(((Prior&_) &Cuts2) &_).
destruct(Cuts2 ltac:(change(1<=k);lia))as(_&Setters&Auth&_).
destruct(Ylje start head(proj1 M)At)as(x&y&Rx&Run&Eq&XH&Tx&Ty).
destruct(Yj2H input ctxt s0 k x 2 D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs0& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]].
- exact(created_launch_database input ctxt s0 k 1 x y p head msg D U P Seeds2 Systems Txs Rest Setters Auth(Transfer 2 U P)At Rx Run Eq ltac:(lia)Time C XH Db).
- exact(ordinary_launch_database input ctxt s0 k 1 x y p head msg D U P Seeds2 Systems Txs Rest Setters Auth(Transfer 2 U P)At Rx Run Eq ltac:(lia)Time I XH Db).
- set(lower:=2:N).
assert(L:lower<=clock head)by exact Time.
clear Base.
destruct(Runs 0(N.le_0_l _)U1 P1)as(_&Work0).
destruct(Runs 1 ltac:(change(1<=k);lia)U P)as(Returns&_).
pose proof(Qdt1.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U P Seeds2 Prior Returns Work0)as TxLow.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
destruct(Yecs input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdH _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yay _ _ _ _ Child)as Tps.
destruct(YkJi input ctxt s0 k 1 sys D U P Systems Txs Rs ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
destruct(Yj6Z input ctxt s0 k sys lower D U P Rs ltac:(lia))as(b&first0&B&F0&Frame0&_&Cases0).
assert(Bsys:reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct Cases0 as[<-|(rv&mid&t0&_&_&_&Tail&Path)];[exact F0|].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(reached_trans _ _ _ _ _ _ Tail Path). }
pose proof(Yay _ _ _ _ Bsys)as Tbs.
destruct(Yn4 input ctxt s0 k b lower D U P ltac:(lia)B)as(pl0&_&_&_&_&_&_&Pl0&_).
pose proof(Paid b pl0 B Pl0)as ->.
pose proof(system_database input ctxt s0 k 1 b sys D U1 P1 Seeds Txs TxLow B Bsys ltac:(lia))as Ds.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yl in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(Yljg input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)D Rs Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Handle Group(conj Lo EndTx)ltac:(lia)Bs Work Cached Pl(fun b len Seg=>proj1(Gap b len Seg)) (Prefix(n2w 0)ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as KeepLow.
destruct(Ycm QG.entry_call start 2 U P)as(Ua&Pa).
assert(ActiveQuiet:YF x child/\Ykt x child).
{ destruct(YUY start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(Yj1l input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&TLow&THigh&Field&Word).
destruct(Yhh8 input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd8P input ctxt s0 k lower p D Ua Pa PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMO p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMO p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfH(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gz;exact Key).
destruct(YbQ _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybm _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
split;[unfold YF;rewrite Gs,Gz;exact KeyEv|].
apply(Yj2i x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(Yl s child 112);[|exact Ks].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yl s msg 136);[|exact Flag].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(YdDw y head _ Dy);change(Yx(Yj head)=Yx y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active&Quiet).
pose proof(Yj27 input ctxt s0 k lower x y head child D Ua Pa Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
pose proof Group as(hpG& ? & ? & ? &HpG&_&MaxG&BTG&TFG&FMG&MFG&FHG&Bp&_).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(route_database input ctxt s0 k b sys sc p lower bs pl rows n bo arr cell D B Pl0 Bsys Rsc Child U P ltac:(lia)Lo Cat KeepP Ds)as Dp.
pose proof Work as(_&_&_&nib&Nib&_).
exact(startup_db start p s z x head bs M Rp Rx At XH Prep Same Store Bp ltac:(lia) (ex_intro _ nib Nib)KeepLow HeadLow Dp).
Qed.
End Qdtf.
Module Qdtg.
Import QMg QtQ QCz Qzh QZ Qat.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QhU Qag Qaf QY QIN.
Import QWd QYs.
Import QnI QdB QFr QtQ.
Import Qcb QcY QbX QqU Qer QRR QCL QuB Qcz QbV QYa QQX QN6 Qnq QBv QcD Qln QWW QVZ QBB Qsg Qlt QAN Qzh QXX QAd Qa8 QcA QMg QlL QMJ QUZ QCz QaC QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QnO Qai QJ Qab QHB QaQ QN Qat QG Qay Qxk QvH QtF Qxc QfQ Qd3 QJ4 Qcy Qau QZ QaT QU QYQ Qbi QeP Q7g QVb Qd1.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXH Qd2f Qd2s QcnN QcnM.
  Import QiD Qd33 QdIb QdIf.
Theorem scan_outer_origin input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(YdE arr)item p k \/Q p k in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqO reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydg u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybs b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybw=Some(ValWord buf) ->FLOOKUP(globals b)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbI b msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock mid ->YjK b bs tx buf arr ->Ye7 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya6 start ws ->YbG b msg ->Yj b=Yj en ->Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlC en dir ->Yaz en ws item ->YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->96<=w2n stop-w2n packet ->Yom tailfin en tx packet ->YCZ item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,mid) ->reached Ybs b YbB mid ->let High:=YdL(YdE arr)item in Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfh owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YPg arr buf tx packet msg c len) ->Yav Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjZ b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->Yl mid tx 32=Yl b tx 32/\ exists h0 outer sources,Yh5 mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yde sources b n) /\ (forall p k,Yde sources p k ->w2n packet+96<=w2n p) /\ forall inner,reached YbB mid YgE inner ->lower<=clock inner -> (exists X,YhG inner h0 sources X) /\Ykb mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNq input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&SnapOuter&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yde sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnV tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)Ybs b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yed mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->YjZ b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjG bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yde sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(YnV tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcI tailfin h0(Yq r) (Yau r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YId mid bs tx msg fence first owns Q Src _ _).
- exact(Yixr mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yey mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdG mid dir(YnY Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(YxC mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yixq b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyF b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
split;[exact(proj1(proj2(proj2 SnapOuter)))|].
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|split;[intros p k J;exact(proj1(SrcSpan p k J))|]]].
assert(NibOrigin:FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Ykv input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YB6 pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YB6 pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfh owns lo bs arr buf a).
{ intros a J;refine(YiyH bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybw=Some(ValWord buf)).
{ rewrite(proj2(Yai _ _(proj1 builder_key_checks)Ybs b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya6 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya9 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjk0 mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjD;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End Qdtg.
Module Qdth.
Import QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ QZ Qaa Qat.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qa0.
Import QWd QYs Qct.
Import QdB QFr.
Import Qcb QcY QqU QRR QCL QYa QQX QN6 Qnq QBv QcD Qln QWW QVZ QBB Qsg Qlt QAN Qb2 QQF QXX Qa8.
Import QMJ QUZ.
Import QaC QeD Qas Qfy QbU Qan Qg8 QAG Qa9 Qai QaQ QG Qay QvH QtF Qxc Qd3 Qau QaT Qae QYQ QN QT QJ QaP Qcz QbV Qao QY Qab Qeg QeJ QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN Qaa QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QZ Qat.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaC QcD Qcb Qb2 QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QcY Qai QJ Qab QqU Qsg QQX QBv QRR QN6 QBB QCL Qlt QN Qau QG Qay QAN QvH QtF Qxc Qcz QbV Qae Qd3 QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QQF QXX Qa8 QMJ QdB Qct.
Import QFr QWd QUZ QYs QaT QUU Qtu Qfg Qsg QuC QY Qab Qae Qau Qb2 Qlt QeJ QO2 QIw Qcoh Qd0a QYQ QN6 QEX QaQ Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QvH QtF Qxc QiD Qfy QdIg.
  Import Qdtg.
Theorem builder_directory_floor packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,z) ->lower<=clock z ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbT sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjXU packet sys out en b bs pl rows n bo arr) ->YdS start en bs arr ->reached Ybs b YbB z ->exists tx msg fence first h0 outer sources, (forall h,Yn sys h ->w2n h<=w2n tx) /\ w2n tx+72<=w2n(Yq outer) /\Yh5 z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\forall p k,Yde sources p k ->owns p k) /\ (forall p k,Yde sources p k ->w2n tx+96<=w2n p) /\ forall inner,reached YbB z YgE inner ->lower<=clock inner -> (exists X,YhG inner h0 sources X) /\Ykb z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJX start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Yivv start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:Yb0 b hp ws item)by(change(Yb0(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(Yay _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YiwB start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key YiwC ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YNa _ _ _ Code Route key J).
exact(YNa _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yixd sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(YiwD start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybw=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybw=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixY sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yixe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yom tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y6r tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YiwK sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(Yixa sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y5i sys b(YBA sys en b AcOrigin(YEq en b Frame))Origin Pair0)as Pair.
destruct(Yixf sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdG b dir(YiS c l))by(intros c l[]).
assert(Limit0:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yp4 en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YUg item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Y0K sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgA pl bo a ->Yfh region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(Yy4 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YC p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfh;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YV3 sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(scan_outer_origin input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(OuterKept&h0&outer&sources&Dir0&Rt&High&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split].
{ apply(Name(Build_record_table 32 20 24 8));[unfold tx_rows;cbn[List.In];tauto|].
change(Yl b tx 32=panSem.Word(Yq outer));rewrite<-OuterKept;exact(proj2(proj1(proj2 Dir0))). }
split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|split;[intros p k J;pose proof(High p k J);lia|exact All]]].
Qed.
End Qdth.
