From Candidate Require Import ProofBatch0126 ProofBatch0096 ProofBatch0103 ProofBatch0099 ProofBatch0054 ProofBatch0075 ProofBatch0057 ProofBatch0000 ProofBatch0081 ProofBatch0016 ProofBatch0055 ProofBatch0027 ProofBatch0036 ProofBatch0058 ProofBatch0121 ProofBatch0045 ProofBatch0066 ProofBatch0023 ProofBatch0042 ProofBatch0077 ProofBatch0014 ProofBatch0065 ProofBatch0005 ProofBatch0128 ProofBatch0060 ProofBatch0123 ProofBatch0015 ProofBatch0079 ProofBatch0062 ProofBatch0047 ProofBatch0046 ProofBatch0013 ProofBatch0080 ProofBatch0004 ProofBatch0159 ProofBatch0097 ProofBatch0094 ProofBatch0084 ProofBatch0009 ProofBatch0022 ProofBatch0018 ProofBatch0089 ProofBatch0024 ProofBatch0124 ProofBatch0086 ProofBatch0098 ProofBatch0035 ProofBatch0037 ProofBatch0059 ProofBatch0019 ProofBatch0063 ProofBatch0067 ProofBatch0120 ProofBatch0122 ProofBatch0070 ProofBatch0074 ProofBatch0001 ProofBatch0083 ProofBatch0056 ProofBatch0072 ProofBatch0127 ProofBatch0158 ProofBatch0082 ProofBatch0155 ProofBatch0156 ProofBatch0110 ProofBatch0078 ProofBatch0092 ProofBatch0090 ProofBatch0003 ProofBatch0130 ProofBatch0148 ProofBatch0138 ProofBatch0076 ProofBatch0044 ProofBatch0146 ProofBatch0064 ProofBatch0106 ProofBatch0161 ProofBatch0129 ProofBatch0114 ProofBatch0091 ProofBatch0088 ProofBatch0118 ProofBatch0087 ProofBatch0053 ProofBatch0026 ProofBatch0093 ProofBatch0028 ProofBatch0006 ProofBatch0007 ProofBatch0020 ProofBatch0010 ProofBatch0095 ProofBatch0133 ProofBatch0105 ProofBatch0051 ProofBatch0073 ProofBatch0052 ProofBatch0043 ProofBatch0030 ProofBatch0061 ProofBatch0135 ProofBatch0144 ProofBatch0119 ProofBatch0154 ProofBatch0100 ProofBatch0102 ProofBatch0069 ProofBatch0157 ProofBatch0012 ProofBatch0109 ProofBatch0011 ProofBatch0160 ProofBatch0041 ProofBatch0025 ProofBatch0008 ProofBatch0040 ProofBatch0017 ProofBatch0039 ProofBatch0021 ProofBatch0152 ProofBatch0149 ProofBatch0034 ProofBatch0038 ProofBatch0029 ProofBatch0033 ProofBatch0071 ProofBatch0068 ProofBatch0049 ProofBatch0031 ProofBatch0050 ProofBatch0032 ProofBatch0131 ProofBatch0101 ProofBatch0107 ProofBatch0150 ProofBatch0132 ProofBatch0151 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0116 ProofBatch0134 ProofBatch0113 ProofBatch0085.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qder.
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

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qbv Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QTA QaC Qln.
Import Qci Qr1 QzH QjN Qkg QkI Qqi Qkb Qau QBF QaM QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qxl Qaj0 QaaD Qamf Ql0 Qbu Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp QjK Qi8 Qd9 Qbe Qxi QDc QEC QMK Q3R.
Open Scope N_scope.
Import ListNotations.
Import Q9Z Qa92 QaZb Qazp QyJ Qga QgS QPH Qbyf QbVw.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh(Yaz op))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let builder:=BuilderKeyBuffer buf in
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEo s tx ->
Ydp s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybm g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YZ1 cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Ya1d input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YagZ o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbU(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yei s h1 ev rec MG1 Ex)Before After
(Yej s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yaid s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(Ya69 input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(YaX5 cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(Ybjs input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.

assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYh h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbN _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(Yei pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YzH cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qder.

Module Qdes.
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
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z Qbyf QczQ Qder.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached Yz s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(YaSn s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnT s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaJ _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdes.

Module QdTK.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbEV QczQ QbIv QbjV Qbw4 Qbyt QN3 QLX Qbyf Qcem QczP.
Import Qam6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiL en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YasI en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yc3q en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->YiL z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag & Flag & Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YaHl p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YlW g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdTK.

Module QdTL.
Import byte.
Import QjY QTC QS3 Qiw QQS QHw QQi Qis Qqw Qd1.
Import Qbr Qbe QJn QJu QTX QNR Qht Qzu Qb4.
Import Qa6 Qc8 Qd7 QB0 Qs2 QS4 Qaq Qby Qnt QSL.
Import QMg QU2 QSG QQV QcW QiP QgB QoL QiX.
Import Qj4 QxG QyW QVc Qbo QSu QS8 QSv QVv QMx.
Import Quw QbF QC6 QTf QIs QWM Qof QWN QWO.
Import QWC QWP QaT Qwy QQU QSn Qbs QXq QV3.
Import QyV QNS Qmh Qa2 Qmn Qao QaJ QaF Qsh Qw4 QE0.
Import QIQ QX8 Q8a Qqi Qkw QRm Q8G Qsy QcQ MessageFields.
Import Qat Qa8 QeK Qa7 Qpu Qgb Qa0 QPY QzY QVd QEr.
Import QWL QSX QRK QFO QeH Qke QU1 QMa QKT QUV QXR QAZ.
Import Qvz Qnl Qj9 QFb QIz QbN QYg Qvj QYp QYU QYq QYr QXh.
Import Qn9 Ql4 QaP QkI QtN Qi8 QsY Qqs Qri QKj QxT.
Import QBe Qgg Qks Qov QRE QQG QoB Qaap QbP Qiq QTI.
Import QdK Qf9 QNg QTa QaM Qbu QbV QfI Qbw Qgk QaX.
Import QuE QbA QeT QPh QJw Qhw QO9 QnL Qv1 QhC QyJ QST.
Import QR1 Qkg Qbg Qgx Qte QVW Qxi QKD QUe QmP.
Import Qj3 Qbl Qjh.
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
Import QxE Qr2 Quj Qfq QoU Qkv Qsl Qy1 Qsv QAa Qzt.
Import Qzs QyK Qzw QIf Qmz QqV Qk4 QEk Qzj.
Import QgD QeR QdY QJC Qy4 QmO Qul Qgp QoQ.
Import Qum Qxz QuQ Qw2 QuI QfR QaA Qcj Qh8.
Import QdI Qqr Qag Qv0 QwT QtU Qp8 QnF QsC QjU.
Import QiS Quk Qs3 Qw5 Qxr Qvw QkL Qlr Qlv Qih.
Import QvV Qur QtQ QtY Qxc Quh QaG.
Import Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qlc Qae Qap Qjz Qf7 Qxm QoJ QlI.
Import Qky Qa3 Qhn Qfm QaY Qex Qcz Qep QaC Qlo QbG QaZ.
Import Qld QbH QmL Qjy QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec QyB QyD QuU QDO QDA Qsa.
Import Qnb Qsm QAd QC2 QFZ QyC Qnh QyL QnE QvD.
Import Qmk QwV QwJ QwE QwG QBg QaN Qaz Qto.
Import Qvp Quy Qve QaD Qvo Qvt QuW Qug Qvi QqP Qvh.
Import Qvs QU Qbp Qbj QoI QcL Qc6 QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qad Qnq Qtv.
Import Qbf Qqd Qrs Qan QtP Qj2 QjJ Qho Qbh Qsr Qgf.
Import Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg Qpz QcX.
Import Qcn QcF Qbk Qba QaB Qnz QcM Qdo QaU.
Import QlJ Qgt Qvb Qk6 QhR Qux QY QT Qah Qb1 Qdd Qcr.
Import Qeh Qeq Qel Qj7 QZ QmT Qko QaE Qph Qtu.
Import QjD Qqp QtT QbK QaV QbZ QaQ Qo6.
Import QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG.
Import QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU.
Import Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK.
Import Qam Qav QkO Qgj Qmp Qkm QvT QdA Qau QuX Qwo Qk8.
Import Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC.
Import QuD Qgd QvQ Qq5 QpU.
Import Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7.
Import QyQ QyR QAl QEo Qy6 Qzk QyM Qps Qmm Qqb.
Import QvW QoW QpE QiF QCN QcB Qot QzK QjQ QmW.
Import Qpg Qax Qc5 Qs7 Qgi Qgl QhM QkJ QjV QdC Qij.
Import Qdu QrO Qcy QGb QE1 QI0 QGk QII QC8.
Import Qlk QnK QFc QdM QiD QvZ Qf3 QeD Qb9 Qas.
Import QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai.
Import QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX.
Import QnA QaR QN QG Qet QpW Qv7 Qaw QoC Qar QB7 Qeu.
Import Qng QmD QwI Qeg QdN Ql0 QaW QEC QXH QTA QkZ.
Import QjR Qce QG2 QkW Qb8 QDc QjK QGx QE2.

Import QN3 QLX.
Open Scope N_scope.
Import ListNotations.
Import Q8b Qbyf QdTK QbVw.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yei x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeK h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YaJE b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qcr.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YvP input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(YaYg(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(YdN(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:YlW g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(Yam9(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeD input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdTL.

Module Qdet.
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
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z Qbyf QczQ Qder.
Import QaK Qa91 Q8b QbVw QdTL.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->eval s Yan=Some(ValWord(n2w(quiet_op b))) ->
reached Yz s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yei x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(Ya7I input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdet.

Module QdTM.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX Qbyf Qcem QczP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaN Qiq Qau Qf9 Qjv Qbu Qax QcL QXH QE3 Qke QAZ QEr QWL QDc QavG QczQ QczB.
Import Qam6.
 
Local Abbreviation creation_calls:=(YpU[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcN=Some Y22 /\
excludes_site(YpU[strlit "start_child"])(fun _=>true)(before_mark message_mark YcN)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaE message_mark YlE)(functions guestAst)=true /\
forallb(YaE message_mark Yjl)(functions guestAst)=true /\excludes_site message_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->
exists m,reached Yby g YcN m /\lreach YcN m c x.
Proof.
intros L Here.
pose proof(Yxl[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxl[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygs gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YaAt=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YaAt extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yby g0 ->lower<=clock x ->
lreach Yby g0 c x ->YJ c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m /\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(YpU[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcN _ g c x Cut Free
(Yxl[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y22 in Lv.
destruct(Yhi _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaH _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:Y7 v).
{ refine(YkX message_mark start v Y22 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmQ en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YTa in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdTM.

Module QdTN.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import Qbyf QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qcem QU Qak QDc Qlk Qb6U QaM Qbu Q9X Qri QaP Qat.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yug YjT.
Definition ca_body:=match YjT with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YpU[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)after_msg) /\
YjT=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some YjT /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(YaE dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(Yg5 _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Yl1 _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(Ydy en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(Yxl[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg YjT s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(Yc1o _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v YjT(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Yl1 _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(Ybc v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(Yg5 _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yg5 _ _ _ _ _ _ In Here No).
Qed.
End QdTN.

Module QdTO.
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
Import Qak QaX.
Import QaHA Qks Qb8 QbPF QKj QxT Qag Qbs.
Import QbeY.

Import QIQ QSu QS8 QSv QVv QMx QeD Qb9 Quw QT Qah Qdd Qcr Qj7 Qan QbF Qbg QaE QbK QbZ QC6 Qaf QWM Qof QWN QWO QWC QWP Qiv Qw4 QdY Qad Qbl QaT.

Import QdM Qv1.
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX QIz Qaa QN QkW QG QQG Qaz Qaw QoC Ql0 Qar Qbn1.
Import Qa9I QbeF Qa3 Qi8 QjK Qax Qao QdW QsK QDc QavG QXh QcnW Qb6J QX8 Qb6K Qb6L Qb6M Qb6N Qcec Q1c Q5k Qlk QnK Qwy QNS Qc5 QE0 Qsh QV3.
Open Scope N_scope.
Import ListNotations.
Import QakG QawA Qbyf Qcem QczP QdTN.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->QJ.entry_call w(strlit "start_child")Yabv p ls rt ->
(exists m,Ya w(strlit "cm")m /\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Entry(mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yhr w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(YaEr w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=YjA en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:YarK s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ync w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb2 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxl _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(Yg5 _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YfX s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y5d en0 z).
{ apply YbpZ;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YfX,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YfX Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:YiE z(strlit "csnap"::Yfw)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ycpq input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ycj7 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ycwa bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(Ycj6 cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:Yds cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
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
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya4 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdTO.

Module QdTP.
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
Import Qv1.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import Ql0 Qar.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM QoC Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi QDc Qaye QawA Qs7 Q1c Q5k Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Import QbZ QEC Qbyf QdTM QdTO Qau.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->Yl e=Yl a ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->Yjr a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Ye1 d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical[strlit "generic_create"](Ye1 d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qcr.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(Ycj5 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(Ycx6 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(YcjT cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdM a pre en bs tx Eq Spre))].
refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=Yabv)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdTP.

Module Qdeu.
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
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Open Scope N_scope.
Import Qbyf QdTP.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(Ye1 d)h ->Yl h=Yl s ->pairs_ok(Ye1 d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yjr s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(Yxf s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnT s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdeu.

Module QdTQ.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Module G1.
Definition msm_body:=Yh guestFn_pre_bls_g1_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g1_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g1_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaE pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ys8 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_g1_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(YkV name,s)=(None,t) ->False.
Proof.
unfold YkV;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(YkV name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(YkV name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold YkV in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(YXA _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yg5 _ _ _ _ _ _ L Here Free).
- unfold Ycv6 in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(YXA _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yg5 _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ Ya7k=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNp s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNp s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ Ya7k route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as -> by(rewrite(Qcr.entry_body s _ _ _ _ _ C En);reflexivity).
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
Example apart_closed:forallb(YaE pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ys8 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_g2_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(YkV name,s)=(None,t) ->False.
Proof.
unfold YkV;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(YkV name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(YkV name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold YkV in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(YXA _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yg5 _ _ _ _ _ _ L Here Free).
- unfold Ycv6 in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(YXA _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yg5 _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ Ya7k=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNp s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNp s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ Ya7k route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as -> by(rewrite(Qcr.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.

End G2.
End QdTQ.

Module QdTR.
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
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Local Opaque evaluate.
Import QczO.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a /\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw /\Ya s(strlit "q")q /\Ya s(strlit "r")r /\
w2n iw=i /\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals]in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r :Ya s(strlit "a")a ->Ya s(strlit "i")i ->
Ya s(strlit "r")r ->w2n i<64 ->w2n r<1000 ->
eval s Ya9z=Some(ValWord(n2w(YagM(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(YeWr _ _ _ A I Small)as Bit.
unfold Ya9z;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w(2*w2n r+b)))).
rewrite YcZP;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j :
j<64 -> division_state s a(N.succ j) ->evaluate(YaND,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw & q & r & A & B & I & Q & R & Index & Inv)Run.
destruct(Ya3 _ _ _ _ Run)as(u & Dec & Tail).
destruct(YcU _ _ _ _ Dec)as(iv & V & ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as <-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in *.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya3 _ _ _ _ Tail)as(z & Shift & Branch).
destruct(YcU _ _ _ _ Shift)as(rv & V & ->).
assert(Low:w2n r<d)by(destruct Inv as(? & _ & _ & L);exact L).
change(eval u Ya9z=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as <-;set(v:=YagM(w2n a)j(w2n r))in *.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in *.
assert(Fit:v<dimword 64)by(unfold v,YagM;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Ybxl,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Ybxl evaluate_body eval QAq.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya3 _ _ _ _ Branch)as(y & Sub & Write).
destruct(YcU _ _ _ _ Sub)as(rv & V & ->).
cbn[eval QAq.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as <-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in *.
destruct(YcU _ _ _ _ Write)as(val & V & ->).
change(eval y YbiU=Some val)in V.
rewrite(YdWA y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Ya6N;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End QdTR.

Module Qcen.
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
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Import Qcps Qhj QaX.
Local Opaque evaluate.
Import Qaaq QczO QdTR.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state d s a i ->evaluate(YacE,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn[YacE evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[YaUg eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(YaND,dec_clock s))as[res u]eqn:Body.
destruct(YcHT YaND eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(YarA,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0 & t3 & Init & B3 & _);injection Init as <-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq YacE YbwE,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(YacE,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)YacE eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D)as(Qu & Re).
rewrite evaluate_eqn in B3;cbn[YbwE evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn YaRL s)in E.
change YaRL with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End Qcen.

Module Qcoa.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import extra.
Import Qcen QbBY Qam6 Qnj Qi2 Qcv.
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qag Qcv.
Lemma division_preserves_frame {F} (s t:state 64 F)r d:
(d=160 \/ d=288 \/ d=1000) ->
code s=Yi ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Width C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
destruct Width as[-> | [-> | ->]];change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf6 no_reads YgZ(Seq YaRL YarA)ltac:(reflexivity)s t r C E).
Qed.
Lemma YfRk {F}(s mid:state 64 F)d n pc ls rt v:
(d=160 \/ d=288 \/ d=1000) ->code s=Yi ->
lookup_code(code s)(strlit "udivmod")[ValWord n;ValWord(n2w d)]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=Qcen.quotient_result d n /\Yx mid=Yx s.
Proof.
intros Width C Look Run.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width d ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ d Width C eq_refl Run)]end.
Qed.
Definition bytes(g:bool):N:=if g then 160 else 288.
Definition multiplier(g:bool):N:=if g then 12000 else 22500.
Definition discount(g:bool):N:=if g then 519 else 524.
Definition limit(g:bool):N:=if g then 4817 else 2544.
Lemma YjKp g n:
n<=2^32 ->
let k:=n / bytes g in
(128<k ->w2n(n2w(w2n(n2w(k*multiplier g*discount g):word 64)/1000):word 64)<=30002500) ->
k<=limit g.
Proof.
intros Size k Paid;destruct(N.le_gt_cases k 128)as[H|H];[destruct g;cbn[limit];lia|].
specialize(Paid ltac:(lia)).
assert(Small:k<=2^32)by(unfold k;destruct g;cbn[bytes];lia).
destruct g;cbn[multiplier discount limit]in *;rewrite !w2n_n2w in Paid;change(dimword 64)with 18446744073709551616 in Paid;rewrite !N.mod_small in Paid by lia;lia.
Qed.
End Qcoa.

Module Qdev.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import extra.
Import Qcen QbBY Qam6 Qnj Qi2 Qcv.
Import Qag Qcoa.
Import lemmas.
Import ListNotations.
Definition YeKq(g:bool):list(exp 64):=
[Panop Mul[Panop Mul[Var Local(strlit "k");panLang.Const(n2w(multiplier g))];Var Local(strlit "discount")];panLang.Const(n2w 1000)].
Lemma YiVg {F} g(s mid:state 64 F)k pc ls rt v:
code s=Yi ->Ya s(strlit "k")(n2w k) ->Ya s(strlit "discount")(n2w(discount g)) ->
QJ.entry_call s(strlit "udivmod")(YeKq g)pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=Qcen.quotient_result 1000(n2w(k*multiplier g*discount g)) /\Yx mid=Yx s.
Proof.
intros C K D(vs & Args & Look & _)Run.
cbn[YeKq extra.OPT_MMAP eval]in Args;rewrite K,D in Args.
change(Some[ValWord(((n2w k:word 64)*n2w(multiplier g))*n2w(discount g))%w;ValWord(n2w 1000)]=Some vs)in Args.
rewrite !word_mul_n2w in Args;injection Args as <-.
exact(YfRk s mid 1000 _ pc ls rt v ltac:(lia)C Look Run).
Qed.
End Qdev.

Module QdTS.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import extra.
Import Qcen QbBY Qam6 Qnj Qi2 Qcv.
Import asm.
Import lemmas.
Import Qcoa Qag Qcv.
Local Opaque evaluate Yi.
Definition Ydsk(g:bool):prog 64:=Yh(if g then guestFn_bls_g1_msm_discount else guestFn_bls_g2_msm_discount).
Definition YeoW(g:bool):=if g then strlit "bls_g1_msm_discount" else strlit "bls_g2_msm_discount".
Lemma Yiva {F} g(s t:state 64 F)k v:
Ya s(strlit "k")k ->128<w2n k ->
evaluate(Ydsk g,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w(discount g)).
Proof.
intros K Big E.
assert(Test:eval s(Cmp Lower(panLang.Const(n2w 128)) (Var Local(strlit "k")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 128:word 64))with 128;rewrite(proj2(N.ltb_lt _ _)Big);reflexivity. }
destruct g;unfold Ydsk,Yh in E;cbn[guestFn_bls_g1_msm_discount guestFn_bls_g2_msm_discount body]in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;
cbn[ValWord]in E;
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate;injection E as <- _;reflexivity.
Qed.
Lemma Yivb {F} g(s mid:state 64 F)k p ls rt v:
code s=Yi ->Ya s(strlit "k")k ->
entry_call s(YeoW g) [Var Local(strlit "k")]p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
Yx mid=Yx s /\(128<w2n k ->v=ValWord(n2w(discount g))).
Proof.
intros C K(vs & Args & Look & _)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(D:FLOOKUP Yi(YeoW g)=Some([(strlit "k",One)],(Ydsk g,One)))by(destruct g;vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>split;[exact(Yf6 no_reads YgZ(Ydsk g)ltac:(destruct g;reflexivity)en mid _ C Run)|intro H;exact(Yiva g en mid k v eq_refl H Run)]end.
Qed.
End QdTS.

Module QczR.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L QaUY Qalo.

Import QaM QJ QaZB QamD Qa3M Qak QN QaAJ.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import Qag Qcv.
Import Classical.
Import Qab.
Import Base Classical.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Qbyu Qbp QaUY QU QbvI.
Import Qlu.
Import QcZ Qap QiG QAz QY Qak MessageFields.
Import QbRu.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qav QaM Qdr QgZ QaX QJ Qrd.
Import Qlu QcZ Qab.
Import QaZB QamD QnX QaIC Qawg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0G Qb0L Qam6 Qnj Qi2 Qb64.
Import ListNotations.
Definition YgqE:exp 64:=RField 0(Var Local(strlit "gasq")).
Definition YawT:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[YgqE].
Lemma YlqD {F}(s t:state 64 F)ev gas q:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->
eval s YgqE=Some(ValWord q) -> evaluate(YawT,s)=(None,t) ->w2n q<=30002500.
Proof.
intros C V G Cap A Run.
unfold YawT in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Call & _).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
rewrite C,Yagr in Look;injection Look as <- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v & u & Loaded & _).
lazymatch type of Loaded with eval ?entry _=Some _ =>
pose proof(Y5U entry(Yfl(strlit "ev")64)_ v(Ydy entry _ ev 64 V)Loaded)as DM;
pose proof(YeC entry ev 64 gas V DM G)as Gas;
destruct(Y45 entry mid ev gas q ret V eq_refl Gas Call0)as(after & _ & Paid)
end.
lia.
Qed.
End QczR.

Module QcQx.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import extra.
Import Qcen QbBY Qam6 Qnj Qi2 Qcv.
Import Qag Qcoa.
Import lemmas.
Import ListNotations.
Import QY Qdev QdTS QczR Qlu QVs Qab.
Definition YbFh(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition YeoX g(q:prog 64):prog 64:=
DecCall(strlit "discount")One(YeoW g)[Var Local(strlit "k")]
(DecCall(strlit "gasq")(Comb[One;One])(strlit "udivmod")(YeKq g)(Seq YawT q)).
Lemma YhYW {F} g n(s u t:state 64 F)ev gas q:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->n<=2^32 ->
Ya s(strlit "k")(n2w(n/bytes g)) ->
caller_path YbFh(Seq YawT q)u(YeoX g q)s ->
evaluate(YawT,u)=(None,t) ->
Ya u(strlit "k")(n2w(n/bytes g)) /\n/bytes g<=limit g.
Proof.
intros M Ev Gas Cap Fit K P Paid.
pose proof(path_mapped _ _ _ _ M(YZY _ _ _ _ _ P _ _(reached_root _ _)))as Mu.
unfold YeoX in P.
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl P)as(pc & ls & rt & val & mid & En & Run & Next).
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl Next)as(pc' & ls' & rt' & v & fin & En' & Run' & Hit).
assert(Here:forall z:state 64 F,caller_path YbFh(Seq YawT q)u(Seq YawT q)z->u=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit)in Paid,Mu|-*.
split;[exact K|].
refine(YjKp g n Fit _);intro Large.
assert(Keq:w2n(n2w(n/bytes g):word 64)=n/bytes g).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;destruct g;cbn[bytes];lia]. }
destruct(Yivb g s mid _ pc ls rt val(proj1 M)K En Run)as[Keep D].
specialize(D ltac:(rewrite Keq;exact Large));subst val.
pose proof(YP _ _ _ _ Run ltac:(exact M))as Mm.
destruct(YiVg g(set_var(strlit "discount")(ValWord(n2w(discount g)))(set_locals(locals s)mid))fin(n/bytes g)pc' ls' rt' v(proj1 Mm)K eq_refl En' Run')as[Ans Keep'].
subst v.
unfold Yx in Keep,Keep';injection Keep as Mem Gl;injection Keep' as Mem' Gl'.
change(memory fin=memory mid)in Mem';change(globals fin=globals mid)in Gl'.
rewrite <-Gl,<-Gl' in Ev;unfold Yj in Gas;rewrite <-Mem,<-Mem' in Gas.
exact(YlqD _ t ev gas _(proj1 Mu)Ev Gas Cap eq_refl Paid).
Qed.
End QcQx.

Module Qcob.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L QaUY Qalo.

Import QaM QJ QaZB QamD Qa3M Qak QN QaAJ.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import Qag Qcv.
Import Classical.
Import Qab.
Import Base Classical.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Qbyu Qbp QaUY QU QbvI.
Import Qlu.
Import QcZ Qap QiG QAz QY Qak MessageFields.
Import QbRu.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qav QaM Qdr QgZ QaX QJ Qrd.
Import Qlu QcZ Qab.
Import QaZB QamD QnX QaIC Qawg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0G Qb0L Qam6 Qnj Qi2 Qb64.
Import ListNotations.
Import QcQx Qdev Qcoa QczR.
Definition msm(g:bool):prog 64:=Yh(if g then guestFn_pre_bls_g1_msm else guestFn_pre_bls_g2_msm).
Definition Yce4 g:prog 64:=match msm g with
|Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))))=>q
|_=>panLang.Skip end.
Definition at_count g:renv:=[(strlit "k",(0,limit g))].
Definition input_prefix g:prog 64:=
Dec(strlit "msg")One(panLang.Load One(Yfl(strlit "ev")112))
(Dec(strlit "n")One(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))
(Seq(If(Cmp asm.Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 10)))panLang.Skip)
(DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod")[Var Local(strlit "n");panLang.Const(n2w(bytes g))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "qr")))(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 10)))panLang.Skip)
(Dec(strlit "k")One(RField 0(Var Local(strlit "qr")))(YeoX g(Yce4 g))))))).
Lemma YkdF g:msm g=input_prefix g.
Proof. destruct g;reflexivity. Qed.
Lemma YiB5 {F} g(s caller t:state 64 F):mapped s->frame_values s->
caller_path YbFh(Seq YawT(Yce4 g))caller(msm g)s->
evaluate(YawT,caller)=(None,t)->knows caller(at_count g).
Proof.
intros Map(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap)P Paid.
rewrite YkdF in P;unfold input_prefix in P.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl P)as(v & Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(Y5U s(Yfl(strlit "ev")112)_ v(Ydy s _ ev _ Ev)Read).
pose proof(YeC s ev 112 msg Ev DM Msg)as M.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl NPath)as(v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(Y5U st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybc st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YbQd _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl D)as(pc & ls & rt & val & mid & En & Run & Next).
destruct En as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
destruct(YfRk(set_var(strlit "n")(ValWord n)st)mid(bytes g)n pc ls rt val ltac:(destruct g;cbn[bytes];lia) (proj1 Map)Look Run)as(-> & Keep).
pose proof(YbQd _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Yab0 _ _ _ ss _ _ ee _(n2w(w2n n/bytes g))eq_refl eq_refl B)as Hit end.
pose proof(YP _ _ _ _ Run ltac:(exact Map))as Mm.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite <-Gl in Ev.
unfold Yj in Gas;rewrite <-Mem in Gas.
lazymatch type of Hit with caller_path _ _ _ _ ?ss=>destruct(YhYW g(w2n n)ss caller t ev gas(Yce4 g)Mm Ev Gas Cap Fit eq_refl Hit Paid)as[K Small]end.
intros x a u A V;unfold at_count in A;cbn[rassoc]in A;destruct(YfA x(strlit "k"))as[->|];[|discriminate A];injection A as <-.
rewrite K in V;injection V as <-;apply inside_of;cbn[fst snd].
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;destruct g;cbn[limit]in Small;lia].
Qed.
End Qcob.

Module QdTT.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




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
Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qdu Qhn Qfm QbS Qcc.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qk5 QaK.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE QbQ Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 Qaj QuX QQ Qai Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import panSem.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC Qaj QQ.
Import Qij.
Import QaK Qdu Qa1 Qca QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Open Scope N_scope.
Import QII QnK.
Import QhR Qga QgS Qbh Qgx QGk QE1 QGx QrO Qa3 QN3 Qlk Q8b QE2 QC8 Qv7.
Import QamD QaZs Qbbq Qbs0 Qbyf Qbfm Qbvm Qdes Qdet Qdeu.
Import Qam6.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YlS 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YD in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YdYp x ev credit Act Pot)as Low.
split;[apply(Yrs x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybh,Yj in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Ye1 d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds YuI)).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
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
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "run_precompile"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Yxh(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart YU=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YlS 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YU h ->evaluate(YU,h)=(None,t) ->pairs_ok YU h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YlS 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ stopped_rounds All))).
intros input ctxt s0 r((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(YFV start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=Yi)by exact(Yny start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(Yw1(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YU h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Yny h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YcLW f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->forall e,reached YU s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YaAr 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YWp 3 _ _ _ _ At)(YYp 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YWp 3 _ _ _ _ He))as V.
exact V.
Qed.
End QdTT.

Module QcQy.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Definition fee_rate:N:=450000000000000.
Definition pair_plan:=Qbd1.take_cost trial_text(YOR,YRJ) (Row 400 "bls_pairing_exec" [top;(0,11184810);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(Qbd1.cost_good F trial_text(trial_text_ok F)).
split;[exact Y7l|exact Y95].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,11184810))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YOR YRJ 400(before_mark charge_cut blue_pair) [].
Import QaZs Qam6.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qb3.Ycm F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YOR YRJ 400(before_mark charge_cut blue_pair) []2329 s Y7l Y95 front_ok M(knows_none F s)r t k).
Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->knows s at_k->Yga fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption || first[exact Y7l|exact Y95]. }
exact(YaLx fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
Qed.
End QcQy.

Module QdTU.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L QaUY Qalo.

Import QaM QJ QaZB QamD Qa3M Qak QN QaAJ.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import Qag Qcv.
Import Classical.
Import Qab.
Import Base Classical.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Qbyu Qbp QaUY QU QbvI.
Import Qlu.
Import QcZ Qap QiG QAz QY Qak MessageFields.
Import QbRu.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qav QaM Qdr QgZ QaX QJ Qrd.
Import Qlu QcZ Qab.
Import QaZB QamD QnX QaIC Qawg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcQy Qa0G Qb0L Qam6 Qnj Qi2 Qb64.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->
globals caller=globals s /\ knows caller at_k.
Proof.
intros Map(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl P)as(v & Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(Y5U s(Yfl(strlit "ev")112)_ v(Ydy s _ ev _ Ev)Read).
pose proof(YeC s ev 112 msg Ev DM Msg)as M.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl NPath)as(v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(Y5U st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybc st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YbQd _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl D)as(pc & ls & rt & val & mid & En & Run & Next).
destruct(Qb0L.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> & Keep).
pose proof(YbQd _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Yab0 _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YfA x(strlit "k"))as[->|];[|discriminate A];injection A as <-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as <-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdTU.

Module Qdew.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QdTU QcQy Qam6 QdG QaH.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.

Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yga fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(YbFe _ _ _ _ cut_ok s)as[[BE BW]|(u & Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YMS fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last & Run & Gl).
destruct(YaQ YI charge_tail u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YZY _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,QiJ.room in *;rewrite Gl,Same in Paid;lia|].
unfold has_heap in *;rewrite <-Gl;exact G.
Qed.
End Qdew.

Module QdTV.
Import Base Classical.
Import panLang.
Import panSem.
Import QaM QJ Qay QaH QdG.
Open Scope N_scope.

Fixpoint before_mark(mark:prog 64->bool) (p:prog 64):prog 64:=
if mark p then Skip else match p with
| Dec k sh e b=>Dec k sh e(before_mark mark b)
| Seq a b=>Seq a(before_mark mark b)
| DecCall k sh f args b=>DecCall k sh f args(before_mark mark b)
| _=>p end.

Lemma before_target mark p:mark p=true -> before_mark mark p=Skip.
Proof. destruct p;intro H;cbn[before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
 
Lemma YkdH {F} mark target(u:state 64 F)p s :
caller_path mark target u p s ->
forall z,evaluate(before_mark mark p,s)=(None,z) ->globals u=globals z.
Proof.
intro Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|
k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros z E.
- rewrite(before_target _ _ On),evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity.
- cbn[before_mark]in E;rewrite Off in E.
assert(Test:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact Sh).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V,Test in E.
destruct(evaluate(before_mark mark b,_))as[r t]eqn:R;injection E as -> <-;exact(IH t eq_refl).
- cbn[before_mark]in E;rewrite Off,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,A in E;exact(IH z E).
- cbn[before_mark]in E;rewrite Off in E.
destruct Entry as(vs & Args & Look & Clock);apply N.eqb_neq in Clock.
assert(Shapes:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,Call,Shapes in E.
destruct(evaluate(before_mark mark q,_))as[r t]eqn:R;injection E as -> <-;exact(IH t eq_refl).
Qed.
End QdTV.

Module QcQz.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QcQx Qcob Qcoa QczR QaZs Qam6.
Definition YiFd(g:bool):=if g then "bls_g1_msm_exec" else "bls_g2_msm_exec".
Definition YdHa g:=Qbd1.take_cost trial_text(YOR,YRJ) (Row 400(YiFd g) [top;(0,limit g);top]).
Lemma YjKo g F:good F(YdHa g).
Proof.
unfold YdHa;apply(Qbd1.cost_good F trial_text(trial_text_ok F)).
split;[exact Y7l|exact Y95].
Qed.
Definition charge_tail g:=Seq YawT(Yce4 g).
Lemma cut_ok g:normal_tail YbFh(strlit "") (msm g)=Some(charge_tail g).
Proof. destruct g;reflexivity. Qed.
Definition tail_table g:=least curves(known(fst(YdHa g))(snd(YdHa g))).
Definition fee_rate:N:=1000000000000.
Definition paid_tail g:=tier fee_rate(tail_table g)no_loops 100(at_count g) (charge_tail g).
Definition paid_front g:=body_price YOR YRJ 400(before_mark YbFh(msm g)) [].

Import Qts QaT9.
Definition YcRx(g:bool):N:=if g then 4651 else 4653.
Lemma tail_ok g:paid_tail g=Some 123.
Proof. destruct g;vm_cast_no_check(eq_refl(Some 123)). Qed.
Lemma front_ok g:match paid_front g with Some o=>rc o=?YcRx g|None=>false end=true.
Proof. destruct g;vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine g {F}:@Qb3.Ycm F YI(before_mark YbFh(msm g)) (YcRx g).
Proof.
intros s r t k M;exact(body_from_known YOR YRJ 400(before_mark YbFh(msm g)) [] (YcRx g)s Y7l Y95(front_ok g)M(knows_none F s)r t k).
Qed.
Lemma debit_ok g:tier fee_rate(tail_table g)no_loops 100[]YawT=Some 36.
Proof. destruct g;vm_compute;reflexivity. Qed.
Local Opaque tier at_count.
Lemma priced_tail g {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(YawT,s)=(None,t)->knows s(at_count g))->Yga fee_rate s(charge_tail g)123.
Proof.
intros M H K;pose proof(YjKo g F)as[Env Rows].
assert(T:holds(charge_tail g)s(tail_table g)).
{ apply least_holds;apply fine_rows;apply known_ok;assumption || first[exact Y7l|exact Y95]. }
destruct(classic(exists u,evaluate(YawT,s)=(None,u)))as[(u & U)|No].
- specialize(K u U);pose proof(tail_ok g)as Fee;unfold paid_tail in Fee.
exact(YaLx fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat(charge_tail g) (at_count g)123 s Fee(reached_root _ _)M H K).
- change(Yga fee_rate s(Seq YawT(Yce4 g)) (1+(36+86))).
refine(Qts.at_seq _ _ _ _ _ _ _ _).
+ exact(YaLx fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat YawT[]36 s(debit_ok g)
(reached_child _ _ _ _ _ _(reached_root(Seq YawT(Yce4 g))s)(seq_left_run _ _ _))M H(knows_none F s)).
+ intros u U;exfalso;apply No;eauto.
Qed.
End QcQz.

Module Qdex.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import Qdew QdTV QcQx QczR Qcob QcQz Qam6 QdG QaH.

Lemma YgqG {F} g(s:state 64 F):mapped s->has_heap s->frame_values s->Yga fee_rate s(msm g)4775.
Proof.
intros M H V r t k E Nt W.
assert(Floor:floor_ok(before_mark YbFh(msm g))=true)by(destruct g;vm_compute;reflexivity).
assert(Cap:YcRx g<=4653)by(destruct g;cbn[YcRx];lia).
destruct(YbFe _ _ _ _(cut_ok g)s)as[[BE BW]|(u & Path)].
- refine(YMS fee_rate s _ 4775 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine g s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last & Run & Gl).
destruct(YaQ YI(charge_tail g)u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(front_fine g s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped(msm g)s(charge_tail g)u M(YZY _ _ _ _ _ Path(msm g)s(reached_root _ _)))as Mu.
pose proof(YkdH _ _ _ _ _ Path z PE)as Same.
destruct(Yip _ s z _ Floor M H PE eq_refl)as[Le Hu].
unfold has_heap in Hu;rewrite <-Same in Hu.
destruct(priced_tail g u Mu Hu(fun v=>YiB5 g s u v M V Path)r last j Run Nt J)as[Paid G].
pose proof(N.mul_le_mono_l _ _ fee_rate Le)as Bound.
split;[unfold owed,QiJ.room in *;rewrite Gl,Same in Paid;lia|].
unfold has_heap in *;rewrite <-Gl;exact G.
Qed.
End Qdex.

Module QczS.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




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
Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qdu Qhn Qfm QbS Qcc.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qk5 QaK.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE QbQ Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 Qaj QuX QQ Qai Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import panSem.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC Qaj QQ.
Import Qij.
Import QaK Qdu Qa1 Qca QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Open Scope N_scope.
Import QII QnK.
Import QhR Qga QgS Qbh Qgx QGk QE1 QGx QrO Qa3 QN3 Qlk Q8b QE2 QC8 Qv7.
Import QamD QaZs Qbbq Qbs0 Qbyf Qbfm Qbvm Qdes Qdet Qdeu.
Import Qam6.
Local Opaque evaluate Yi guestAst evaluate_decls.

Import Qao Qalo QdTQ Qcob Q5l QiJ Qlk.

Import ListNotations.
Definition YgqF {F} root(start:state 64 F):=forall g e,reached root start(msm g)e ->mapped e ->frame_values e.
Definition targets:=[strlit "run_precompile"].
Definition allows1 f:=negb(bool_decide(f=strlit "pre_bls_g1_msm")).
Lemma cut1:List.forallb(Yxh targets G1.pair_mark allows1) (functions guestAst)=true /\
excludes_site G1.pair_mark allows1 YU=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reach1 {F} (s:state 64 F):mapped s ->
(forall x,reached YU s YNp x ->mapped x ->frame_values x) ->
G1.pairs_ok YU s.
Proof.
intros M A e R.
destruct(Yw1 targets G1.pair_mark allows1(proj1 cut1)YU s _ _(proj1 M) (proj2 cut1)R G1.pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named,targets in N;cbn[List.existsb]in N;apply Bool.orb_true_iff in N as[N|N];[apply bool_decide_spec in N;subst f|discriminate].
pose proof(path_mapped _ _ _ _ M Ac)as My.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Eq:bodyof(strlit "run_precompile")=YNp)by(vm_compute;reflexivity).
rewrite Eq in Eb;subst b.
assert(At:reached YU s YNp(set_locals ls(dec_clock y))).
{ eapply reached_child;[exact Ac|];destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En. }
exact(G1.route_msm(set_locals ls(dec_clock y)) (proj1 My) (A _ At My)e Inside).
Qed.
Definition allows2 f:=negb(bool_decide(f=strlit "pre_bls_g2_msm")).
Lemma cut2:List.forallb(Yxh targets G2.pair_mark allows2) (functions guestAst)=true /\
excludes_site G2.pair_mark allows2 YU=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reach2 {F} (s:state 64 F):mapped s ->
(forall x,reached YU s YNp x ->mapped x ->frame_values x) ->
G2.pairs_ok YU s.
Proof.
intros M A e R.
destruct(Yw1 targets G2.pair_mark allows2(proj1 cut2)YU s _ _(proj1 M) (proj2 cut2)R G2.pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named,targets in N;cbn[List.existsb]in N;apply Bool.orb_true_iff in N as[N|N];[apply bool_decide_spec in N;subst f|discriminate].
pose proof(path_mapped _ _ _ _ M Ac)as My.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Eq:bodyof(strlit "run_precompile")=YNp)by(vm_compute;reflexivity).
rewrite Eq in Eb;subst b.
assert(At:reached YU s YNp(set_locals ls(dec_clock y))).
{ eapply reached_child;[exact Ac|];destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En. }
exact(G2.route_msm(set_locals ls(dec_clock y)) (proj1 My) (A _ At My)e Inside).
Qed.
Theorem YepN:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->YgqF YU s).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh QdTT.done_pairs_hold)).
intros input ctxt s0 k[(M & _)P]s t At Run g e R _.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct g;[exact(reach1 s Ms(P s t At Run)e R)|exact(reach2 s Ms(P s t At Run)e R)].
Qed.
End QczS.

Module QNZ.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF QaYj Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qdeq Qa0G QczN Qbye.

Definition lean_rate:N:=90000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YHg root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YPt root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yeg Yi8)sharp_rows.
Definition curves:rows_fun:=known YOR YRJ.
Definition digits:rows_fun:=least base_rows(known(fst Yavz) (snd Yavz)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YaLx lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n) ->Yfc lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yfc lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YeT:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yg1(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yg1(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yg1(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst Ybv3)(snd Ybv3)).
Lemma check_p256:Yg1(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:Yg1(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.


Lemma new_computed:Yg1(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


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
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Lemma base_hold:holds root start base_rows.
Proof. exact(YmZ root start Yi8 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YOR YRJ Y7l Y95)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Yavz).
{ exact(YcmP F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QczS.YgqF root start /\ forall s,reached root start blue_pair s->mapped s->Qam6.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Yfc lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YhP _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YhP _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YhP _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(YhP _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YcvO F))(proj2(YcvO F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(Q5l.YPG QcQz.fee_rate lean_rate s(Qcob.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Qdex.YgqG true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(Q5l.YPG QcQz.fee_rate lean_rate s(Qcob.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Qdex.YgqG false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YhP _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yfc lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ych lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded /\ forall s,reached root start Yqe s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ych lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (YhP _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YMS lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QNZ.

Module QbMf.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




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
Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qdu Qhn Qfm QbS Qcc.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qk5 QaK.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE QbQ Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 Qaj QuX QQ Qai Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import panSem.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC Qaj QQ.
Import Qij.
Import QaK Qdu Qa1 Qca QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Open Scope N_scope.
Import QII QnK.
Import QhR Qga QgS Qbh Qgx QGk QE1 QGx QrO Qa3 QN3 Qlk Q8b QE2 QC8 Qv7.
Import QamD QaZs Qbbq Qbs0 QaMy Qbfm Qbvm QbMc QbMd QbMe.
Import Qam6.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 


Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->QNZ.pairs_funded YU s).

Theorem done_pairs_hold:done_pairs.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ QczS.YepN Qb63.done_pairs_hold)Qazy.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End QbMf.

Module Q1d.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Lemma pre_entry {F} root(start:state 64 F)n:
Ych lean_rate root start run_body n ->
Yfc lean_rate root start(Ykb n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QQE.run_decl)). subst body.
exact(P s R M H).
Qed.
End Q1d.

Module QQx.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import QNZ.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Ych witness_rate root start p n ->
Ych lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yfq witness_rate root start(QnC.Ydb Yh9) ->
List.Forall(Yfc lean_rate root start)YV3.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Q1d Q4e QLq.
Definition split_rows price m:=YkZ lean_rate(known m sharp_rows)Yii 200 Y5b(YV3++Ya9g lean_rate m[Ykb price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)R ->
YID lean_rate m R split_all=Some n ->
Ych lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ(YYi lean_rate m R)split_all n a C Ia)as(j & Q & Le).
unfold YYi in Q.
destruct(walk_ok lean_rate _ Yii R root start A
(Yot root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yeg Yrg in YID lean_rate m(split_rows price m)split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaZ(Yeg Yrg)) [(dispatch_name,done_flat)]Ygf with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaZ(Yeg Yrg)) [(dispatch_name,done_flat)]Ygf=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:
Yfc lean_rate root start(Ykb price) ->
(let m:=Yeg gs in YID lean_rate m(split_rows price m)split_all=Some q) ->
List.Forall(Ycg root start)gs ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Ych lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _(YmZ _ _ _ G)_ Check).
unfold split_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Ya9g;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 YacJ[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yii(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yeg lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.

Import Qazy.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga lean_rate s YU price).
Theorem finished_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ Given QbMf.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k(((G & Pair) & Site & Union) & E & Logs & Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,done_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ Yrg pre_new done_flat(Q1d.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+(28+revert_exit_flat))eq_refl _).
refine(Yaq8 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
End QQx.

Module QaQe.
Import Base.
Import panLang.
Import panSem.
Import Qbbx QfX QaH.
Import List.
Import ListNotations.
Open Scope N_scope.

 
Section Walk.
Context {F:Type} (charge:prog 64->N) (p:prog 64) (frame:N->state 64 F)
(size terminal edge:N) (progress:N->N).
Local Definition at_index i fuel := set_clock fuel(frame i).
Variable advance : forall i fuel r t k,i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p(at_index i fuel)=Some k ->
k+progress i<=terminal \/ exists j fuel' h,j<size /\ fuel'<fuel /\
evaluate(p,at_index j fuel')=(r,t) /\ source_work charge p(at_index j fuel')=Some h /\ k+progress i<=edge+h+progress j.

Theorem Yjan fuel i r t k : i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p(at_index i fuel)=Some k -> k+progress i<=terminal+edge*size.
Proof.
intros small run good work.
assert(trace:forall f x h,x<size -> evaluate(p,at_index x f)=(r,t) ->
source_work charge p(at_index x f)=Some h -> exists path:list N,List.NoDup path /\
(forall y,List.In y path -> y<size /\ exists n,n<=f /\ evaluate(p,at_index y n)=(r,t)) /\
h+progress x<=terminal+edge*N.of_nat(List.length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E good W)as[stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path & unique & seen & cost).
exists(x::path);split.
+ constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n & nf & again)].
apply good. eapply(YbWf p(at_index x f)n r t);[cbn;lia|exact E|exact again].
+ split.
* intros a[<-|prev];[split;[exact fits|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[asize(n & nf & visit)];split;[exact asize|exists n;split;[lia|exact visit]].
* cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel i k small run work)as(path & unique & seen & cost).
set(all:=List.map N.of_nat(List.seq 0(N.to_nat size))).
assert(incl:List.incl path all).
{ intros j J;destruct(seen _ J)as[fit _];apply List.in_map_iff;exists(N.to_nat j);split;
[apply N2Nat.id|apply List.in_seq;lia]. }
pose proof(List.NoDup_incl_length unique incl)as limit.
unfold all in limit;rewrite List.length_map,List.length_seq in limit;nia.
Qed.
End Walk.
End QaQe.

Module Qdey.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.

Definition YaEd(n:N):=88+735*n.
Theorem YlbV F:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YaEd(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)YaCr eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
cbn[YaEd]in Hx,Hr.
destruct(N.eq_dec(w2n n)0)as[Z|Nz].
2:{ apply YcXP;intros;[apply Hx|apply Hr;[|exact I]];unfold YanV,Ybuz,YaIv,YaEd in *;lia. }
replace n with(n2w 0:word 64)in * by(rewrite <-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in *.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with |- goes _ _(While _ _) ?l _ ?c _ _ _ _=>
apply(YfE(fun e _ k=>e=l /\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after,YaEd;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after,YaEd;lia|apply Hr;[unfold after,YaEd;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal(n2w 0) (n2w _)then _ else _)<>_ |- _=>apply H;reflexivity end.
Qed.
End Qdey.

Module QaRw.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.

 
Import Qdey QaQe.
Definition walk_round(L:N):N:=240+735*L.
Definition walking pos node nibs(n:word 64):env:=[(strlit "pos",ValWord pos);(strlit "node",ValWord node);(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Section Walk.
Variable F:Type.
Lemma mpt_fail_lookup:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma mpt_fail_ok:@spec_ok F(strlit "mpt_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)mpt_fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_mpt_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Definition memeq_priced:spec:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YaEd(w2n n)|_=>0 end) (fun _ _=>True).
Definition node_table:specs:=[(strlit "memeq",memeq_priced);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact(YlbV F)|apply specs_cons;[exact mpt_fail_ok|apply specs_nil]]. Qed.

 
Lemma round_goes pos node nibs n w:w2n pos<=w2n n ->
goes node_table 40 YAY(walking pos node nibs n)w 0(fun k=>k<=walk_round(w2n n)) (fun _ _ k=>k<=walk_round(w2n n))
(fun l _ k=>k<=walk_round(w2n n) /\ordinaryDomain node /\exists pos' node',l=walking pos' node' nibs n /\w2n pos'<=w2n n /\k+735*w2n pos<=225+735*w2n pos') (fun _ _ k=>k<=walk_round(w2n n)).
Proof.
intro Le;unfold YAY,walking;cbn[snd YcEi Yh guestFn_trie_walk panLang.body];open_step;unfold node_table,memeq_priced;look.
all:unfold after,walk_round in *;tests.
all:try match goal with K:_<=YaEd(w2n ?x) |- _=>
assert(w2n x<=w2n n)by(first[match goal with Q:x=(_-_)%w |- _=>rewrite Q,sub_value by exact Le;lia end
|match goal with Q:w2n x<=w2n(_-_)%w |- _=>rewrite sub_value in Q by exact Le;lia end]);
unfold YaEd in * end.
all:try lia.
all:try match goal with D:ordinaryDomain ?a |- ordinaryDomain ?a=>exact D |D:ordinaryDomain(?a+n2w 0)%w |- ordinaryDomain ?a=>rewrite(proj1 WORD_ADD_0)in D;exact D end.
- eexists _,_;split;[reflexivity|];match goal with Q:w2n ?x<=w2n(_-_)%w |- _=>rewrite sub_value in Q by exact Le;pose proof(Ymv n);rewrite sum_value by lia;lia end.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n)by(intro Q;match goal with H:pos<>n |- _=>apply H end;rewrite <-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(Ymv n);rewrite YaL5 by lia;lia.
Qed.
Lemma round_facts(s t:state 64 F)pos node nibs n r k:mapped s ->env_is s(walking pos node nibs n) ->w2n pos<=w2n n ->
evaluate(YAY,s)=(r,t) ->r<>Some TimeOut ->source_work YI YAY s=Some k ->
k<=walk_round(w2n n) /\(r=None ->ordinaryDomain node /\exists pos' node',env_is t(walking pos' node' nibs n) /\w2n pos'<=w2n n /\k+735*w2n pos<=225+735*w2n pos').
Proof.
intros M E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok YAY s _ _ 0 _ _ _ _ M E(YNF F s) (round_goes pos node nibs n _ Le)r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try contradiction;try(split;[exact Out|discriminate]);
[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & El & _ & Q & D & p' & n' & -> & B)];
try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QaRw.

Module Qacy.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.

Import QaQe QaRw.
Section Walk.
Variable F:Type.
 
Definition placed(s:state 64 F)pos node:=YMR YT5 YPW(ValWord pos) (ValWord node)s.
Lemma placed_env s pos node nibs n:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is(placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,YMR in *;cbn[set_var set_locals locals]in U;rewrite !FLOOKUP_UPDATE in U.
cbn[assoc]in A;change YT5 with(strlit "node")in U;change YPW with(strlit "pos")in U.
destruct(YfA x(strlit "pos"))as[->|P];[destruct(decide _)as[Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(YfA x(strlit "node"))as[->|N0];[destruct(decide _);congruence|].
destruct(decide _)as[Q|_];[congruence|];destruct(decide _)as[Q|_];[congruence|].
exact(E x v u A U).
Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. congruence. Qed.
Section Loop.
Variable s:state 64 F.
Variables(nibs:panSem.v 64) (n:word 64).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While Y0w YAY).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work YI loop(set_clock f(placed s pos node))=Some k ->
k<=8+P \/ordinaryDomain node /\exists pos' node' f' h,w2n pos'<=L /\f'<f /\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\
source_work YI loop(set_clock f' (placed s pos' node'))=Some h /\k+735*w2n pos<=229+h+735*w2n pos'.
Proof.
intros Le Run Nt W;set(st:=set_clock f(placed s pos node))in *.
change(YI loop)with 4 in *.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YI loop)with 4 in W.
destruct(eval st Y0w)as[[[v]|xs|nm xs]|];try solve[left;injection W as <-;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,Run;[left;injection W as <-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as <-;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W;destruct(evaluate(YAY,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as <- _;contradiction).
destruct(YaQ YI YAY(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(placed_env s pos node nibs n E).
destruct(round_facts F _ _ pos node nibs n res j M' E' Le B nt J)as[Cap Next].
rewrite <-Ybn,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(Yc3V YbAV YAY eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D & pos' & node' & Eu & Le' & Pay).
cbn[YmW]in W;destruct(YaQ YI loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YcVn YPW YAY eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as -> by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YPW(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yal Y0w u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite Ybn in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YT5)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YbuH;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as -> by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YT5(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold placed;rewrite <-Ybuk;apply Ybms;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(Ydel x(dec_clock st)u N0 P0 B).
unfold st,placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite <-U;exact Run|split;[rewrite <-U;exact A|lia]]]].
Qed.
Definition walk_cell i:=Ybg7(i/(L+1)).
Definition walk_place i:word 64:=n2w(i mod(L+1)).
Lemma place_small i:w2n(walk_place i)=i mod(L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(Ymv n)as B;unfold wrap in B;pose proof(N.mod_lt i(L+1)ltac:(lia));change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma placed_index(p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<YAg*(L+1) /\walk_cell i=a /\walk_place i=p.
Proof.
intros D Le;destruct(Ycsd a D)as(c & Small & ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c)by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p)mod(L+1)=w2n p)by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize YAg L Small Le;intros m l S B;nia.
Qed.
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work YI loop(set_clock f(placed s pos node))=Some k ->k<=2*(8+P)+229*(YAg*(L+1)).
Proof.
intros Le Run Nt W.
destruct(classic(ordinaryDomain node))as[D|Out].
2:{ destruct(loop_step pos node f r t k Le Run Nt W)as[B|(D & _)];[clear -B;lia|contradiction]. }
destruct(placed_index pos node D Le)as(i & Small & C & Q).
eapply N.le_trans with(m:=k+735*w2n(walk_place i));[lia|].
refine(Yjan YI loop(fun i=>placed s(walk_place i) (walk_cell i)) (YAg*(L+1)) (2*(8+P))229(fun i=>735*w2n(walk_place i))_ f i r t k Small _ Nt _);unfold QaQe.at_index;cbv beta.
2:{ rewrite C,Q;exact Run. }
2:{ rewrite C,Q;exact W. }
clear -M E;intros x g o v h Fits Run Nt W.
assert(Px:w2n(walk_place x)<=L)by(rewrite place_small;pose proof(N.mod_lt x(L+1)ltac:(lia));lia).
unfold QaQe.at_index in *;cbv beta in *.
destruct(loop_step _ _ g o v h Px Run Nt W)as[B|(D & pos' & node' & g' & h' & Le' & Lt & Run' & W' & Cost)];[left;unfold walk_round in *;lia|].
destruct(classic(ordinaryDomain node'))as[D'|Out].
- destruct(placed_index pos' node' D' Le')as(y & Fy & C' & Q');right;exists y,g',h';rewrite C',Q'.
split;[exact Fy|split;[exact Lt|split;[exact Run'|split;[exact W'|exact Cost]]]].
- left;destruct(loop_step _ _ g' o v h' Le' Run' Nt W')as[B|(D' & _)];[unfold walk_round in *;lia|contradiction].
Qed.
End Loop.
 
Definition walk_total(L:N):N:=20+(2*(8+walk_round L)+229*(YAg*(L+1))).
Theorem trie_walk_work(s:state 64 F)nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->Ya s(strlit "nlen")n ->w2n n<=L ->
Qdx.YbV s(Yh guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YPW One(panLang.Const(n2w 0))
(Seq(While Y0w YAY) (panLang.Return Ybg0)))in E,W.
set(total:=2*(8+walk_round(w2n n))+229*(YAg*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+229*(YAg*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize(2*(8+walk_round L)+229*(YAg*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps Ybg0))).
eapply Yqr;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply YaA5;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YPW(ValWord(n2w 0))s)in *.
assert(Env:env_is st[(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(YfA x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];congruence|].
destruct(YfA x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP(locals st)YT5)as[[[node]|fs|nm fs]|]eqn:NN.
2-4:assert(off:Yal Y0w st=false)by(apply YbuH;unfold Ya;intros w Hw;rewrite NN in Hw;discriminate Hw);
rewrite Ybn in J;cbn[work_layer]in J;rewrite off in J;change(Some(4+0)=Some j)in J;apply some_eq in J;subst j;unfold total;clear;generalize(walk_round(w2n n)) (229*(YAg*(w2n n+1)));intros a b;lia.
assert(Init:st=set_clock(clock st) (placed st(n2w 0)node)).
{ unfold placed;rewrite <-Ybuk;apply Ybms;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env(n2w 0)node(clock st)res mid j ltac:(apply N.le_0_l)run nt J).
Qed.
 
Definition walk_spec:spec:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>walk_total(w2n n)|_=>0 end) (fun _ _=>True).
Definition lookup_table:specs:=[(strlit "key_to_nibbles",Ygt 4665743689456);(strlit "trie_walk",walk_spec)].
Lemma walk_decl:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F(strlit "trie_walk")walk_spec.
Proof.
apply Yb6W.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as <- <- <-.
destruct vs as[|a[|b[|c[|? ?]]]];try discriminate Sh;cbn[List.map snd]in Sh.
destruct c as[[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s(entry_env[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n(w2n n)M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold Ya;rewrite Ls;apply list_env;reflexivity.
Qed.
Lemma nibbles_ok:@spec_ok F(strlit "key_to_nibbles") (Ygt 4665743689456).
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
apply(YyI F _ _ _ _ _ D);refine(capped_prices_sound F _ _ _ _ _ D _);vm_compute;reflexivity.
Qed.
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=63000000000000.
Theorem trie_lookup_work:@Ycm F YI(Yh guestFn_trie_lookup)trie_lookup_price.
Proof.
refine(Yta F lookup_table 30 _[strlit "root";strlit "key_hash32"]_ _ _).
{ apply specs_cons;[exact nibbles_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,Ygt,walk_spec;open_step;walk.
all:unfold after in *.
all:try match goal with H:_<=walk_total(w2n(n2w 64)) |- _=>rewrite(Y1m 64 ltac:(reflexivity))in H;change(walk_total 64)with walk64 in H end.
all:unfold trie_lookup_price,walk64 in *;lia.
Qed.
End Walk.
End Qacy.

Module Q3f.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
 
Import Qacy.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=YbaL trie_given(YVY trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaZ leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaZ leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app Yrg[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(Yeg extras)sharp_rows)Yii 100%nat[] (Yh guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:= YkZ lean_rate(known(Yeg extras)sharp_rows)Yii 200 names[(strlit "ws_get_account_optional",([top],66322741437990));Ykb pre_new].
End Q3f.

Module QbIy.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx Qbx6 Qa0D.

Import QaNd QaSc.
 
Definition YzU:N:=30000.
Definition YG2:=17*YzU+20000.
Definition YUq:=YG2+20000.
Definition YZi:=YUq+20000.
Definition YaGH:=YZi+100.
Ltac dfin Hx:=try(apply Hx;unfold after,YG2,YzU in *;lia).
Ltac dturn Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;dfin Hx|reduce;split;intro G].
Ltac denter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,YzU in *;lia|reduce;split;intro G].
Theorem single_spec F a d:@spec_ok F(strlit "divmnu") (tracked(Ye8c a d)YG2(Ya0c a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _(Yg6V F)YcrO eq_refl).
intros vs w kx kr Sh((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn[Yh body].
one_step;do 2(one_step;[dfin Hx|]);one_step;one_step;[dfin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;dfin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(YfE(Yg7t w l a d q u m))end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply Yclu;[exact D|apply N.div_small;exact A].
- split.
+ intros i I J. rewrite Q by lia. unfold limb.
assert(L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert(radix32^m<=radix32^i)by(apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by(pose proof(N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+ split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost(Glob&j&c&k&Le&P&T&Read&->&Pay);dturn Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;dfin Hx.
+ do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact(proj1 P)|].
split;[change(w2n(YiT w1 u(j-1))<radix32);rewrite Read by lia;apply Yaj5|exact B].
+ match goal with X:YbX5 _ _ _ _ |- _ =>
destruct X as(h1&l1&d1&q1&r1&Eq&Ret&W&QR);
injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w'
end.
rewrite V in QR. change(YUs(w2n k*radix32+w2n(YiT w1 u(j-1)))d 1(w2n q1) (w2n r1))in QR.
rewrite Read in QR by lia.
assert(J:j-1+1=j)by lia.
destruct(YeVo a d(j-1)c(w2n k)_ _ ltac:(rewrite J;exact P)QR)as[Next Val].
lwalk;dfin Hx.
split;[exact Glob|]. exists(j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
* intros i I Y. rewrite Ybqt by lia. destruct(N.eqb_spec(j-1)i);[subst i;symmetry;exact Val|apply T;lia].
* split.
-- intros i I Y. rewrite <- Read by lia. unfold YiT,YgV,stored;cbn[wm].
destruct(decide _)as[X|X];[exfalso;exact(Sep(j-1)i ltac:(lia)ltac:(lia)X)|reflexivity].
-- split;[reflexivity|unfold after in *;lia].
- apply YAx in G. cbn[word_cmp]in G. rewrite YqS in G.
rewrite small_word in G by(unfold wrap;lia). rewrite small_word in G by(unfold wrap;lia).
apply N.ltb_ge in G. assert(j=0)by lia. subst j.
lwalk;dfin Hx. apply Hr;[unfold after,YG2,YzU in *;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite <-T by lia.
unfold YiT,YgV,stored;cbn[wm]. destruct(decide _)as[X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.


Theorem ws_cases F a d :
@spec_ok F(strlit "divmnu") (tracked(YcF6 a d 2)YG2(Ya0c a d)) ->
@spec_ok F(strlit "divmnu") (tracked(ws_any a d)YG2(Ya0c a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh((n&X)&Hx&Hr).
assert(n=1 \/ n=2)by(destruct X as(?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as[->| ->].
- exact(single_spec F a d ps body sh Decl s w vs kx kr M W L Sh(conj(YhsD _ _ _ _ X) (conj Hx Hr))).
- exact(Two ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
Qed.
End QbIy.

Module Qcoc.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ QaNd QbIy Qbvf Qczc QdcQ QaSc QaF0 Q0v.
Definition keep_read:=tracked(fun _ _=>True)100(fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F(strlit "digits_to_u256")keep_read.
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil Ycd9 eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked YbiP 200 YcPI);
(strlit "digits_len",tracked word_pair 1000 YbGp);
(strlit "divmnu",tracked(ws_any a d)YG2(Ya0c a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(YcF6 a d 2)YG2(Ya0c a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply Yduf|apply specs_cons;[apply YfU2|apply specs_cons;[apply QbIy.ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d(vs:list(panSem.v 64))w:=
vs=[ValWord(area base 424);ValWord(n2w 8);word256(n2w d)] /\
wg w(strlit "u256_ws")=Some(ValWord base) /\ YLj w(area base 424)a 0 8 /\
a<2^256 /\ 0<d /\ d<2^34 /\ d<=a.
Definition exact_result base a d(_:list(panSem.v 64)) (w:world) (_:panSem.v 64)w':=
wg w' (strlit "u256_ws")=Some(ValWord base) /\ YLj w' (area base 216) (a/d)0 8.
Definition clear_state E base a d n target(l:env) (w:world) (k:N):Prop:=
exists i,i<=n /\ l=upd(strlit "i") (ValWord(n2w i))E /\ k+60*(n-i)<=target /\
cleared base w a d(if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YUq(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)Yclw eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yh body].
lwalk;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as <-;injection H0 as <-;injection H1 as <-.
destruct(H3(area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0)eq_refl)as(GG&VV&Frame).
assert(E:Yxa(n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold Yxa;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:YLj w' (area base 424)a 0 8).
{ intros j L U. unfold YiT. rewrite Frame;[apply Read;lia|intros i I;apply Yamn;lia]. }
match goal with X:YbGp _ w' _ ?u,Y:YbGp _ ?u _ _ |- _=>
destruct Y as(->&m&Em&M&Zm&Tm);destruct X as(->&n&En&N&Zn&Tn);injection Em as ->;injection En as -> end.
change(w2n(n2w 8:word 64))with 8 in *.
destruct(YcXK _ _ a 8 m A UU M Zm Tm)as(Ma&_).
destruct(YcXK _ _ d 8 n ltac:(change(d<2^256);lia)VV N Zn Tn)as(_&Nd).
pose proof(YfRE _ _ d n D B VV N Zn Tn)as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with |- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(YfE(clear_state l base a d 16 5000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0)in U;lia]. }
intros l u e(i&Li&->&Pay&Cl);apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,YUq,YG2,YzU in *;lia|reduce;split;intro G].
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply YfEe;assumption]]]. }
apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0 |- _=>apply more_up in L;unfold wrap;lia end. }
match goal with |- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(YfE(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,YUq,YG2,YzU in *;lia|reduce;split;intro G].
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply YfEn;assumption]]]. }
clear G;lwalk;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YUq,YG2,YzU in *;lia|].
subst w'1.
match goal with Y:Ya0c _ _ _ _ _ _ |- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as <- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End Qcoc.

Module Qdez.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ QaNd QbIy Qbvf Qczc QcPP QaSc Qcoc QcnK QdcR Qbx6 QaF0 Q0v Qb6A.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked(exact_args base a d)YUq(exact_result base a d)vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked(YaPi a b c d x)100(YcXq a b c d x));
(strlit "udivmod",tracked Ye9c 7000 Yc90);
(strlit "u256_to_digits",tracked YbiP 200 YcPI);
(strlit "digits_divmod",flex_digits(Yxa a b c d) (w2n x));
(strlit "digits_to_u256",tracked(read_args(Yxa a b c d/w2n x))100(read_result(Yxa a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F(Yxa a b c d) (w2n x) ->
@specs_ok F(both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply YgmA|apply specs_cons;[apply Yg8E|apply specs_cons;[apply Yduf|apply specs_cons;[|apply specs_cons;[apply YgMQ|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh(base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n(_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=
exists a b c d r s t u,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ Yxa a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal(n2w _) (n2w 1)then _ else _)=_ |- _=>discriminate H | H:(if word_cmp Equal(n2w 0) (n2w 1)then _ else _)<>_ |- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with |- _ /\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F(Yxa a b c d) (w2n x) ->
@spec_ok F(strlit "u256_divmod") (tracked(YaPi a b c d x)YZi(result_pair(Yxa a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YbUX eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold YaPi in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y39,word256,zw;cbn[Yh body];together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
{ apply Yv4 in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply YcZO in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:YcXq _ _ _ _ _ _ _ _ _ |- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
apply Hr;[unfold after,YZi,YUq,YG2,YzU in *;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
+ exists a,x;split;[reflexivity|split;[exact P|lia]].
+ match goal with Y:Yc90 _ _ _ _ |- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as <- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_ |- _=>
apply Yv4 in E;cbn[word_cmp]in E;apply bool_decide_spec in E;
rewrite !YcZO in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,YZi,YUq,YG2,YzU in *;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(YfRy _ _ _ _ QR)).
+ destruct v as[[base]|?|? ?];cbv beta iota;together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:Yxa a b c d<2^256).
{ clear;pose proof(Ymv a);pose proof(Ymv b);pose proof(Ymv c);pose proof(Ymv d);unfold Yxa,wrap in *;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia)|]. intros r u cost C(GU&Q);together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
match goal with Y:wg u _=Some ?z |- _=>is_var z;rewrite GU in Y;injection Y as <- end. unfold ValWord;cbv beta iota.
together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(Yxa a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y39;cbv beta iota;together;try(apply Hx;unfold after,YZi,YUq,YG2,YzU in *;lia).
apply Hr;[unfold after,YZi,YUq,YG2,YzU in *;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End Qdez.

Module QcQA.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbfg QaF0 Qfe Q0v Qbvf Qb6z QcdZ QcnL Qb6A Qkp.
Definition small_quotient(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=
forall a b c d x,vs=[Y39 a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->
exists e f g h,v=Y39 e f g h /\ Yxa e f g h=Yxa a b c d/w2n x.
Import QbIy.
Definition Yhrn(vs:list(panSem.v 64)) (_:world):Prop:=
exists a b c d x,vs=[Y39 a b c d;word256 x] /\ 0<w2n x /\ w2n x<2^34.
Definition div_op:spec:=fun vs w kx kr=>
tracked Yhrn YaGH small_quotient vs w kx kr \/
tracked(fun _ _=>True)YaDk(fun _ _ _ _=>True)vs w kx kr.
Definition trap_op:=Yaw2(strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",YbZD);
(strlit "u256_is_zero",Ycen);
(strlit "u256_mul",Yaw2(strlit "u256_mul")YduR YbeG);
(strlit "u256_mul_full",Yaw2(strlit "u256_mul_full")Ydw8 YbZI);
(strlit "u256_div",div_op);
(strlit "u256_add",Ygt 100000);
(strlit "trap_with",trap_op)].
Local Transparent Yi guestAst.
Lemma add_decl:YmF(strlit "u256_add")YbUD(Yh guestFn_u256_add) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply Yfk2|].
apply specs_cons;[apply YesO|].
apply specs_cons;[apply YevJ|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YLJ _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YNE _ _ _ E).
Qed.
Example trap_price:YbeP(strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End QcQA.

Module QdTW.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbfg QaF0 Qfe Q0v Qbvf Qb6z QcdZ QcnL Qb6A QcQA QbIy.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 4500000000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:YmF(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque YbeP YaDk.
Ltac pay_series := unfold after in *;unfold YaGH,YZi,YUq,YG2,YzU in *;
repeat match goal with H: ?X |- _ => lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den := (n2w 11684671:word 64).
Lemma quad_limit a b c d:Yxa a b c d<2^256.
Proof.
pose proof(Ymv a);pose proof(Ymv b);pose proof(Ymv c);pose proof(Ymv d).
unfold Yxa,wrap in *;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671 /\ i*11684671<2^34 /\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out);
(strlit "acc",Y39 a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0 <-> Yxa a b c d<>0) /\
YblT(w2n n)11684671 i(Yxa a b c d) /\ k+1100000*(1284-i)<=1500000000.
Ltac from_eq:=match goal with H:Ydw1[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with |- _ /\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,YbZD,Ycen,Yaw2,trap_op,div_op,Yaw2;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:YbeG _ ?v |- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:Yceo _ _ ?v _ |- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(YfE(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply YfdV;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;try(right;twalk);rewrite ?quotient_work_value in *;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:Yxa a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(Yd1U _ _ _ _ W A))as Step.
match goal with H:YbZI _ ?p |- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:Yxa ee ff gg hh=0).
{ apply YdIO. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:YbeG _ ?x |- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
left;open_tracked.
{ exists aa,bb,cc,dd,(n2w(i*11684671):word 64);split;[reflexivity|rewrite Di;auto]. }
{ intros digitK BK;apply Hx;clear -Pay H H1 H5 H7 MC FC Step BK;unfold after,YaGH,YZi,YUq,YG2,YzU in *;lia. }
intros vq wq k4 Bq ResultQ.
twalk;try(apply Hx;first[clear -Pay H H1 H5 H7 MC FC Step Bq H8|clear -Pay H H1 H5 H7 MC FC Step Bq];unfold after,YaGH,YZi,YUq,YG2,YzU in *;lia).
match goal with H:small_quotient _ _ ?q _ |- _=>
destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:Yceo _ _ ?x _ |- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply YfdU;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B5:k5<=_ |- _=>clear -Pay H H1 H5 H7 MC FC Step Bq B5 end.
unfold after,YaGH,YZi,YUq,YG2,YzU in *;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)4500000000100.
Proof.
intros D.
refine(Yta F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in *;try lia.
exists x;reflexivity.
Qed.
End QdTW.

Module IRLowerDivExactQuotient.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbvf QbIy Qcoc QcnK Qdez QaF0 Qfe Q0v QcQA QdTW.
Definition needed_two F:=forall a d,a<2^256 -> 0<d -> d<2^34 -> two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F(strlit "u256_div") (tracked(YaPi a b c d x)YaGH small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(YaPi a b c d x)YZi
(result_pair(Yxa a b c d/w2n x)))]20 _ _ _ _ _
(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)Ycxa eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold YaPi in E;subst vs;clear Sh.
unfold guestFn_u256_div,YbUD;cbn[Yh body];together;try(apply Hx;unfold after,YaGH in *;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _ |- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YaGH in *;lia).
apply Hr;[unfold after,YaGH in *;lia|].
intros i j k' l y Y _ _;unfold Y39,word256 in Y;injection Y as <- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh[((a&b&c&d&x&E&P&B)&Hx&Hr)|(_&Hx&Hr)].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(YyI F _ _ _ _ _ Ycxa(Yb7z F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
exact I.
Qed.
Theorem blob_from_two F:needed_two F ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)4500000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End IRLowerDivExactQuotient.

Module QdeA.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QbIy QaSc Qcoc Qa6d Qa0D QaWv Qa7M.

Import QaZr.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w -> k<=6000 ->
(forall x,x<=YG2 ->kx x) ->
(forall v u x,x<=YG2 ->wg u=wg w ->YLj u(area base 216) (a/d)0 8 ->kr v u x) ->
goes(Yaju d)38(fst Yavk)
(Yaa8 base m s(m-2+1) (n2w 0) (YiT w(area base 144)1) (YiT w(area base 144)0))w k kx
(fun _ _=>kx)
(fun l u x=>kept(Yaju d)38(snd Yavk)l u x kx(fun _ _=>kx) (fun _ _=>kx)kr)kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1(limb d 1))as[L|L];[destruct(N.le_gt_cases(limb d 1)3)as[H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F(Yaju d)40 _ _ _ _ _(YfRR F d(conj L H))YcrO eq_refl).
intros vs w kx kr Sh((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as((G&U&V)&Q).
unfold guestFn_divmnu,Yaju,Ye7D,Yepx;cbn[Yh body].
one_step;do 2(one_step;[dfin Hx|]);one_step;one_step;[dfin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;dfin Hx.
{ change([ValWord(YiT w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite <-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as <-;injection H1 as <-.
match goal with Y:_=w /\ exists s,_ |- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as -> end.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YdH5 l 3000 1(fun z i=>wg z=wg w /\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,YepA;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);dturn Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;dfin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply YdYU;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply YdH4;[lia|apply V0;lia|apply V0;lia|lia]. }
apply YbhA in G;[subst i|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YdH5 l 5000(m-1) (fun z i=>wg z=wg w /\ YbKF base z a d s m i)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1)with m by lia.
match goal with |- YbKF _(stored ?v _ _)_ _ _ _ _=>assert(Y:staged base v a d s 0)end.
{
pose proof(YdYU base u a d s 0(masked(word_lsl(YgV u(area base 560))s))eq_refl Inv)as Z.
rewrite YdHG in Z. apply Z. apply YdIc;[|lia].
destruct Inv as(((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia)eq_refl);unfold YiT in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in V0;exact V0. }
apply Yhaf;[exact M|exact Y|].
apply YgsU;[lia|exact A|destruct Y as(((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');dturn Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ydav;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply YdH4;[lia|apply UU;lia|apply UU;lia|lia]. }
apply YbhA in G;[subst j|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
rewrite(span_word m 2)by lia.
match goal with |- goes _ _ _ _ ?state ?cost _ _ _ _=>refine(Core base m s state cost kx kr _ _ Hx _)end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(Ydav base u' a d s m 0(masked(word_lsl(YgV u' (area base 424))s))ltac:(lia)M Inv')as Z.
rewrite YdHG in Z. apply Z;apply YdIc;[|lia].
destruct Inv' as((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia)eq_refl);unfold YiT in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+ rewrite Keep;exact Gu'.
+ exists(area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End QdeA.

Module QdTX.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QbIy QaSc QaZr QdeA QbVg Qcd0.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=
exists i,m0<=i /\ i<=n /\ l=upd name(ValWord(n2w i))E /\ k+100*(n-i)<=top /\
wg w=wg w0 /\ YLj w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
YLj w(area base 216) (a*2^s/(d*2^s))0 8 ->
k<=17*YzU+8000 ->
(forall x,x<=YG2 ->kx x) ->
(forall r u x,x<=YG2 ->wg u=wg w ->YLj u(area base 216) (a/d)0 8 ->kr r u x) ->
kept(Yaju d)38(snd Yavk) (Yaa8 base m s 0 i t v)w k kx
(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite Ye4C in Q by(try apply N.pow_nonzero;lia).
unfold Yaju,Yaa8,Yavk;cbn[snd]. lwalk;dfin Hx.
rewrite span_word by lia.
match goal with |-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(YfE(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*YzU+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);dturn Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;dfin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite Ybqt by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;dfin Hx.
match goal with |-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(YfE(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*YzU+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');dturn Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;dfin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(Y9m u' (area base 352)j' _(area base 216)z)by(apply Yamn;lia). apply Qw';lia. }
clear G;lwalk;dfin Hx;apply Hr;[unfold YG2,after;lia|exact Gw'|exact Qw'].
Qed.
End QdTX.

Module QczT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QbIy QaSc Qcoc QaZr QdeA QbVg Qcd0 QaWv QdTX.
Definition round_body:=match fst Yavk with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=
exists j i,j<m /\ wg w=wg w0 /\
l=Yaa8 base m s j i(YiT w(area base 144)1) (YiT w(area base 144)0) /\
YaQB base(a*2^s) (d*2^s)j w /\ k+YzU*j<=17*YzU+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->
YaQB base(a*2^s) (d*2^s)j w ->
k+YzU*j<=17*YzU+7900 ->
(forall x,x<=YG2 ->kx x) ->
kept(Yaju d)37 round_body
(Yaa8 base m s j i(YiT w(area base 144)1) (YiT w(area base 144)0))
w(after k 4)kx kb(rounds base a d m s w0)kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
unfold Yavk;cbn[fst snd].
apply(YfE(rounds base a d m s w)).
{ exists(m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1)with(m-1)by lia;exact(YhpG _ _ _ _ _ _ Ready).
- unfold YzU;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));dfin Hx|unfold Yaa8;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply(Step base m s w j i u k' kx);assumption.
- apply YbhA in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0)in L;lia. }
destruct Win as(_&_&Q&_).
refine(finish_division base a d m s u(after k' 4)kx kr i(YiT u(area base 144)1) (YiT u(area base 144)0)N M D A R Q _ Hx _).
+ unfold after;lia.
+ intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End QczT.

Module QcQB.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QbIy Qcd1 Qb0u Qbx6 QaWv QaSc QbVg QcnM QaZr QczT Qczd Qa0D.
 
Definition trials(r:word 64):N:=
if w2n r <? 2147483648 then 3 else if w2n r <? 4294967296 then 2 else 1.
Lemma YffC r:1<=trials r<=3.
Proof. unfold trials;repeat destruct(_ <? _);lia. Qed.
Lemma YlCY(r t:word 64): w2n r<radix32 ->2^31<=w2n t ->w2n t<radix32 ->
trials(r+t)%w<trials r.
Proof.
intros R L U;unfold trials;rewrite sum_value by(unfold radix32,wrap in *;lia).
unfold radix32 in *;repeat match goal with |-context[?a <? ?b]=>let E:=fresh in destruct(a <? b)eqn:E;[apply N.ltb_lt in E|apply N.ltb_ge in E]end;lia.
Qed.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=
exists q r g,w=w0 /\ Ya0Y hi x top low q r /\
(g=false ->YbYC hi x top low q) /\
l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\
k+60*(if g then trials r else 0)<=bound.
Lemma ixs j:
(n2w j+n2w 2:word 64)%w=n2w(j+1+1) /\
(n2w j+n2w 2-n2w 1:word 64)%w=n2w(j+1) /\
(n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite <-!word_add_n2w. replace(n2w 2:word 64)with(n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=
ltac:(let p:=eval cbv[round_body Yavk fst]in round_body in
match p with context[Dec(strlit "k") ?sh ?x ?r]=>exact(Dec(strlit "k")sh x r)end).
Definition estimated_env base m s h i w q r:env:=
[(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r);
(strlit "qhat",ValWord q);(strlit "ujn2",ValWord(YiT w(area base 0)h));
(strlit "ujn1",ValWord(YiT w(area base 0) (h+1)));
(strlit "ujn",ValWord(YiT w(area base 0) (h+1+1)))]++
Yaa8 base m s h i(YiT w(area base 144)1) (YiT w(area base 144)0).
Definition discard_trial l:=drop_name(strlit "ujn") (drop_name(strlit "ujn1")
(drop_name(strlit "ujn2") (drop_name(strlit "qhat")
(drop_name(strlit "rhat") (drop_name(strlit "again")l))))).
Definition after_estimate a d:=forall base m s w0 h i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop)q r cost,
pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->
YaQB base(a*2^s) (d*2^s) (h+1)w ->
k+YzU*(h+1)<=17*YzU+7900 ->
(forall x,x<=YG2 ->kx x) ->cost<=k+6000 ->w2n q<radix32 ->
YbYC(YaPY w(area base 0) (h+1)) (YiT w(area base 0)h)
(YiT w(area base 144)1) (YiT w(area base 144)0)q ->
kept(Yaju d)37 after_trial(estimated_env base m s h i w q r)
w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d -> one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YcZf d s B SC SU)as(Bound&Top).
assert(Room:k+YzU<=17*YzU+7900)by(unfold YzU in *;lia).
assert(Hx':forall x,x<=k+YzU ->kx x)by(intros;apply Hx;unfold YG2,YzU in *;lia).
remember(j-1)as h. assert(j=h+1)by lia;subst j;clear Heqh.
pose proof Win as(V&U&_&Y&Z&p&R).
set(x:=YiT w(area base 0)h).
set(y:=YiT w(area base 0) (h+1)).
set(z:=YiT w(area base 0) (h+1+1)).
set(t:=YiT w(area base 144)1).
set(v:=YiT w(area base 144)0).
change(w2n y<radix32)in Y. change(w2n z<radix32)in Z.
assert(X:w2n x<radix32)by(unfold x;rewrite U by lia;apply Yaj5).
assert(T:w2n t<radix32)by(unfold t;rewrite V by lia;apply Yaj5).
assert(VV:w2n v<radix32)by(unfold v;rewrite V by lia;apply Yaj5).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite(N.mul_comm radix32),<-Yd23 by exact Bound. exact(proj1 R). }
assert(Norm:2^31<=w2n t)by(unfold t;rewrite V by lia;exact Top).
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,Yavk,Yaju,Yaa8;cbn[fst].
lwalk;try solve[apply Hx';unfold after,YzU;lia].
all:replace(h+1-1)with h in * by lia;rewrite ?Ix,?Iy,?Iz in *;fold x y z t v in H2 |- *.
2,3:apply YAx in H2;cbn[word_cmp]in H2;rewrite YqS in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply Yv4 in H2;cbn[word_cmp]in H2;rewrite YqS in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YaWE in Sh;[subst w1|reflexivity].
2:match goal with H:YbX5 _ _ _ _ |- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as <- <- <-;injection Ret as E;try rewrite E end.
all:match goal with |-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(YfE(estimating e w(YaPY w(area base 0) (h+1))x t v(k+6000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(Yfz5 x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
match goal with |-context[trials ?v]=>pose proof(YffC v)end;unfold after;lia. }
2:{ assert(QR':Ya0Y(YaPY w(area base 0) (h+1))x t v q0 r0).
{ apply Yhj9;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in *;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(YffC r0);unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);denter Hx'.
all:pose proof(YffC r)as BoundR.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,YzU in *;lia].
1-6:repeat match goal with
| E:wordLang.word_sh ast.Lsl _ _=Some ?o |- _=>apply YaWE in E;[subst o|reflexivity]
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply Yv4 in E;cbn[word_cmp]in E;rewrite YqS in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply YAx in E;cbn[word_cmp]in E;rewrite YqS in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>
destruct(Yhj8 _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite YbFF,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);
exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|pose proof(YlCY r t R0 Norm T);unfold after;lia]]]]end.
1-4:match goal with T0:Ya0Y _ _ _ _ ?q ?r |- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(Yhka _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
Qed.
End QcQB.

Module QdeB.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QbIy Qcd1 Qb0u Qbx6 QaWv QaSc QbVg QcnM QaZr QczT Qczd Qa0D QcQB.

Definition borrow_env base m s h w q r i b:env:=
(strlit "k",ValWord b)::estimated_env base m s h(n2w i)w q r.
Definition borrow_loop base m s h w q r k(l:env) (u:world)cost:=
let un:=area base 0 in let vn:=area base 144 in
let x:=YiT w un h in let y:=YiT w un(h+1)in
let v:=YiT w vn 0 in let t:=YiT w vn 1 in
let low:=YblQ x(n2w 0)q v in
let b1:=YbKy x(n2w 0)q v in
let high:=YblQ y b1 q t in
let b2:=YbKy y b1 q t in
let w1:=YbiQ w un h low in let w2:=YbiQ w1 un(h+1)high in
(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w /\ cost<=k+6100) \/
(l=borrow_env base m s h w q r 1 b1 /\ u=w1 /\ cost<=k+6300) \/
(l=borrow_env base m s h w q r 2 b2 /\ u=w2 /\ cost<=k+6500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YcZf d s B SC SU)as(Bound&Top).
assert(Room:k+YzU<=17*YzU+7900)by(unfold YzU in *;lia).
assert(Hx':forall x,x<=k+YzU ->kx x)by(intros;apply Hx;unfold YG2,YzU in *;lia).
unfold after_trial,estimated_env,Yaa8,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,YzU in *;lia].
apply(YfE(borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e[(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,Yaa8;cbn[List.app];denter Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,YzU in *;lia].
1,2:apply(f_equal(fun o=>match o with Some y=>y|None=>n2w 0 end))in Sh,Sh0;cbv beta iota in Sh,Sh0;subst w1 w2.
- rewrite(word_add_n2w 0 h),N.add_0_l.
right;left;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- rewrite(word_add_n2w 1 h),(N.add_comm 1 h).
pose(low:=YblQ(YiT w(area base 0)h) (n2w 0)q(YiT w(area base 144)0)).
pose proof(YbiT w(area base 0)h(h+1)low ltac:(lia)ltac:(lia))as R1.
rewrite(proj2(N.eqb_neq h(h+1))ltac:(lia))in R1.
pose proof(YbiS w base 0 144 h 1 low ltac:(lia)ltac:(lia)ltac:(lia))as R2.
unfold YiT in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof(Yhsc base(a*2^s) (d*2^s)h w q ltac:(lia)Bound Win Q End)as Post.
cbv zeta in Post;destruct Post as(TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,YzU in *;lia].
+ rewrite TT in H;exfalso;apply H;reflexivity.
+ rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
* match type of V0 with YiT ?u _ _ = _ =>
transitivity(Yaa8 base m s h(n2w 2) (YiT u(area base 144)1) (YiT u(area base 144)0))
end;[rewrite V0,V1;reflexivity|reflexivity].
* split;[exact Win'|unfold after,YzU in *;lia].
Qed.
End QdeB.

Module QbiZ.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import IRLowerDivExactQuotient QdeB QcQB QczT.

Theorem sharp_blob_price F:
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)4500000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QbiZ.

Module QdTY.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.


Local Opaque grow Ynd Yeg known YkZ.
Import Qacy.
Lemma leaf_given {F} root(start:state 64 F):
Ycg root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ycg root start)trie_given).
{ constructor;[refine(YhB _ _ "trie_lookup" _ _ _(Yfu _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YaEQ root start trie_given(YVY trie_given)(strlit "ws_account_leaf")
(YacT root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(Ycg root start)extras ->
Yfc lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(YmZ root start extras G) (Yot root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:Yg1(Ynd account_rates lean_rate extras[84;85;240;245]YUT)quick_price=true):Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ G(YaI _ _ YIk QbMf.done_pairs_hold)));intros input ctxt s0 k(H & Site & Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ycg YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YaKL YU s account_rates lean_rate extras[84;85;240;245]YUT quick_price
Gm _(YhP _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Yup;[exact(YmZ _ _ _ Gm)|apply Yot|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdTY.

Module Qauf.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.
Definition quick_price:N:=Eval vm_compute in match Ynd account_rates lean_rate extras[84;85;240;245]YUT with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: Yg1(Ynd account_rates lean_rate extras[84;85;240;245]YUT)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qauf.

Module QcQC.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.


Import Q9A Qbbx QDB.
Local Abbreviation nv0:=(strlit "n").
Lemma YgiO {F} (s:state 64 F)nodes bits live tag i r t:
Ypf s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits -> Ya s nv0 i -> (i=n2w 0 \/ live i) ->
evaluate(Yzz,s)=(r,t) ->
clock s<=1+clock t \/ exists child,live child /\ 0<clock s /\
evaluate(Yzz,set_var nv0(ValWord child) (dec_clock s))=(r,t).
Proof.
intros O B K I Live Run.
change Yzz with(While(YAG nv0)leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ injection Run as <- <-;left;lia. }
destruct Live as[Bad|Live];[subst i;vm_compute in Zero;discriminate|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;[apply N.eqb_eq in Z;left;lia|apply N.eqb_neq in Z].
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
destruct(Yghj _ _ _ E)as(Cl & _);cbn[clock dec_clock set_clock]in Cl.
destruct(YmW res)eqn:Rep.
- destruct(O _ Live)as(Tag & _ & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
+ destruct(Ya5P(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff & _);contradiction.
+ destruct(Edges Ne)as(l & h & L & H & VL & VH).
destruct(Ya5P(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_ & [->| ->]).
* right;exists l;split;[exact VL|split;[lia|]]. destruct res as[res|];[destruct res|];try discriminate Rep;exact Run.
* right;exists h;split;[exact VH|split;[lia|]]. destruct res as[res|];[destruct res|];try discriminate Rep;exact Run.
- destruct res as[res|];[destruct res|];try discriminate Rep;injection Run as <- <-;left;lia.
Qed.

Definition YbCl {F} (s:state 64 F) (i:N):=if i=?0 then s else set_var nv0(ValWord(n2w i))s.
Theorem Yjt8 {F} (s:state 64 F)nodes bits(next:word 64)tag root r t:
Ypf s nodes bits(fun i=>0<w2n i<w2n next)tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits -> Ya s nv0 root ->
(root=n2w 0 \/0<w2n root<w2n next) ->0<w2n next ->
evaluate(Yzz,s)=(r,t) ->r<>Some TimeOut ->
clock s<=1+w2n next+clock t.
Proof.
intros O B K I Live Low E Good.
assert(A:forall i k r t,i<w2n next ->evaluate(Yzz,set_clock k(YbCl s i))=(r,t) ->r<>Some TimeOut ->
k<=1+clock t \/exists j,j<w2n next /\0<k /\evaluate(Yzz,set_clock(k-1)(YbCl s j))=(r,t)).
{ intros i k a u Fit Run _;unfold YbCl in *.
destruct(i=?0)eqn:Z.
- destruct(YgiO(set_clock k s)nodes bits _ tag root a u O B K I Live Run)as[Stop|(child & Valid & Pos & Step)];[left;exact Stop|].
right;exists(w2n child);split;[exact(proj2 Valid)|split;[exact Pos|]].
replace(w2n child=?0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite n2w_w2n;exact Step.
- apply N.eqb_neq in Z.
assert(Fits:0<w2n(n2w i:word 64)<w2n next)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt next);lia]).
destruct(YgiO(set_clock k(set_var nv0(ValWord(n2w i))s))nodes bits _ tag(n2w i)a u O
ltac:(apply Yav;[discriminate|exact B])ltac:(apply Yav;[discriminate|exact K])
(YaS _ _ _) (or_intror Fits)Run)as[Stop|(child & Valid & Pos & Step)];[left;exact Stop|].
right;exists(w2n child);split;[exact(proj2 Valid)|split;[exact Pos|]].
replace(w2n child=?0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite n2w_w2n;change(evaluate(Yzz,set_var nv0(ValWord child)(set_var nv0(ValWord(n2w i))(set_clock(k-1)s)))=(a,u))in Step.
rewrite YcaK in Step;exact Step. }
eapply(Yb07 Yzz(YbCl s)(w2n next)A(clock s)0);[exact Low| |exact Good].
change(evaluate(Yzz,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact E.
Qed.
End QcQC.

Module QbMg.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QcQC Q9A Qoy.
Import QOt QMh Qgn QX4 QcD Qav QaX QaI QvE Qac.
Theorem lookup_ticks {F} (s t:state 64 F)tab bytes nodes root(next:word 64)tag ret :
Ya s(strlit "t")tab -> Yaj s tab 0 bytes -> Yaj s tab 40 nodes ->
Yaj s tab 56 root -> Ypf s nodes(bytes*n2w 8)%w(fun i=>0<w2n i<w2n next)tag -> (root=n2w 0 \/0<w2n root<w2n next) ->0<w2n next ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
clock s<=1+w2n next+clock t.
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live Low E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & last & Read & Body & ->).
change(eval s YaDs=Some bits)in Read;unfold YaDs in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydn s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & mid & Read & Tail & ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydn one tab 40 nodes ltac:(apply Yav;[discriminate|exact T])D40 H40)in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & fin & Read & Run & ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydn two tab 56 root ltac:(repeat(apply Yav;[discriminate|]);exact T)D56 H56)in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root)two)in *.
destruct(Ydl Yzz(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y6X(strlit "t")Yzz eq_refl a b _ R)))Run)as(u & Loop & End).
pose proof(Yjt8 entry nodes(bytes*n2w 8)%w next tag root None u O
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
(YaS _ _ _)Live Low Loop ltac:(discriminate))as Tick.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(FLOOKUP _ _)in End;try discriminate;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Tick.
Qed.
Lemma YdEK {F} p ticks n(s t:state 64 F)r k:YaHp p ticks=Some n ->
clock s<=ticks+clock t ->evaluate(p,s)=(r,t) ->source_work YI p s=Some k ->k<=n.
Proof.
unfold YaHp;destruct(loop_prices _ p)as[[base rate]|]eqn:P;[|discriminate].
intros[= <-]bound E W.
pose proof(Yas0 _ _ _ _ s k P W)as K;rewrite E in K;cbn[snd]in K;nia.
Qed.
End QbMg.

Module QdTZ.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.


Import Q9A Qbbx QbVW QcQC QDB.
Local Abbreviation nv0:=(strlit "n").

Lemma YgbN {F} (s:state 64 F)nodes bits live tag i d r t:
Ypf s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d ->w2n d<=w2n bits ->Ya s nv0 i -> live i ->
evaluate(YrD,s)=(r,t) ->
clock s<=1+clock t \/ exists child,live child /\ 0<clock s /\
evaluate(YrD,set_var nv0(ValWord child)(set_var(strlit "p") (ValWord i) (dec_clock s)))=(r,t).
Proof.
intros O B D Cut I Live Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YAG nv0))as[[[w]| | ]|]in Run;try(injection Run as <- <-;left;lia).
destruct(negb _)in Run;[|injection Run as <- <-;left;lia].
destruct(clock s=?0)eqn:Z in Run;[apply N.eqb_eq in Z;left;lia|apply N.eqb_neq in Z].
destruct(evaluate(YHJ,dec_clock s))as[res u]eqn:E in Run.
destruct(YgbP(dec_clock s)res u i I E)as(Cl & _);cbn[clock dec_clock set_clock]in Cl.
destruct(YmW res)eqn:Rep.
- destruct(O _ Live)as(Tag & Width & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
+ exfalso;destruct(YaWf(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt & _);rewrite Eq in Lt;lia.
+ destruct(Edges Ne)as(l & h & L & H & VL & VH).
destruct(YaWf(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_ & [->| ->]).
* right;exists l;split;[exact VL|split;[lia|]]. rewrite insert_shape;destruct res as[res|];[destruct res|];try discriminate Rep;exact Run.
* right;exists h;split;[exact VH|split;[lia|]]. rewrite insert_shape;destruct res as[res|];[destruct res|];try discriminate Rep;exact Run.
- destruct res as[res|];[destruct res|];try discriminate Rep;injection Run as <- <-;left;lia.
Qed.
Lemma Yf7a {F} (s:state 64 F)nodes bits live tag i d r t:
Ypf s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d ->w2n d<=w2n bits ->Ya s nv0 i ->live i ->
evaluate(hidden,s)=(r,t) ->r<>Some TimeOut ->
clock s<=1+clock t \/exists child,live child /\0<clock s /\evaluate(hidden,set_var nv0(ValWord child) (dec_clock s))=(r,t).
Proof.
intros O B D Cut I L E Good;apply Yeyp in E as(u & E & ->).
destruct(YgbN(set_var(strlit "p") (ValWord(n2w 0))s)nodes bits live tag i d r u O
ltac:(apply Yav;[discriminate|exact B])ltac:(apply Yav;[discriminate|exact D])Cut
ltac:(apply Yav;[discriminate|exact I])L E)as[Stop|(child & V & Pos & Next)];[left;exact Stop|right].
exists child;split;[exact V|split;[exact Pos|]].
change(evaluate(YrD,set_var nv0(ValWord child) (set_var(strlit "p") (ValWord i) (set_var(strlit "p") (ValWord(n2w 0)) (dec_clock s))))=(r,u))in Next.
rewrite YcaK in Next;exact(Ydw0(dec_clock s)i _ r u Next Good).
Qed.
End QdTZ.

Module QcQD.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.


Import Q9A Qbbx QbVW QcQC QDB.
Local Abbreviation nv0:=(strlit "n").

Import QdTZ.
Theorem YjtB {F} (s:state 64 F)nodes bits(next:word 64)tag root d r t:
Ypf s nodes bits(fun i=>0<w2n i<w2n next)tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d ->w2n d<=w2n bits -> Ya s nv0 root ->
0<w2n root<w2n next ->0<w2n next ->
evaluate(hidden,s)=(r,t) ->r<>Some TimeOut ->
clock s<=1+w2n next+clock t.
Proof.
intros O B K Cut I Live Low E Good.
assert(A:forall i k r t,i<w2n next ->evaluate(hidden,set_clock k(YbCl s i))=(r,t) ->r<>Some TimeOut ->
k<=1+clock t \/exists j,j<w2n next /\0<k /\evaluate(hidden,set_clock(k-1)(YbCl s j))=(r,t)).
{ intros i k a u Fit Run Good1;unfold YbCl in *.
destruct(i=?0)eqn:Z.
- destruct(Yf7a(set_clock k s)nodes bits _ tag root d a u O B K Cut I Live Run Good1)as[Stop|(child & Valid & Pos & Step)];[left;exact Stop|].
right;exists(w2n child);split;[exact(proj2 Valid)|split;[exact Pos|]].
replace(w2n child=?0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite n2w_w2n;exact Step.
- apply N.eqb_neq in Z.
assert(Fits:0<w2n(n2w i:word 64)<w2n next)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt next);lia]).
destruct(Yf7a(set_clock k(set_var nv0(ValWord(n2w i))s))nodes bits _ tag(n2w i)d a u O
ltac:(apply Yav;[discriminate|exact B])ltac:(apply Yav;[discriminate|exact K])
Cut(YaS _ _ _)Fits Run Good1)as[Stop|(child & Valid & Pos & Step)];[left;exact Stop|].
right;exists(w2n child);split;[exact(proj2 Valid)|split;[exact Pos|]].
replace(w2n child=?0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite n2w_w2n;change(evaluate(hidden,set_var nv0(ValWord child)(set_var nv0(ValWord(n2w i))(set_clock(k-1)s)))=(a,u))in Step.
rewrite YcaK in Step;exact Step. }
eapply(Yb07 hidden(YbCl s)(w2n next)A(clock s)0);[exact Low| |exact Good].
change(evaluate(hidden,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact E.
Qed.

Theorem YeFE {F} (s:state 64 F)nodes bits(next:word 64)tag root d r t:
Ypf s nodes bits(fun i=>0<w2n i<w2n next)tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d ->w2n d<=w2n bits ->Ya s nv0 root ->
0<w2n root<w2n next ->evaluate(YrD,s)=(r,t) ->r<>Some TimeOut ->
clock s<=2+w2n next+clock t.
Proof.
intros O B K Cut I Live E Good.
destruct(YgbN s nodes bits _ tag root d r t O B K Cut I Live E)as[Stop|(child & Valid & Pos & Step)];[lia|].
pose proof(YjtB(set_var nv0(ValWord child)(dec_clock s))nodes bits next tag child d _ _ O
ltac:(apply Yav;[discriminate|exact B])ltac:(apply Yav;[discriminate|exact K])Cut
(YaS _ _ _)Valid ltac:(lia) (Ydw0(dec_clock s)root _ r t Step Good)Good)as Cost.
cbn[clock set_locals set_var dec_clock set_clock]in Cost;lia.
Qed.
End QcQD.

Module QdT0.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP.
Import QX4 QkN QnO Qae Qak Qgn QmG QY.
Import QaoU Qbd.
Import QmM Qac.
Import QaJy QbVo Qbfl Qbbo QiJ QuL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbx9 QbkG Qczv QOA QDB Qyr.
Import QcQD QbMg Q9A Qoy QbVW Q2H Qa5 QDq Qbd.
Definition short_walk_price:N:=4+46*(2+6291456).
Theorem short_walk {F}(s t:state 64 F)nodes bits(next:word 64)tag root d k:
Ypf s nodes bits(fun i=>0<w2n i<w2n next)tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d ->w2n d<=w2n bits ->Ya s(strlit "n")root ->
(root=n2w 0 \/0<w2n root<w2n next) ->w2n next<=6291456 ->
evaluate(YrD,s)=(None,t) ->source_work YI YrD s=Some k ->k<=short_walk_price.
Proof.
intros O B D Cut I L Small E W.
assert(Tick:clock s<=2+6291456+clock t).
{ destruct L as[->|L].
- rewrite insert_shape,evaluate_eqn in E;cbn[evaluate_body YAG eval]in E;rewrite I in E.
cbn[ValWord word_cmp]in E;destruct(bool_decide _)eqn:Z in E;[injection E as <-;lia|vm_compute in Z;discriminate].
- pose proof(YeFE s nodes bits next tag root d _ t O B D Cut I L E ltac:(discriminate));lia. }
destruct(Yb3d YI(YAG(strlit "n"))YHJ 42(proj2 insert_prices)s)as(j & Loop & Bound).
pose proof(YcBV _ _ _ _ _ Loop)as Work.
change(source_work YI YrD s=Some j)in Work;rewrite W in Work;injection Work as <-.
rewrite <-insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;unfold short_walk_price;lia.
Qed.
Theorem scratch_setup_credit {F} (s t:state 64 F)tail nodes root ret k bits(idx:word 64)tag d:
Ypf s nodes bits(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=6291456 ->Ya s(strlit "d")d ->w2n d<=w2n bits ->
mapped s -> eval s(Ywq 40)=Some(ValWord nodes) -> eval s(Ywq 56)=Some(ValWord root) ->
evaluate(YG9 tail,s)=(Some(panSem.Return ret),t) ->
source_work YI(YG9 tail)s=Some k ->
exists(u fin:state 64 F)h,mapped u /\ Yl u=Yl s /\
FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\
FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YI tail u=Some h /\ room t=room fin /\ k<=13+short_walk_price+h.
Proof.
intros O Live Small D Cut M Nodes Root E W.
destruct(YL8 _ _ _ _ _ _ _ _ E W)as(n & last & a & Read & Body & A & R1 & ->).
change(eval s(Ywq 40)=Some n)in Read;rewrite Nodes in Read;injection Read as <-.
destruct(YL8 _ _ _ _ _ _ _ _ Body A)as(zero & next & b & [= <-] & More & B & R2 & ->).
destruct(YL8 _ _ _ _ _ _ _ _ More B)as(i & fin & c & Read & Run & C & R3 & ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=eval s(Ywq 56))by(unfold Ywq;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set(entry:=YabW s nodes root)in *.
destruct(Yax6 _ _ _ _ _ _(@YbIv F)Run C)as(u & j & h & Loop & J & End & H & ->).
pose proof(short_walk entry u nodes bits idx tag root d j O
ltac:(unfold entry,YabW;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
ltac:(unfold entry,YabW;repeat(apply Yav;[discriminate|]);exact D)Cut
(YaS _ _ _)Live Small Loop J)as Cost.
pose proof(proj1(Y6X(strlit "t")YrD eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y6X(strlit "value")YrD eq_refl entry u _ Loop)I)as Val.
unfold YbAU in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabW in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YP _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+short_walk_price+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map(fun p=>8+p+(13+short_walk_price)+(1300+96*YsD size)) (YaNW size).
Theorem scratch_new_key_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:
Ypf s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=6291456 ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) -> size*8<dimword 64 ->
Yaj s tab 56 root -> Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
Yml s tab keys nodes order pos size stride cap ->
scratch_insert_fee size=Some price ->
evaluate(YaaP,s)=(Some(panSem.Return ret),t) ->
source_work YI YaaP s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros O Live Small M T V K Wbit(Dr & R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct(YaNW size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+short_walk_price)+(1300+96*YsD size))=Some price)in Quote.
assert(P:price=8+p+(13+short_walk_price)+(1300+96*YsD size))by congruence.
destruct(YcOo _ _ _ _ _ _ _ M K Wbit Price E W)as
(cont & z & d & j & Same & D & Bound & Map & Setup & J & R1 & Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in *.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dn & N) & _).
rewrite Same in Setup,J,D,Map.
destruct(scratch_setup_credit st z Yka nodes root ret j(n2w size*n2w 8)%w idx tag d O Live Small D ltac:(rewrite word_mul_n2w,w2n_n2w,N.mod_small;assumption)Map
(Ydn st tab 40 nodes Ts Dn N) (Ydn st tab 56 root Ts Dr R)Setup J)
as(u & fin & h & Mu & Frame & Tu & Vu & Alloc & H & R2 & Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydj u tab(n2w 0)idx cap stride)by(unfold Ydj,Yj in *;rewrite Mem,Dom;exact Head).
assert(Lu:Yml u tab keys nodes order pos size stride cap)by
(unfold Yml,Yaj,Yj in *;rewrite Mem,Dom;exact Layout).
destruct(YavG cap stride Cap Wide)as(Fit & Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yaj,Yj in *;rewrite Mem,Dom;exact Low).
pose proof Lu as(_ & _ & _ & _ & Sz & _ & (D0 & Len) & _).
pose proof(YdVH u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu
ltac:(unfold Yo;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End QdT0.

Module QdT1.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import QbMg Q9A.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QkN QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QuL QaoU Qb6 QmE QhQ QdG.
Import QKv Qbbo Qbx9 QiJ Qh4.
Import QbsX QdT0 QbkG QOA.
Definition scratch_compare_fee size:=
match scratch_insert_fee size with Some rest=>YbPL size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:
Ypf s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=6291456 ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) -> size*8<dimword 64 ->
Yaj s tab 56 root -> Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
Yml s tab keys nodes order pos size stride cap ->
scratch_compare_fee size=Some price ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
source_work YI Ysg s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct(scratch_insert_fee size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in *;lia).
eapply(YcLQ s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in *.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest tag Link Live(proj2 Num)M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QdT1.

Module QdT2.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import QbMg Q9A.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QsO QkN Qfi Qme.
Import Qbbo Qbfl QbsX QiJ Qh4 QuL.
Import Qbya QbkG QbIu QdT1 QOA Qyr QFl.
Lemma scratch_publish_credit {F} (s t:state 64 F)tab heap idx size stride cap ret k rate:
96<=rate ->
mapped s -> Ya s(strlit "t")tab -> Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> Yaj s tab 0(n2w size) ->
cap<dimword 64 -> size+32<dimword 64 -> YjO cap stride -> YjW cap stride ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> source_work YI YrW s=Some k ->
k+rate*room t<=655+96*YsD size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs & b & ls & rt & val & z & u & j & h & A & L & Call & J & Tail & H & Last & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YdVD entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate)as Bound.
pose proof(YP _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye7 YvA Yy7 _ _ YdN1 st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(Yip(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(Yip q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*YsD size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=
option_map(fun comparison=>18+270532675+
N.max(5+(655+96*YsD size)) (6+comparison))
(scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:
Ypf s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=6291456 ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yaj s tab 56 root ->
Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
Yml s tab keys nodes order pos size stride cap ->
scratch_set_fee size=Some price ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k -> forall rate,96<=rate -> k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct(scratch_compare_fee size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+270532675+N.max(5+(655+96*YsD size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+270532675+N.max(5+(655+96*YsD size)) (6+cmp))by congruence.
pose proof Layout as(_ & _ & _ & Width & _ & _ & Len & _).
pose proof(YavG cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64 /\ size+32<dimword 64 /\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YL8 _ _ _ _ _ _ _ _ E W)as(len & u & a & Read & Body & A & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(YL8 _ _ _ _ _ _ _ _ Body A)as(v & mid & b & _ & B & J & R2 & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs & body & ls & sh & val & z & u2 & j & h & Args & L & Call & Cost & Tail & H & R3 & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Price:j<=270532675).
{ pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(lookup_ticks entry z tab(n2w size)nodes root idx tag val ltac:(reflexivity)Len Ns Root Link Live(proj1 Num)Call)as Tick.
refine(YdEK _(1+6291456)_ entry z _ _ _ _ Call Cost);[vm_compute;reflexivity|lia]. }
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(YL8 _ _ _ _ _ _ _ _ Tail H)as(keyptr & last & h1 & _ & End & H1 & R4 & ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YP _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj in *;rewrite Mem,Dom;exact Head).
assert(Hp0:Yo st0 heap)by(unfold Yo;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yaj s tab off w -> Yaj st0 tab off w)by(unfold Yaj,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:Yml st0 tab keys nodes order pos size stride cap)by(unfold Yml,Yaj,Yj in *;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yaj,Yj in *;rewrite Mem,Dom;exact Low).
assert(Li:Ypf st0 nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag)by
(unfold Ypf,Ykm,Qbd.Yfa in *;rewrite Mem,Dom;exact Link).
pose proof(YcJH st0 last ret h1(655+96*YsD size)cmp rate
(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits))
(fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp tag Li Live Num Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdT2.

Module QdT3.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QsO QkN Qfi Qme.
Import Qbbo Qbfl QbsX QiJ Qh4 QuL.
Import Qbya QbkG QbIu Qcef QOA Qyr QFl.
Import QdT2 QaS.
Definition scratch_fee:N:=559955572.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p /\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F)tab keys nodes ord cap size stride value ret k rate:
cap<=6291456 ->Ymt s tab keys nodes ord cap size stride ->

mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->
k+rate*room t<=scratch_fee+rate*room s.
Proof.
intros Origin(ks & ns & os & pos & next & root & tag & c & (Link & Head & Lay & Slot) & _ & _ & Shape & Next & _ & Min & Cap & Wide & _ & Sizes & Al & Hi & (heap & Hp & _ & Lim) & Place)M T V Rate E W.
assert(Pos:w2n pos<c)by(clear -Shape Min Next;destruct Shape as[(_ & _ & Z)|(_ & N)];lia).
assert(Lo:scratch_room s tab heap c).
{ pose proof Lay as((End & _ & _ & Apart & _) & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
split;[exact Hi|split;[exact End|exists ns;split;[exact Ns|split;[exact Al|split;[exact Apart|]]]]].
destruct Place as[(_ & _ & _ & _ & P)|(_ & _ & B & hp & Ptr & L & _)].
- left;exact P.
- rewrite Hp in Ptr;injection Ptr as <-;right;lia. }
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(destruct Shape as[(_ & A & _)|(A & _)];auto).
assert(Num:0<w2n next<=6291456).
{ split;[destruct Shape as[(A & _)|(A & _)];lia|].
destruct Place as[(_ & _ & _ & Eq & _)|(A & B & C & h & _ & U & L)].
- lia.
- change(2701131776<=w2n ks)in A;change(w2n h<=2952790016)in L;lia. }
destruct(scratch_sizes _ Sizes)as(p & P & Bound).
pose proof(scratch_set_credit s t tab heap next size stride ks ns os pos c root value ret k p tag Link Live Num M T V Slot Head Hp Lo Lim Min Next Pos Cap Wide Lay P E W rate Rate)as Cost.
exact(N.le_trans _ _ _ Cost(proj1(N.add_le_mono_r _ _ _)Bound)).
Qed.
End QdT3.

Module QczU.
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
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import Qyr QdT3 QjT.
Definition scratch_setters {F} root(start:state 64 F):=forall u,
reached root start YGa u ->exists tab ks ns os c size stride,
code start=Yi /\Ya start(strlit "dst")tab /\c<=6291456 /\Ymt u tab ks ns os c size stride /\ root=Yh guestFn_htab_union_into.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YGa s ->mapped s ->96<=rate ->
evaluate(YGa,s)=(None,t) ->
source_work YI YGa s=Some k ->
k+rate*room t<=559955582+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")Ybmc(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkY _ _ _ _ Run))]. }
destruct(P s At)as(tab & ks & ns & os & c & size & stride & Code & Dst & Origin & Ready & ->).
set(en:=set_locals ls(dec_clock s))in *.
destruct(YapF start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller & key & val & _ & T & K & V & _).
destruct(YaQ YI(Yh guestFn_htab_set)en)as(j & J).
pose proof(deletion_set_credit en z tab ks ns os c size stride(Word val)rv j rate Origin Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold YGa in Work;rewrite Ybn in Work;cbn[work_layer]in Work;unfold Yi4 in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkY _ _ _ _ Run)),Exec,J in Work;injection Work as <-.
change(6+(j+0)+rate*room z<=559955582+rate*room en);lia.
Qed.
End QczU.

Module QcQE.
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
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import QczU Qb6 QuL.

Lemma select_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->
evaluate(item_if,s)=(None,t) ->source_work YI item_if s=Some k ->
k+rate*room t<=559955587+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YGa Skip s w G))as At.
destruct(negb _).
- rewrite <-Ybn in W.
destruct(YaQ YI YGa s)as(j & J);rewrite J in W;injection W as <-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=559955587+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as <-;injection W as <-.
change(6+rate*room s<=559955587+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YJS s ->mapped s ->96<=rate ->
evaluate(YJS,s)=(None,t) ->source_work YI YJS s=Some k ->
k+rate*room t<=559955592+rate*room s.
Proof.
intros P A M Rate E W;rewrite Ybgl in A,E,W.
destruct(Ya3 _ _ _ _ E)as(u & L & R).
rewrite Ybn in W;cbn[work_layer]in W;rewrite L,<- !Ybn in W.
destruct(YaQ YI item_if s)as(j & J).
destruct(YaQ YI Yadh u)as(h & H).
rewrite J,H in W;injection W as <-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(Ye7 YvA Yy7 Yadh 4 eq_refl u _ _ h(YP _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(YbnC Yadh eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=559955592+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YBM s ->mapped s ->has_heap s ->96<=rate ->
evaluate(YBM,s)=(None,t) ->source_work YI YBM s=Some k ->
k+rate*room t<=559955648+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YbCU in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YJS,?st)]=>set(cont:=st)in * end.
destruct(evaluate(YJS,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaQ YI(Yh guestFn_htab_item)entry)as(j & J);rewrite J in W.
destruct(YaQ YI YJS cont)as(h & H);rewrite H in W;injection W as <-.
assert(C:reached root start YJS cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YP _ _ _ _ B M)Rate Q H).
pose proof(Ye7 YvA Yy7(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(Yip(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=559955648+rate*room s);lia.
Qed.
End QcQE.

Module QdeC.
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
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import QczU Qb6 QuL.
Import Qdz QcE QcQE QbiX QaJ5 Q1c Qb3 QtJ Qdx.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBM.
Theorem scan_credit {F} root(start s:state 64 F)count rate:
scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->
Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->
Yga rate s union_scan(union_step+4+559955652*YHN count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBM).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count /\
exists i,Ya st index_key i /\ fuel=YfG count-YfG i).
refine(paid_early_exit rate root start scan_guard body Inv 559955648 union_step _ _ _(YHN count)s A M H _).
- apply YFS;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye7 F _ YN6 _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+ exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+ exfalso;exact(Yih body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval & i & Ival & ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as <-;contradiction].
assert(Lt:YfG i<YfG count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yih body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YTR i 1(YfG count)Lt ltac:(rewrite N.add_0_r;unfold YfG;apply N.mod_lt;discriminate))as Step.
exists(YfG count-YfG(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybl bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdeC.

Module QdT4.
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
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import QczU Qb6 QuL.
Import Qdz QcE QcQE QbiX QaJ5 Q1c Qb3 QtJ Qdx.
Import lemmas.

Import QdeC QAi Qaix Qae.
Definition union_allowance n:=union_step+14+559955652*n+96*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:
mapped s ->has_heap s ->scratch_setters YA9 s ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qdx.YbV s YA9(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+559955652*n+96*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work YA9(1+(work+2)))
by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+559955652*n+96*(1+w2n Yy));unfold work;lia).
apply(YVM YA9 s(1+(work+2)));intros cap A.
pose proof(YsV _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGN union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye7 F _ YN6(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YA9 s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yga 96 entry union_scan(union_step+4+559955652*YHN count)).
{ apply(scan_credit YA9 s entry count 96 P At M H ltac:(lia));
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B & _).
pose proof(Ya5Y count n Le Small).
destruct H as(low & Floor);pose proof(Ya8R low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QUb QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Q8e Qajq QaG QzJ QLZ Qls Qax QlZ Qa0R QbEq Qap Qh3 Qch QDf QdF.

Import Qb0F.
End QdT4.

Module QdeD.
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
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import QczU Qb6 QuL.
Import Qdz QcE QcQE QbiX QaJ5 Q1c Qb3 QtJ Qdx.
Import lemmas.

Import QdeC QAi Qaix Qae.
Import Qab Qac Qaa Qyr QdT4 QjT Q5k Qt9.
Lemma live_setters {F}(s:state 64 F)tab ks ns os c size stride:
mapped s ->Ya s(strlit "dst")tab ->c<=6291456 ->Ymt s tab ks ns os c size stride ->
scratch_setters YA9 s.
Proof.
intros M Dst Origin Ready u At.
exists tab,ks,ns,os,c,size,stride;split;[exact(proj1 M)|split;[exact Dst|split;[exact Origin|split;[|reflexivity]]]].
change(Ymt(Yl u)tab ks ns os c size stride).
refine(YcEH s(fun a=>Ymt a tab ks ns os c size stride) (proj1 M)_ YGa u Ready At eq_refl).
intros entry finish v R Run H.
destruct(YapF s entry tab(proj1 M)Dst R)as(caller & key & val & _ & T & K & V & _).
exact(proj1(Ya3G entry finish tab ks ns os key c size stride(Word val)v H(path_mapped _ _ _ _ M R)T K V Run)).
Qed.
Definition scratch_union_price:=union_allowance YaGA.
Theorem scratch_union_work {F}(s:state 64 F)tab ks ns os c size stride src count:
mapped s ->Ya s(strlit "dst")tab ->c<=6291456 ->Ymt s tab ks ns os c size stride ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=YaGA ->
Qdx.YbV s YA9 scratch_union_price.
Proof.
intros M Dst Origin Ready Src Cell Small.
refine(union_credit_work s src count YaGA M _(live_setters s tab ks ns os c size stride M Dst Origin Ready)Src Cell Small eq_refl).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hpinfo & _).
destruct hpinfo as(hp & H & Bounds);exists 0,hp;split;[exact H|lia].
Qed.
End QdeD.

Module Q2G.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qh4 Qws QVZ.


Import QzL Qkr QbL0 QG9.
Import Q87 QdeD.
Definition scratch_given:=List.app Yi8[(strlit "htab_union_into",scratch_union_price)].

 
Definition scratch_mc_tail m:=YdL(YaZ m)Ywg.
Definition scratch_merge_tail_flat:N:=Eval vm_compute in match scratch_mc_tail(Yeg scratch_given)with Some n=>n|None=>0 end.
Definition scratch_mc_body m:=region_quote(Yb3H scratch_merge_tail_flat) (fun _ _=>None) (YaZ m)Y1s.
Definition scratch_merge_flat:N:=Eval vm_compute in match scratch_mc_body(Yeg scratch_given)with Some n=>n|None=>0 end.
Print scratch_merge_flat.
Lemma scratch_merge_checked:let m:=Yeg scratch_given in
andb(Qt9.Yg1(scratch_mc_tail m)scratch_merge_tail_flat)
(Qt9.Yg1(scratch_mc_body m)scratch_merge_flat)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque region_quote YaZ Yeg normal_quote_using Ywg.

Theorem scratch_merge_reached {F} root(start:state 64 F):
List.Forall(Ycg root start)scratch_given ->
(forall s,reached root start YdGp s ->Qdx.YbV s Yrt YaIy) ->
Ycj root start Y1s scratch_merge_flat.
Proof.
intros G Log.
pose proof(YRn _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)scratch_merge_checked)as[H1 H2].
pose proof(Qt9.YhP _ _ H1)as Tail;unfold scratch_mc_tail in Tail.
pose proof(Qt9.YhP _ _ H2)as Quote;unfold scratch_mc_body in Quote.
refine(Yabo(Yb3H scratch_merge_tail_flat) (fun _ _=>None)_
(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)
Env _ _ _ _ Quote).
- apply Y3M;rewrite YeMs;intros q a[E|[]];injection E as <- <-.
intros s r t k At M.
refine(Ye6u Yrt Ywg YaIy scratch_merge_tail_flat s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YSo root start _ _ Env Ywg scratch_merge_tail_flat(YVN _)_ u rr tt jj _ _).
+ change(YdL(YaZ(Yeg scratch_given))Ywg=Some scratch_merge_tail_flat);exact Tail.
+ exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+ exact(YP _ _ _ _ L M).
- unfold Y1s;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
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
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7.
Definition new_given:=(strlit "incorporate_child_on_success",scratch_merge_flat)::Yi8.
End Q2G.

Module QdT5.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch QaU Qgn QoZ QG QU QbD Qac QbA.
Open Scope N_scope.

Import Qak Qm5 Qce Qah QaE.
Local Abbreviation root := Yc0.
Local Abbreviation union := (Yh guestFn_htab_union_into).
Import Q82.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent :
code start=Yi -> YD start parent ->
reached root start union en -> exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl & Parents & Closed & Sites & Check & Fn).
destruct(Ygb union_header(fun _=>false)named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)
as(site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YcEG site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(YaT _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc9 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ya7(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(Ykx 136))as[src|]eqn:S;[|discriminate].
injection Args as <-.
unfold Ya7 in T;cbn[eval]in T;rewrite(Ydy caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as <-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists(Y8(memory caller)parent 136);reflexivity.
Qed.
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
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s Qaf.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qaa Qab QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qaew.
Import QadF QBT QwM.
Import QacM QFK Qqk.
Import QbL Qabj Qm5 QxN QP2.
Import Qae6 QmL.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl.
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import QaeP Qld Q1S Qcz.
Import QaoF QKb QTi Q9C QCq Qyr Qbb8 Q3t Q82 QDE Qaij Q6q QBc QaaT Qacr QabP Qae5 QDF Qaex QaeN Qaev QaeO Qabk Qaey Qya QqM QNG QO0 Qjz QKd QaqF Qcdp.
Import Qxo.
Import QbIb.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:
mapped u ->YG parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YD u parent ->Ya u(strlit "child")child ->
YAO u parent prev ->forall en,reached root u union en ->
exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst /\ cap<=6291456 /\ Ymt en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab & keys & nodes & ord & cap & size & stride & Htab & R & Order & Own & Rb & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp & Ptr & Limit).
rewrite <-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst & D).
destruct(Yajn u en parent dst(proj1 Mu)Act At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(Yas1 u parent child Mu Act Ch Above Fr)
Own keys nodes ord cap size stride R Order caller Call)as(Field & Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite <-Etab;unfold Y8;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(YaxH u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop & Ptr' & Lo & Hi).
assert(Re:Ymt en tab keys nodes ord cap size stride).
{ refine(YSZ u en tab keys nodes ord cap size stride R(YbN _ _ _ _ At)_ _).
- intros low(h & H & B & _);unfold Yo in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;split;[exact D|split;[|exact Re]].
destruct Order as(Base & Orders & Nodes & Keys & Tab).
change(2952790016<=w2n ord)in Base;lia.
Qed.
End QdT5.

Module QdT6.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaGK Qa3y QaVd Q82 Qkr Qch Qax Qcr QaU Qjb QaP QaJ Q9B Qab QaF Qag QaL Qaq Qaf Qap QQ Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import Qa3 QDK QdP Qow QY Qao QT QU.
Import Qa23 QBT QaE Qac QJ.
Import Qb9 Qnt QMf.

Import QOn Qjq Qm5 Qoj QoZ Qak QN Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import QAl Qsm Qnb Qjy Qa8Z Qa80 Q5k QfB QcY QbS Qlo Qf7 Qxg QdA QeJ Qc6 Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld Qai QbH Qa1 Qcc Qcy.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import Qa82 QdT5 Qb0G QbQk Qf7 Qbog QbZ Qyr.
Lemma exact_site {F}(iter site:state 64 F):
follows_route Yvv YU iter Ylz site ->
exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & q6 & s6 & [= <-] & E6 & q7 & last & [= <-] & E7 & _ & ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start 1 ->Yabh start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->
YawC start ->YayJ start ->
reached QG.entry_call start Qcz.finish_body fin ->2<=clock fin ->reached Qcz.finish_body fin Yc0 u ->
reached Yc0 u(Yh guestFn_htab_union_into)en ->
exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst /\ cap<=6291456 /\ Ymt en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r & z & Top & Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YaA6 start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
pose proof(Yn _ _ _ _ _ _ Head(Ycf head pre Prefix))as Loop.
destruct(YeF pre On)as(w & G & Nz & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(YaH _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(Yay0 input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(YafU _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YaHd _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YpH head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0 & rec0 & _ & Cur0 & Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yaad input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo & Up).
destruct(YWs start fin rec0 C Fin(eq_trans Kc Cur0))as(kd & Kd & Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as <-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank & (_ & Full)).
pose proof Bank as Bank0.
destruct Bank as(child & rec & tail & root & stack & Ex & N & Ch & Lc & Pk & PB & fp & Fm & Buf).
pose proof(proj1 Ex)as(Ev & Cur & _).
pose proof(Ycz _ _ _ Ex)as Rlo.
pose proof(proj1(YaJ _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo & FcHi & _);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YD fin child)by(unfold YD;rewrite Ke;exact Ev).
destruct(YWs start fin rec C Fin CurF)as(kd & Kd & Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yal7 pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & _ & _ & _ & _ & _ & G0 & _ & Fp & Gp0 & Gp1 & Sc & _).
assert(Chain:YaK pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QNG.YamR fin u _(proj1 Mf)Vu(proj1 QNG.Yak4))as Lu.
destruct(YcsA fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag & Kid & ActU & sn & m & v & ww & Psn & Fsn & Ks & Pre & Skip & Eq).

destruct(exact_site _ _ Route)as(ep0 & ->).
destruct(evaluate(Qcz.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya4 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(Yev _ _ _(YbX0 fin u parent prev Ready Lu))en Ven).
Qed.
End QdT6.

Module Q3g.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Import QaGK QaVd Qkr Qcr QaP QaJ Q9B Qab QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld QbH Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ QaYg Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qlo Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Import QKE Qbop QbQR QdT6 QdeD QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem scratch_inside_rounds:YyE YU(Yh guestFn_htab_union_into)scratch_union_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yekp(YaI _ _ Yh1(YaI _ _ Ybg1(YaI _ _ Ydh Yf7))))).
intros input ctxt s0 k(Price & D & Open & Facts & Meter & _) (result & last & Top & _ & Ztime)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YcH _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:YUu start(0+1))
by(intros q Late R;exact(YIE input ctxt s0 k(0+1)D(YiU _ _ Setters)
(proj1(Yn2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUu start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Ybdi input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YbrC input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:YawC start).
{ intros head pre Hd Px On Late Op.
pose proof(YaH _ _ _ _(Qc6.Ycf head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:YayJ start).
{ intros head pre Hd Px On Late Dn;exact(YayI input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YdTJ s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin & u & Fin & Vu & Ven).

pose proof(Yn _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcz.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(YaH _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YetM input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src & count & Src & Cell & Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late Vu Ven)as(dst & keys & nodes & ord & cap & size & stride & Dst & Origin & Ready).
exact(scratch_union_work en dst keys nodes ord cap size stride src count Men Dst Origin Ready Src Cell Small r t j Run Good Work).
Qed.
End Q3g.

Module Q47.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import QNZ.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Ych witness_rate root start p n ->
Ych lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yfq witness_rate root start(QnC.Ydb Yh9) ->
List.Forall(Yfc lean_rate root start)YV3.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Q1d Q4e QLq.
Import QQx Q2G Q3g.
Definition restore_given:=List.app Q2G.new_given[(strlit "state_restore",YRm)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yeg lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.

Import Qazy.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga lean_rate s YU price).
Theorem finished_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ Given QbMf.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k(((G & Pair) & Site & Union) & E & Logs & Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,done_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ Yrg pre_new done_flat(Q1d.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(Yaq8 _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
End Q47.

Module Qaug.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import QNZ.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Ych witness_rate root start p n ->
Ych lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yfq witness_rate root start(QnC.Ydb Yh9) ->
List.Forall(Yfc lean_rate root start)YV3.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 Y5b(YV3++Yatt lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)R ->
YID lean_rate m R split_all=Some n ->
Ych lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ(YYi lean_rate m R)split_all n a C Ia)as(j & Q & Le).
unfold YYi in Q.
destruct(walk_ok lean_rate _ Yii R root start A
(Yot root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yeg Yrg in YID lean_rate m(split_rows m)split_all.

 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Yeg gs in YID lean_rate m(split_rows m)split_all=Some q) ->
List.Forall(Ycg root start)gs ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Ych lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _(YmZ _ _ _ G)_ Check).
unfold split_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YbwQ _ _ _ _ G)].
Qed.
Definition exit_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 YacJ[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yii(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yeg lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.

Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaZ(Yeg Yrg)) [(dispatch_name,mark_flat)]Ygf=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->YGj lean_rate YU revert_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Given(YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k((G & Site & Union) & E & Logs & Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,mark_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ Yrg mark_flat mark_checked Gm B). }

pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+(mark_select+5))eq_refl _).
refine(Yaq8 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
End Qaug.

Module QdT7.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QNY.
Import QQx QaaX.
Import Qdec QdTY Qauf Q47.

Import QadZ QN7 QKF QMo QLq QNZ Qaug Q1d.
Definition low_total:N:=Eval vm_compute in ledger_total 98 quick_price done_exit revert_exit YBY(YBY+98).
Theorem low_frames:Ys9 Yi8 ->YGj lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 quick_price done_exit revert_exit YBY(YBY+98)).
refine(system_rated_frames _ _ _ _ _ _(quick_given quick_price Qauf.checked G)(revert_dear YIk G)(finished_dear YIk G));vm_compute;discriminate.
Qed.
End QdT7.

Module Qabn.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Open Scope N_scope.

 

Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import ListNotations.
Lemma fixed_row F f args n P k:@spec_ok F f(priced n P) ->
(forall vs,List.Forall2 ranged args vs ->n vs<=k) ->@row_fine F(f,(args,(k,top))).
Proof.
intros S A ps p sh Decl s vs M Loc Sh R r t j Run Nt W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(Wld:YLW s w)by(split;[reflexivity|intros;reflexivity]).
pose proof(S ps p sh Decl s w vs(fun i=>i<=k)(fun _ _ i=>i<=k)M Wld Loc Sh
(conj(fun i B=>N.le_trans _ _ _ B(A vs R))(fun _ _ i B _=>N.le_trans _ _ _ B(A vs R)))r t j Run Nt W)as X.
split;[|intros;apply top_all].
change(j<=k);destruct r as[[| | | |v| |]|];try exact X;destruct X as(? & _ & X);exact X.
Qed.
Definition bytes20:=[top;top;(20,20)].
Definition Yf3Y:list row:=[
(strlit "rlp_put_u256",([top;top],(YaxB,top)));
(strlit "memcpy",(bytes20,(Yjg 20,top)));
(strlit "rlp_encode_bytes",(bytes20,(Yr3 20,top)));
(strlit "keccak256",([top;(64,64);top],(YRb 64,top)))].
Lemma Yf3Z F:List.Forall(@row_fine F)Yf3Y.
Proof.
constructor;[refine(fixed_row F _ _ _ _ _(YcwT F)_);intros;apply N.le_refl|].
constructor;[refine(fixed_row F _ _ _ _ _(YaaL F)_)|].
- intros vs R;inversion R as[|? a ? va _ R1];subst;inversion R1 as[|? b ? vb _ R2];subst;inversion R2 as[|? c ? vc C R3];subst;inversion R3;subst.
destruct c as[[x]| |];try apply N.le_0_l;change(Qnj.inside(20,20)(w2n x))in C;unfold Qnj.inside in C;cbn in C;assert(X:w2n x=20)by lia;rewrite X;apply N.le_refl.
- constructor;[refine(fixed_row F _ _ _ _ _(YaGX F)_)|].
+ intros vs R;inversion R as[|? a ? va _ R1];subst;inversion R1 as[|? b ? vb _ R2];subst;inversion R2 as[|? c ? vc C R3];subst;inversion R3;subst.
destruct c as[[x]| |];try apply N.le_0_l;change(Qnj.inside(20,20)(w2n x))in C;unfold Qnj.inside in C;cbn in C;assert(X:w2n x=20)by lia;rewrite X;apply N.le_refl.
+ constructor;[refine(fixed_row F _ _ _ _ _(Ycqu F)_)|constructor].
intros vs R;inversion R as[|? a ? va _ R1];subst;inversion R1 as[|? b ? vb B R2];subst;inversion R2 as[|? c ? vc _ R3];subst;inversion R3;subst.
destruct b as[[x]| |];try apply N.le_refl;change(Qnj.inside(64,64)(w2n x))in B;unfold Qnj.inside in B;cbn in B;unfold YaEc;assert(X:w2n x=64)by lia;rewrite X;apply N.le_refl.
Qed.
Definition Ycn9:=sink(List.app Yf3Y sharp_rows)300 Ye7Z(strlit "recover_authority").
Eval vm_compute in YaZ Ycn9(strlit "recover_authority").
End Qabn.

Module Qabv.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp Qcek.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Definition Yhik(vs:list(panSem.v 64)) (w:world):Prop:=exists t,0<w2n t /\w2n t<2^32 /\top_digit vs w t.
Theorem Ykmm F:@spec_ok F(strlit "divmnu") (tracked Yhik quick_long(fun _ _ _ _=>True)).
Proof.
intros ps body sh Decl s w vs kx kr M W L Sh((t & P & U & X) & Hx & Hr).
exact(quick_spec F t P U ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
Qed.
Definition clearing(E:env)m top base(t:word 64)n(l:env) (w:world) (a:N):Prop:=
exists i,i<=m /\l=upd(strlit "i") (ValWord(n2w i))E /\a+60*(m-i)<=top /\wg w(strlit "u256_ws")=Some(ValWord base) /\YiT w(area base 560) (n-1)=t.
Definition YeU3:specs:=[(strlit "u256_to_digits",tracked YbiP 200 YbMR);(strlit "digits_len",tracked word_pair 1000 counted);
(strlit "divmnu",tracked Yhik quick_long(fun _ _ _ _=>True));(strlit "digits_to_u256",Ygt 44)].
Lemma Ykmq F:@specs_ok F YeU3.
Proof.
apply specs_cons;[apply put_spec|apply specs_cons;[apply count_spec|apply specs_cons;[apply Ykmm|apply specs_cons;[|apply specs_nil]]]].
apply(fixed_low F _ 44 44 _ _ _ Ycd9);[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Definition YaQx:N:=quick_long+20000.
Ltac fin2 Hx:=try(apply Hx;unfold after,YaQx,quick_long,quick_round in *;lia).
Ltac enter2 Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin2 Hx|reduce;split;intro G].
Theorem YgJt F:@spec_ok F(strlit "digits_divmod") (tracked Yclv YaQx(fun _ _ _ _=>True)).
Proof.
apply(body_ok F YeU3 40 _ _ _ _ _(Ykmq F)Yclw eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
destruct vs as[|[[u]|?|? ?] [|[[m]|?|? ?] [|x[|? ?]]]];try discriminate Sh;try contradiction Few;clear Sh;destruct Few as(Mx & Nz).
destruct x as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try solve[exfalso;exact Nz];cbn[four]in Nz.
assert(Hr':forall v w' k,k<=YaQx ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
unfold guestFn_digits_divmod,YeU3;cbn[Yh body].
lwalk;fin2 Hx.
- vm_compute;discriminate.
- exact Mx.
- match goal with X1:wg w _=Some ?a,X2:wg w _=Some ?b,X3:wg w _=Some ?c |- _=>rewrite X1 in X2,X3;injection X2 as <-;injection X3 as <-;rename X1 into Glob end.
match goal with G0:wg w _=Some(panSem.Val(Word ?a)) |- _=>rename a into bb end.
match goal with P:YbMR _ _ _ ?w1,C:counted[_;panSem.Val(Word(n2w 8))] ?w1(panSem.Val(Word ?x)) ?w2,D:counted[_;panSem.Val(Word m)] ?w2(panSem.Val(Word ?y)) ?w3 |- _=>
assert(X:exists n mm,x=n2w n /\y=n2w mm /\0<n /\n<=8 /\mm<=16 /\w3=w1 /\wg w1=wg w /\0<w2n(YiT w1(area bb 560)(n-1)) /\w2n(YiT w1(area bb 560)(n-1))<2^32);
[|clear P C D;destruct X as(n & mm & -> & -> & N1 & N8 & M16 & -> & Gw & T0 & T1);clear Nz]end.
{ match goal with P:YbMR _ _ _ _,C:counted[_;panSem.Val(Word(n2w 8))]_ _ _,D:counted[_;panSem.Val(Word m)]_ _ _ |- _=>
destruct P as(Gp & Lp & Z);destruct C as(-> & r1 & R1 & L1 & Z1 & T1);destruct D as(-> & r2 & R2 & L2 & _)end.
injection R1 as ->;injection R2 as ->;change(w2n(n2w 8:word 64))with 8 in *.
assert(0<r1)by(destruct(N.eq_dec r1 0)as[E|];[|lia];exfalso;exact(Nz(Z(Z1 E)))).
exists r1,r2;split;[reflexivity|split;[reflexivity|split;[assumption|split;[exact L1|split;[lia|split;[reflexivity|split;[exact Gp|split;[|apply Lp;lia]]]]]]]].
apply N.neq_0_lt_0;intro E;apply(T1 ltac:(assumption));apply word_eq_w2n;exact E. }
match goal with T0:0<w2n(YiT ?w1 _(n-1)) |- _=>rename w1 into W;rewrite <-Gw in Glob;remember(YiT W(area bb 560)(n-1))as t eqn:Et;symmetry in Et end.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(clearing l 16 5000 bb t n))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Glob|exact Et]]]]. }
intros l u4 e(i & Li & -> & Pay & Gu & Tu);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|split;[exact Gu|]]]].
match goal with |- YiT(stored _ _ ?c)_ _=t=>change(YiT(stored u4(cell(area bb 216)i)c)(area bb 560)(n-1)=t)end;rewrite Y9m by(apply Yamn;lia);exact Tu. }
clear G;lwalk;fin2 Hx;[apply Hr;unfold after,YaQx,quick_long,quick_round in *;lia|].
match goal with L:(if word_cmp Lower(n2w mm) (n2w n)then _ else _)=n2w 0 |- _=>apply YAx in L;cbn[word_cmp]in L;rewrite YqS in L;apply N.ltb_ge in L;rewrite !small_word in L by(unfold wrap;lia);rename L into NM end.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(clearing l 8 8000 bb t n))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Gu|exact Tu]]]]. }
clear Pay e;intros l u5 e(i2 & Li2 & -> & Pay & Gu5 & Tu5);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|split;[exact Gu5|]]]].
match goal with |- YiT(stored _ _ ?c)_ _=t=>change(YiT(stored u5(cell(area bb 352)i2)c)(area bb 560)(n-1)=t)end;rewrite Y9m by(apply Yamn;lia);exact Tu5. }
clear G;lwalk;fin2 Hx;[|apply Hr;unfold after,YaQx,quick_long,quick_round in *;lia].
exists t;split;[exact T0|split;[exact T1|split]].
+ rewrite !small_word by(unfold wrap;lia);split;[exact N1|split;[exact NM|exact M16]].
+ exists bb;split;[exact Gu5|split;[reflexivity|rewrite small_word by(unfold wrap;lia);exact Tu5]].
Qed.

 
Definition YdOp:specs:=[(strlit "u256_lt",tracked(fun _ _=>True)65(fun vs _ _ _=>[quad;quad]=List.map(shape_of(a:=64))vs));(strlit "udivmod",Ygt 2297);
(strlit "u256_to_digits",Ygt 200);(strlit "digits_divmod",tracked Yclv YaQx(fun _ _ _ _=>True));(strlit "digits_to_u256",Ygt 44)].
Lemma Ykmw F:@specs_ok F YdOp.
Proof.
apply specs_cons;[apply(Yg6m F _ _ _ _ _ YcXp);apply(@YaMl F _ _ _ _ _ YcXp);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_low F _ 2297 2297 _ _ _ Ye89);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_cons;[apply YgJt|apply specs_cons;[|apply specs_nil]]].
- eapply(fixed_low F _ 200 _ _ _ _ YcwQ);[vm_compute;reflexivity|vm_compute;discriminate].
- apply(fixed_low F _ 44 44 _ _ _ Ycd9);[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Definition Yaow:N:=YaQx+20000.
Ltac unknown_field:=match goal with |- match ?x with _=>_ end=>
let rec go t:=lazymatch t with match ?y with _=>_ end=>go y|EL _ _=>destruct t as[[?]|?|? ?];cbv iota beta end in go x end.
Ltac wide:=match goal with |-context[wordLang.word_op ?o(?a::?r)]=>let v:=eval cbn in(wordLang.word_op o(a::r))in change(wordLang.word_op o(a::r))with v;cbv iota beta end.
Ltac wwalk:=repeat first[progress lwalk|unknown_field|wide].
Ltac fin3 H:=try(apply H;unfold after,Yaow,YaQx,quick_long,quick_round in *;lia).
Theorem Ya7G F:@Ycm F YI(Yh guestFn_u256_divmod)Yaow.
Proof.
refine(Yta F YdOp 40 _[strlit "a";strlit "b"]_(Ykmw F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Yaow);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Yaow).
assert(Hx:forall k,k<=Yaow ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Yaow ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Yaow)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct(classic([quad;quad]=List.map(shape_of(a:=64)) [a;b]))as[Good|Bad].
- injection Good as A B;destruct(quad_words a A)as(a0 & a1 & a2 & a3 & ->);destruct(quad_words b B)as(b0 & b1 & b2 & b3 & ->);clear A B.
unfold guestFn_u256_divmod,YdOp;cbn[Yh body].
wwalk;fin3 Hx;fin3 Hr.
split;[vm_compute;discriminate|intros(-> & -> & -> & ->)].
match goal with E:(if word_cmp Equal(word_or(n2w 0)_)_ then _ else _)=n2w 0 |- _=>vm_compute in E;discriminate E end.
- unfold guestFn_u256_divmod,YdOp;cbn[Yh body].
wwalk;fin3 Hx;fin3 Hr;try contradiction.
Qed.
Definition Ya7F:N:=Yaow+100.
Theorem YbiX F:@Ycm F YI(Yh guestFn_u256_div)Ya7F.
Proof.
refine(Yta F[(strlit "u256_divmod",Ygt Yaow)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(YyI F _ _ _ _ _ YbUX(Ya7G F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_div;cbn[Yh body].
wwalk;unfold after,Ya7F in *;try lia.
Qed.
Print YaQx. Eval vm_compute in(YaQx,Yaow,Ya7F).
End Qabv.

Module QNT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp Qcek QbVa Qabv.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Definition YdOo:spec:=fun vs w kx kr=>(forall k,k<=YaQx ->kx k) /\([One;One;quad]=List.map(shape_of(a:=64))vs ->tracked Yclv YaQx(fun _ _ _ _=>True)vs w kx kr).
Lemma Ykmt F:@spec_ok F(strlit "digits_divmod")YdOo.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_ & H);refine(YgJt F ps body sh D s w vs kx kr M W L Sh(H _)).
pose proof Yclw as E;unfold YmF in E;rewrite E in D;injection D as <- _ _;exact Sh.
Qed.
Definition Ya7E:N:=Yaow+100.
Theorem YbiV F:@Ycm F YI(Yh guestFn_u256_mod)Ya7E.
Proof.
refine(Yta F[(strlit "u256_divmod",Ygt Yaow)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(YyI F _ _ _ _ _ YbUX(Ya7G F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_mod;cbn[Yh body].
wwalk;unfold after,Ya7E in *;try lia.
Qed.
Definition Yc3o:specs:=[(strlit "digits_divmod",YdOo);(strlit "u256_mod",Ygt Ya7E);(strlit "u256_to_digits",Ygt 200);
(strlit "mul64x64",Ygt 200);(strlit "u256_mul_full",Ygt 5000);(strlit "u256_add_carry",Ygt 500)].
Lemma YgJv F:@specs_ok F Yc3o.
Proof.
apply specs_cons;[apply Ykmt|apply specs_cons;[exact(YyI F _ _ _ _ _ mod_decl(YbiV F))|]].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _ YcwQ);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YgG4);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ full_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YfAe);[vm_compute;reflexivity|vm_compute;discriminate]|apply specs_nil].
Qed.
Definition Y1O:N:=Ya7E+20000.
Ltac fin4 H:=try(apply H;unfold after,Y1O,Ya7E,Yaow,YaQx,quick_long,quick_round in *;lia).
Lemma third_quad(x y z:panSem.v 64):[One;One;quad]=List.map(shape_of(a:=64)) [x;y;z] ->quad=shape_of z.
Proof. intro S;cbn[List.map]in S;exact(f_equal(fun l=>match l with[_;_;q]=>q|_=>One end)S). Qed.
Lemma nonzero_quad(a b c d:word 64):(if word_cmp Equal(word_or a(word_or b(word_or c(word_or d(n2w 0))))) (n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->~(a=n2w 0 /\b=n2w 0 /\c=n2w 0 /\d=n2w 0).
Proof. intros E(-> & -> & -> & ->);vm_compute in E;discriminate E. Qed.
Ltac nonzero:=match goal with |- four(panSem.RStruct[panSem.Val(Word ?a);_;_;_])_=>match goal with E:(if word_cmp Equal(word_or a(word_or ?b(word_or ?c(word_or ?d _))))_ then _ else _)=_ |- _=>exact(nonzero_quad a b c d E)end end.
Ltac modulus:=match goal with
|Bad:quad<>_ |- YdOo _ _ _ _=>split;[|let S:=fresh "Shp" in intro S;exfalso;exact(Bad(third_quad _ _ _ S))]
| |- YdOo _ _ _ _=>split;[|intros _;split;[split;[vm_compute;discriminate|]|split]]end.
Theorem YbiW F:@Ycm F YI(Yh guestFn_u256_mulmod)Y1O.
Proof.
refine(Yta F Yc3o 40 _[strlit "a";strlit "b";strlit "m"]_(YgJv F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Y1O);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Y1O).
assert(Hx:forall k,k<=Y1O ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Y1O ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Y1O)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_mulmod,Yc3o;cbn[Yh body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0 & m1 & m2 & m3 & ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Theorem YbwG F:@Ycm F YI(Yh guestFn_u256_addmod)Y1O.
Proof.
refine(Yta F Yc3o 40 _[strlit "a";strlit "b";strlit "m"]_(YgJv F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Y1O);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Y1O).
assert(Hx:forall k,k<=Y1O ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Y1O ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Y1O)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_addmod,Yc3o;cbn[Yh body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0 & m1 & m2 & m3 & ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Definition YbMX:N:=Y1O+100.
Theorem Yc3m F:@Ycm F YI(Yh guestFn_fn_mul)YbMX.
Proof.
refine(Yta F[(strlit "u256_mulmod",Ygt Y1O)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(YyI F _ _ _ _ _ YgqN(YbiW F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_fn_mul;cbn[Yh body].
wwalk;unfold after,YbMX in *;try lia.
Qed.
Eval vm_compute in(Ya7E,Y1O,YbMX).
End QNT.

Module QaSQ.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Definition YfXF:Yoa:=Ycn9 |+ (strlit "fn_mul",YbMX).
Lemma YiJD F:@Ydk F(YaZ YfXF).
Proof.
refine(YNr _ _ _ _ _).
- unfold Ycn9;apply sink_sound;[exact(Yg69 F)|apply List.Forall_app;exact(conj(Yf3Z F)(Y0n F))].
- refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yc3m F)].
Qed.
Definition Ydqs:=sink sharp_rows 300 YfXF(strlit "secp256k1_recover").
Definition YbXg:N:=Eval vm_compute in match YaZ Ydqs(strlit "secp256k1_recover")with Some n=>n|None=>0 end.
Lemma curve_checked:YcRV(YaZ Ydqs) "secp256k1_recover" YbXg=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem Yik8 F:@Ycm F YI(Yh guestFn_secp256k1_recover)YbXg.
Proof.
refine(Ycl8 Ydqs "secp256k1_recover" _ _ _ ltac:(vm_compute;reflexivity)curve_checked).
unfold Ydqs;apply sink_sound;[exact(YiJD F)|exact(Y0n F)].
Qed.
Print YbXg.
Definition YctB:N:=YRb 0.
Print YctB. Eval vm_compute in YctB.
Definition YaK0:N:=Eval vm_compute in YbXg+2*YctB+30000.
Print YaK0.
Definition YdXn:specs:=[(strlit "u256_is_zero",Ygt 200);(strlit "u256_lt",Ygt 200);(strlit "u256_gt",Ygt 300);
(strlit "heap_mark",Ygt 100);(strlit "alloc",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "rlp_put_u256",priced(fun _=>YaxB)(fun vs v=>written 1 41(YHE vs)v));
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);
(strlit "rlp_encode_word",priced(fun _=>380)(fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128)(fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390)(fun vs v=>written 1 9(YHE vs)v));
(strlit "keccak256",priced YaEc Ybfs);(strlit "secp256k1_recover",Ygt YbXg);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied)].
Lemma Ylck F:@specs_ok F YdXn.
Proof.
unfold YdXn;apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 300 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply YawN|apply specs_cons;[apply Y2G|apply specs_cons;[apply Yas7|]]].
apply specs_cons;[apply YcwT|apply specs_cons;[apply YaGX|apply specs_cons;[apply YbYn|]]].
apply specs_cons;[apply Ybt3|apply specs_cons;[apply Ybej|apply specs_cons;[apply Ycqu|]]].
apply specs_cons;[eapply(YyI F _ _ _ _ _);[look_up|exact(Yik8 F)]|].
apply specs_cons;[apply YaaL|apply specs_nil].
Qed.
End QaSQ.

Module QdeE.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Lemma Yg6O x:x<136 ->YRb x=YctB.
Proof. intro H;unfold YctB,YRb;rewrite N.div_small by exact H;reflexivity. Qed.
Definition YcZy:N:=48856.
Lemma YgtJ:YctB=YcZy. Proof. vm_compute;reflexivity. Qed.
Lemma YhUI(b x y z:word 64):(b+x+y+z-b)%w=(x+y+z)%w.
Proof. rewrite <-!WORD_ADD_ASSOC,(WORD_ADD_COMM b),WORD_ADD_SUB;reflexivity. Qed.
Lemma YdFp(x y:word 64)A B:w2n x<=A ->w2n y<=B ->A+B<?wrap=true ->w2n(x+y)%w<=A+B.
Proof. intros X Y W;apply N.ltb_lt in W;rewrite sum_value;lia. Qed.
Lemma YjnB p out:YaEc[p;panSem.Val(Word(n2w 64:word 64));out]=YcZy.
Proof. unfold YaEc;rewrite(Yg6O(w2n(n2w 64:word 64))eq_refl);exact YgtJ. Qed.
Lemma YlbN p(b x y z h:word 64)out:w2n x<=41 ->w2n y<=29 ->w2n z<=9 ->w2n h<=9 ->
YaEc[p;panSem.Val(Word(b+x+y+z-b+(h+n2w 1))%w);out]=YcZy.
Proof.
intros X Y Z T;rewrite YhUI;unfold YaEc.
pose proof(YdFp _ _ _ _ X Y eq_refl)as A;pose proof(YdFp _ _ _ _ A Z eq_refl)as B;pose proof(YdFp h(n2w 1)9 1 T(N.le_refl 1)eq_refl)as C;pose proof(YdFp _ _ _ _ B C eq_refl)as D.
rewrite(Yg6O _(N.le_lt_trans _ _ 136 D eq_refl));exact YgtJ.
Qed.
Local Opaque YRb.


Theorem Yg7i F:@Ycm F YI(Yh guestFn_recover_authority)YaK0.
Proof.
refine(Yta F YdXn 60 _[strlit "auth"]_(Ylck F)_).
intros vs w L;destruct vs as[|au[|? ?]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YaK0);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=YaK0).
assert(Hx:forall k,k<=YaK0 ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=YaK0 ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=YaK0)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_recover_authority,YdXn;cbn[Yh body].
lwalk.
all:try solve[apply Hx;unfold after,YaK0,YaxB in *;lia|apply Hr;unfold after,YaK0,YaxB in *;lia].
all:repeat match goal with
|H:_<=Yr3(w2n(n2w 20)) |- _=>change(Yr3(w2n(n2w 20:word 64)))with 1200 in H
|H:_<=Yjg(w2n(n2w 20)) |- _=>change(Yjg(w2n(n2w 20:word 64)))with 700 in H
|H:written 1 41 _ _ |- _=>destruct H as(_ & _ & H)
|H:written 1 9 _ _ |- _=>destruct H as(_ & _ & H)
|H:YGV 1 9 _ |- _=>destruct H as(_ & H)
|H:YNy _ _ |- _=>destruct H as(_ & _ & _ & H & _);change(w2n(n2w 20:word 64)+9)with 29 in H
end.
all:repeat match goal with
|H:_<=YaEc[_;panSem.Val(Word(n2w 64));_] |- _=>rewrite YjnB in H
|H:_<=YaEc[_;panSem.Val(Word(?b+?x+?y+?z-?b+(?h+n2w 1))%w);_] |- _=>rewrite YlbN in H by assumption end.
all:try solve[apply Hx;unfold after,YaK0,YaxB,YcZy,YbXg in *;lia|apply Hr;unfold after,YaK0,YaxB,YcZy,YbXg in *;lia].

Qed.
End QdeE.

Module Qb0M.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QLl Qml Qb6 Qay QQ QJ Qh4 QnC.

Import QaPE QaT8 QJ9 Q5y QbVd Qgi QmQ Qqf QbP QJ QQE Qdn.
Import QaxC Qau6 QDk QhM Qgl Qa1 QB9 QDV QJv QKE Q1c Q5k.
Import Q0K QUg QuR QczC QaaI QbL1 QKF Qt9 Q6k.
Import QadK Qbvn.
Import Qabn Q6Y QwZ Qnj QCU.
Import QaSQ QdeE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
 
Definition YcBy:=(Yae9 Yrg) |+ (strlit "recover_authority",YaK0).
Local Transparent low_rate.
Definition signer_flat:N:=Eval vm_compute in match low_rate Ycr1 YcBy with Some n=>n|None=>0 end.
Local Opaque low_rate.
Print signer_flat.
Lemma marked_checked:Yg1(low_rate Ycr1 YcBy)signer_flat=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylcj C n:Yg1(low_rate C YcBy)n=true ->Ya9G ->
covered_starts(fun _ _ s0 k=>Ych C QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)n).
Proof.
intros Q O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yh guestFn_set_delegation)s C YcBy _ n(YhP _ _ Q)s(reached_root _ _)).
refine(QuR.put_given _ _ _(strlit "recover_authority",YaK0) (YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm))_).
refine(YhB _ _ "recover_authority" _ _ _(Yfu _ _ _ _(Yg7i _)));vm_compute;reflexivity.
Qed.
Theorem signer_delegation:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych Ycr1 QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)signer_flat).
Proof. exact(Ylcj _ _ marked_checked). Qed.
End Qb0M.

Module QdT8.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match Ynd account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: Yg1(Ynd account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdT8.

Module QaZt.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QeO Qyf Qap QbK QaH QaE QDb QFP QfF.
Local Opaque evaluate Yi.

Import Qdi Qdu Q0Q.
Theorem YbDO {F}(s t:state 64 F)b j h k:
mapped s -> evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
Ysm s t(opcode_failed b j h) ->~YbM s t k -> Y5A t.
Proof.
intros M Run Work Event Placed.
destruct Event as(pc & z & exn & Pc & Fetch & Grade & Fail & _).
destruct(Ynt s t k(proj1 M)Run Work)as[Clean|(pc' & u & byte & n & Pc' & Fetch' & Call & W & End & Cost)].
{ contradiction. }
rewrite Pc in Pc';injection Pc' as <-.
set(at_call:=Ybj(Ya2 s)pc)in *.
rewrite Fetch in Fetch';injection Fetch' as B.
destruct(YgY at_call u _ n(proj1 M)Fetch Call W)as(y & price & G & [(rv & Ret & _)|(ex & m & Raised & Handler & _)]).
- rewrite Fail in Ret;discriminate.
- rewrite Fail in Raised;injection Raised as <- <-.
set(en:=YaY at_call(w2w b))in Fail.
assert(Mz:mapped z)by exact(YP _ _ _ _ Fail(M:mapped en)).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 caught u exn(proj1 Mz)Err Handler)as(err & ls & fin & rv & -> & Slot & Body & Out).
change(Y5A(Yl t));rewrite End,Out;exact(Ydui _ _ _ Body).
Qed.
Definition cold {F}(s:state 64 F):Prop:=forall ev rec,YD s ev -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=0.
Lemma YbQS {F}(s:state 64 F):Y5A s ->cold s.
Proof. intros St ev rec A R;exact(Yhbb s ev rec R St). Qed.
End QaZt.

Module Qbvr.
Import QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Q3k QRi.
Import Qt5 Qij Qqw QatO QaE8 Qd7 Qis Qa9U QaEH QaYN Q19 Qaco.
Import Qab4 Qa1T Qatc QGB QaTW Qht Qa03 Qa02 QaKE QaTb.
Import QaSw QaS8 QaYJ QaS7 QaIr QaA7 QR6 QQH QaDp QaBA Qawa QacC.
Import Qc1 Q6C QNg QjB QYI QaRQ QaAD QcH Qa8p QaV8 QaGx.
Import QFB Qy3 QEK FirstDirectRows QaJl Qaz5 QaSH QaVv QaNz QaBq Qazr QacP.
Import Qa7e QW4 QatD Qa7f Qbdz Qa9E Qbe3 QUA QalW QV6.
Import Q3F QbiP QY9 Qtt QXU Q3H QIH QbsQ QbsR QzD QLr.
Import QxF Qmc QkY QpN QG0 QD7 Qmq QoM QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK QoZ QhD QOg QKc QUS Q9w QTx.
Import Qh8 QuS QCx QQ9 QT7 Qyl QwA Qqk Qaag QOU.
Import Q6d Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import QYk QV2 QabL Q6q QJ8.
Import Qpu Qvf QzR Qmj Qid Qn9 Qqs.
Import Qv6 Qri Qcv QAe QcQ Qe7 QkI Qsy QtN QAX QBi.
Import Qgn QgB QiX QnL QAx Qqi QsY QCu.
Import QBP QAR QoL Qj4 QtZ QAM QBJ Qcj QiP.
Import QBD Qe0 QD4 Qzh QEV QFn QeG Qma.
Import QFg Qwg QFh QzG Qlo QCS.
Import Qpd QCe Qy8 QEI QK6 QH1 Q29.
Import QQl Q1F Q1O QUB.
Import QuE Q33 QyZ QKR.
Import Q4C Q8Z Qadk Qadl QacJ.
Import Qac7 Qac8 Qadm QDb Qs8 Qoj QJM QJD QvJ QKk.
Import QlA QjZ QKa QxT QvP QEy QML Qow QpY.
Import QCC QQ2 QB2 Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc QKC Qyj Q3I QBx Qyt Qkz QkE Qyp.
Import Qod Qq6 Q4z QW6 QXA QvA QkM Q5A.
Import QpT Q5z Q6B QPo QUo Qdn Q4G Q7i QUz QxP Qs4.
Import QvX Qb6 Qf2 Qyd QfD QkS QQK Qdx Qu6 QA7 Qrp QDt Q6b.
Import QZg QcY Qji QaeM QVa QaeG Qjb Qn3 QmT QU4.
Import Qdc Q77 QeS QmZ QdK QbP Qhp Qll Qio Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1 QfI Qjs Qd3.
Import QcJ Qlt Qjl Qfe Qoo Qog Qnm Qna QoO QoN.
Import QpC QoP QoV Qoe QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QiB QfE QqC.
Import QjC Qou QxI QnT Qjm QqB Qwj Qwu Qj5 Qf9.
Import Qw7 Qwa QxK QyF Qzx QhI QbD QdQ Qrm QnN QaP Qks.
Import QiG Qr7 Qfb Qi3 QAz Qvj MessageFields QhP QL6 Qkr QEU Qt1 QVC.
Import QJp QJY QOd QdH QU5 QA2 QhF QJg QJo Qzz.
Import Qfi QdG QlF Qae3 QZd Qiq Qyf QcE QAI Qok.
Import QbN Qbd QBO Q37 QHo QRg QQQ QSC.
Import Qeo Qn1 Qxx Q8x Qqr Qafh QTM QUc.
Import QzZ QmL Qya QlI Qdd Qu9 QGv QPg QPt QJq QLE Qm5 QBc Qsa.
Import QPZ Qsm QwM QOf QuU Qky Q5i Q5J QAD Q5x Q5w Q5K.
Import Q5L Q5j QDF QPy Qo9 QoJ.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import Qj0 Qhq QCJ QFm Qmw QL9 Qex Q5f Q5g Q3Q Q4R Q5h Q4X.
Import Q26 QNG QO0 Q0k Qnb QIp Qafi Q4m Q20 QXH Qa9O.
Import QbeM Qa7l QbdG QPh Qa68 QaSD Qaa3 Qnl Qpb Qeu Qw1.
Import Qmz Qlr Qot Qa91 Qbe4 Qa67 QvZ Qba3 QdP QG2 QTA.
Import QCD QjR QoB QkZ Qzj Qaw8 Qkg QNK Q3P Q9Z Qxi.
Import QbdH Qa92 Qk8 QpW Qv4 Qa7a Qa7b Qa1a QayA QaVq QaCq QfO.
Import Qbe5 QyJ Q8v QaHB Qbip Qxq QjN QaZA QLv QFp QQu QaZb Qbj7.
Import QbgS Qj3 QRJ Qtw QwU QjU Qec QkL Qbbf QapH.
Import Qmp QaNA QaCR Qv7 Qa15 Qgj QK7 Qkh QuC QvU.
Import Qlc QPM Qy9 Qsq QtC QiS Qnr QE7 Q2a Qxu.
Import QYm Q5E QrT Qwh QLx QFj QVG Q2Q Qh1 QSV QxX QyH QWY.
Import QQy.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qm7 Qcw Qm4 Qhk Q5u QeR QfY Qbs QnA Qcd.
Import QVO Qi7.
Import lemmas.
Import asm.
Import alignment.
Import QlB QZO QJt QUJ QLW Q2D Qto Qvp Quy Qve Qvo Qvt.
Import QuW Qug Qvi Qvh Qvs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnJ Qqx QiD Ql3 Qon Qru Qnq Qtv Qqd Qrs QtP.
Import Qj2 QjJ Qsr Qgf Quf Qpx Qpz QcX Qcn QlJ.
Import Qgt Qvb Qqu BBCopy QiF.
Import SourceSemantics.
Import QkB QpE BBPc Q5F Qsp QPf QZP Qzr Qu4 Qsc Qju Qgd.
Import QqP Qkm QRc QMB QVb Q5Z QalX Qyi Qmm Qazp QLy Q0F.
Import Qa5I QbgA Qa5J QVK Q7p QaRj QaKl QawO QbY QUu Qbj8.
Import Qbj9 QaX8 QaJh QaPZ QaPg Qbgz QaE6 QaM1 Q7d QmD.
Import QbiD Qbgy QaVk QXp Qa3i QaiJ QacO QBF QsK QeV QxQ QbgU.
Import Qa9W QaKI QXQ Qbgs QPY QWz QpV QbL QUL QRK QaRi.
Import QaX5 Qa9X QvG Qa7o QaUD Qbgt Qa3a Qbgu QU1 QQC.
Import QMa QKT QUV QaiY Qsb QbZ QaHA QbeN QkW QaVn QSX.
Import Qgg QFC QBe QbiC QmP QZi Qbgv QzY QSu QEr.
Import Qba4 QaDC Qbgw QSv Qa09 QE0 Qbgx QaRX.
Import QaRb QakG Qvg QeH Qas Qb9 QhC QFO Qa4D Qa4E.
Import Qa7n Qa5X Qa7p Qa7q Qa7r QbgT Qa93 Qa7m.
Import QcW Qcc Qq7 QjL Qjp QTS Qgx Q7B QEZ Qo3 Qku.
Import Qyh QaSz QA3 QHL QBw QCr Qlg Q3D QmK QiV Q2q.
Import QRs QX7 QaWs Qho QVS QcO Qkf QaE5 QaUA QoW QaH0.
Import Qk6 QhR QEj QaHx QaHv QaTc QdA Qga Qor QSU QbV.
Import Qit QaL Qiy QjF QcP Qbo QbU QdO QfF Qjt QjE.
Import QdS QgR Qhw QeT QeO Qkt Qbr QHg QHm QGN.
Import QJx Qpl Qdw QIS QuB QahS Qvn Q4t QiM QpA QaiV.
Import QOh QaY Ql4 Qrq Qail QahU QeL QaiD QE6 Qx9.
Import Qv8 Qvk QbK Qel QAB QFU Qdi QLO QAj Qkc.
Import QhH QHv QJR Qk7 QcL Qc6 QFV QNL QMD QBL.
Import QyP Qpp QHr Q2A QiU QahV Que QCW QI4 Q6P QAC.
Import Qgb Qbw QahI QUt QiY Qj6 QgZ Qad2 QwK Qdr QPL.
Import QB3 QPC Qwe QabE QEi QeN Qagw Qaf2 QMz Q7J QHj Qd1.
Import QaiE Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg.
Import QzF QajI QEB Qdt QJw QmJ QaX Qa7 Qia QpG Qp2.
Import Qb8 Qpf Qeq Qbh QaiN QZ1 Q2B Q3q QcK QaJ Qhz QcZ.
Import QOG Qaki Qaeg QO6 Qkq Qkx Qi1 Qq1 QYD.
Import Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qab1.
Import Q6W Qfc QdE Qre Qcl QaQ QiH Qbj.
Import Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw QmC Qer Qap Qox.
Import Qa1 QiT QaC QGF Qbp Qd6 QGO Qoq QdN Qeg QGs.
Import Qqe Qup Qr9 Qcf Qkl Qch QcR QbE QsD.
Import Qdy QOI Qcz Qeh QrO Qjy QO5 QgW QyG.
Import Qep Qdu Qca Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg QmV QdC.
Import QcB Qqj Qaam.
Import QQB Qab2 Qacm Qnz QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qkw Qaee Qaes.
Import Qaef Qom Qbv QZS Qxl Q8K Qet Qakh Qab3 QBE.
Import QoH Qbe QlM Qjg Qh9 QjP QdX Qi6 QbF.
Import QoT Qaet QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY.
Import Qkp Qxp QRW QBq QuN QGu QL4 Qt3 QMF QnQ QK1 QDE Qjz.
Import QeX QeJ Qfq Qbn QfV Qfh QgL Qgu Qaf Qd8.
Import Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg.
Import QcI ProtectedGlobal Qby Qcg Qax Qba Qfz QbG Qfj Qa0 Qc0.
Import Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae QbO QcS Qef.
Import Qbb QbI QdR QaO QaI Qda QcT QdD Qev.
Import Qco Qd4 Qau QU Qat Qak Qdo Qc8 QcF Qfl QaU Qbk.
Import Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM QgO Qfs QgQ Qgo QgT.
Import QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm.
Import Qg2 Qg4 QaN QgX Qg5 Qcm Qhc.
Import Qha Qhb QfP QaB Qhe Qg8 QcM QgN Qdq.
Import Qav Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import QbH QeY Qaw Qah Qhh Qb0 Qey Qg3 Qf5.
Import QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh.
Import Qej Qfd Qe3 Qa9 Qar Qb4 QeB Qeb Qfy.
Import QaD Qbx QaT QcV Qdk Qa4 Qbm QaG QaA Qbf.
Import Qf8 Qaz Qbc QjW QpP QaiT Qcq QaR QoI Q1l.
Import QaIv QaTg QaEI Qgw QgS QjY QaEg QaLS QaLT QaH2.
Import QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt.
Import QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs.
Import QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK Qf7 QaE.
Import QbQ Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ.
Import QaW Qac QbA QjA Qaa QN Qaq QdY Qa3 QaKk QuH Qaup.
Import Qj9 Qjf Qaj QG QZ QvO Qiz Q4Q Qrd QEv QEA QDH.
Import Qkv QaF Qek Q0Q QaLl Qzy QjI Q7I QjM QaH1 Qk4 Q5H.
Import QaWt Qa5H QasW QavU QamA QbdI QR3 QSg QWE QSy QZR.
Import QZ9 Q0a Q0l QZ8 Q0b Q3Y Q6a QPT QIA.













Import QPT QIA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3Y QaZt.
Definition YdlD {F}(x y:state 64 F)n:=(YatT(dec_clock x)y /\exists m,Yfv y m /\m+98<=n) \/
(exists m l,frames x l /\frames y(Datatypes.S l) /\Yfv y m /\m+98<=n) \/(YatT(dec_clock x)y /\cold y).
Definition call_result {F}(s t:state 64 F)ev rec:Prop:=
YdV s t ev rec /\Ydp t ev /\
((YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev+98<=spendable s ev) \/
exists child fresh kind msg,
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YG child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\Yiq t fresh ev rec kind msg /\Ydp t child /\
spendable t ev+spendable t child+100<=spendable s ev).
Lemma YhTg {F}(s t:state 64 F)ev rec:YG ev ->w2n rec+104<=w2n ev ->98<=spendable s ev ->
YlF(less98 s ev)t ev rec ->call_result s t ev rec.
Proof.
intros Fr Gap Pos(Obs & Len & Cases);pose proof(YcV5 s ev Fr Pos)as Eq.
split;[exact(proj1(YdDC s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A & B & C)|(child & fresh & kind & msg & A & B & C & D & E & G & H & I & J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem Yfzb input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
eval en Yan=Some(ValWord(w2w byte)) ->
YbL start x ->Y7 x ->Yln x ->reached QG.entry_call start Ycc x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yfv x credit ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
(forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->
clock y<=clock u ->mapped en ->Yaw x ev rec ->YhM en ev rec ->Yab en ev ->YG ev ->w2n rec+104<=w2n ev ->
(forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->Ybuo en ev rec z) /\
(forall z exn,evaluate(dispatcher,YaY en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->YatV en u ev rec)) ->
forall e,Ysm(dec_clock x)y e ->YSd e ->YSm e=false ->YR0 e=false ->
YdlD x y credit.
Proof.
intros D start NR Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(Y0e _ _)Pot)as(d & Input).
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya4 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:YhM en ev rec).
{ refine(YvK x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
assert(Em:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yej x en ev eq_refl Buf)Fr Gap)as(Success & Failure).
destruct(YHh(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaK(dec_clock x)ev rec tail)by exact(conj E(conj R(Qkv.Yim x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:YatV en(Yl y)ev rec ->spendable y ev+98<=spendable(dec_clock x)ev ->YdlD x y credit).
{ intros(Obs & _ & Et & Rt & _)Debit;left;split.
2:{ assert(Bit:YgO y ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
destruct(YbKu(dec_clock x)y ev rec tail origin stack credit 98 Nest Chain Et Rt Obs
ltac:(change(spendable y ev+1+YgO y ev rec+98<=spendable(dec_clock x)ev+1+YgO(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia)
(YOs x(dec_clock x)credit eq_refl eq_refl Pot))as(m & Pm & Le);exists m;split;[exact Pm|lia]. }
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez).
pose proof(Yj3(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct(Success z rv Body)as(Rich2 & Res);change(YlF(less98 en ev)(Yl z)ev rec)in Res;rewrite <-Ez in Res.
destruct(YhTg en(Yl y)ev rec Fr Gap Rich2 Res)as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & msg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
+ apply Stay;[refine(conj Obs(conj Len(conj Et(conj Rt _))));change(spendable(Yl y)ev<=spendable en ev);lia|exact Pay].
+ right;left;destruct Meter as(base & c & Mt & _).
assert(c=credit)as ->by(exact(YJn x c credit(proj1 Mt)Pot)).
destruct(proj2(YgtW x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m & Pm & Le) & n0 & Fx & Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- right;right;split;[|exact(YbQS y(YbDO(dec_clock x)y _ _ _ _ Mx Run W Event NC))].
pose proof Event as(p1 & z & exn & P1 & F1 & _ & Body & _).
pose proof(Yj3(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
pose proof(Failure z exn Body)as Put;change(YatV en(Yl u)ev rec)in Put.
assert(End':Yl u=Yl y)by(rewrite End;reflexivity);rewrite End' in Put.
destruct Put as(Obs & Al2 & Et & Rt & Sp).
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
exact(conj Et(conj Rt Obs)).
Qed.
Definition YeVw(start:S)lower(Kind:S->S->N->Prop):=
forall head x y,reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->YbL start x ->Y7 x ->Yln x ->
forall credit,Yfv x credit ->
forall j,source_work YI YU(dec_clock x)=Some j ->Kind(dec_clock x)y j ->
forall e,Ysm(dec_clock x)y e ->YSd e ->YSm e=false ->YR0 e=false ->
YdlD x y credit.
End Qbvr.

Module Qbyg.
Import QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Q3k QRi.
Import Qt5 Qij Qqw QatO QaE8 Qd7 Qis Qa9U QaEH QaYN Q19 Qaco.
Import Qab4 Qa1T Qatc QGB QaTW Qht Qa03 Qa02 QaKE QaTb.
Import QaSw QaS8 QaYJ QaS7 QaIr QaA7 QR6 QQH QaDp QaBA Qawa QacC.
Import Qc1 Q6C QNg QjB QYI QaRQ QaAD QcH Qa8p QaV8 QaGx.
Import QFB Qy3 QEK FirstDirectRows QaJl Qaz5 QaSH QaVv QaNz QaBq Qazr QacP.
Import Qa7e QW4 QatD Qa7f Qbdz Qa9E Qbe3 QUA QalW QV6.
Import Q3F QbiP QY9 Qtt QXU Q3H QIH QbsQ QbsR QzD QLr.
Import QxF Qmc QkY QpN QG0 QD7 Qmq QoM QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK QoZ QhD QOg QKc QUS Q9w QTx.
Import Qh8 QuS QCx QQ9 QT7 Qyl QwA Qqk Qaag QOU.
Import Q6d Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import QYk QV2 QabL Q6q QJ8.
Import Qpu Qvf QzR Qmj Qid Qn9 Qqs.
Import Qv6 Qri Qcv QAe QcQ Qe7 QkI Qsy QtN QAX QBi.
Import Qgn QgB QiX QnL QAx Qqi QsY QCu.
Import QBP QAR QoL Qj4 QtZ QAM QBJ Qcj QiP.
Import QBD Qe0 QD4 Qzh QEV QFn QeG Qma.
Import QFg Qwg QFh QzG Qlo QCS.
Import Qpd QCe Qy8 QEI QK6 QH1 Q29.
Import QQl Q1F Q1O QUB.
Import QuE Q33 QyZ QKR.
Import Q4C Q8Z Qadk Qadl QacJ.
Import Qac7 Qac8 Qadm QDb Qs8 Qoj QJM QJD QvJ QKk.
Import QlA QjZ QKa QxT QvP QEy QML Qow QpY.
Import QCC QQ2 QB2 Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc QKC Qyj Q3I QBx Qyt Qkz QkE Qyp.
Import Qod Qq6 Q4z QW6 QXA QvA QkM Q5A.
Import QpT Q5z Q6B QPo QUo Qdn Q4G Q7i QUz QxP Qs4.
Import QvX Qb6 Qf2 Qyd QfD QkS QQK Qdx Qu6 QA7 Qrp QDt Q6b.
Import QZg QcY Qji QaeM QVa QaeG Qjb Qn3 QmT QU4.
Import Qdc Q77 QeS QmZ QdK QbP Qhp Qll Qio Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1 QfI Qjs Qd3.
Import QcJ Qlt Qjl Qfe Qoo Qog Qnm Qna QoO QoN.
Import QpC QoP QoV Qoe QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QiB QfE QqC.
Import QjC Qou QxI QnT Qjm QqB Qwj Qwu Qj5 Qf9.
Import Qw7 Qwa QxK QyF Qzx QhI QbD QdQ Qrm QnN QaP Qks.
Import QiG Qr7 Qfb Qi3 QAz Qvj MessageFields QhP QL6 Qkr QEU Qt1 QVC.
Import QJp QJY QOd QdH QU5 QA2 QhF QJg QJo Qzz.
Import Qfi QdG QlF Qae3 QZd Qiq Qyf QcE QAI Qok.
Import QbN Qbd QBO Q37 QHo QRg QQQ QSC.
Import Qeo Qn1 Qxx Q8x Qqr Qafh QTM QUc.
Import QzZ QmL Qya QlI Qdd Qu9 QGv QPg QPt QJq QLE Qm5 QBc Qsa.
Import QPZ Qsm QwM QOf QuU Qky Q5i Q5J QAD Q5x Q5w Q5K.
Import Q5L Q5j QDF QPy Qo9 QoJ.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import Qj0 Qhq QCJ QFm Qmw QL9 Qex Q5f Q5g Q3Q Q4R Q5h Q4X.
Import Q26 QNG QO0 Q0k Qnb QIp Qafi Q4m Q20 QXH Qa9O.
Import QbeM Qa7l QbdG QPh Qa68 QaSD Qaa3 Qnl Qpb Qeu Qw1.
Import Qmz Qlr Qot Qa91 Qbe4 Qa67 QvZ Qba3 QdP QG2 QTA.
Import QCD QjR QoB QkZ Qzj Qaw8 Qkg QNK Q3P Q9Z Qxi.
Import QbdH Qa92 Qk8 QpW Qv4 Qa7a Qa7b Qa1a QayA QaVq QaCq QfO.
Import Qbe5 QyJ Q8v QaHB Qbip Qxq QjN QaZA QLv QFp QQu QaZb Qbj7.
Import QbgS Qj3 QRJ Qtw QwU QjU Qec QkL Qbbf QapH.
Import Qmp QaNA QaCR Qv7 Qa15 Qgj QK7 Qkh QuC QvU.
Import Qlc QPM Qy9 Qsq QtC QiS Qnr QE7 Q2a Qxu.
Import QYm Q5E QrT Qwh QLx QFj QVG Q2Q Qh1 QSV QxX QyH QWY.
Import QQy.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qm7 Qcw Qm4 Qhk Q5u QeR QfY Qbs QnA Qcd.
Import QVO Qi7.
Import lemmas.
Import asm.
Import alignment.
Import QlB QZO QJt QUJ QLW Q2D Qto Qvp Quy Qve Qvo Qvt.
Import QuW Qug Qvi Qvh Qvs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnJ Qqx QiD Ql3 Qon Qru Qnq Qtv Qqd Qrs QtP.
Import Qj2 QjJ Qsr Qgf Quf Qpx Qpz QcX Qcn QlJ.
Import Qgt Qvb Qqu BBCopy QiF.
Import SourceSemantics.
Import QkB QpE BBPc Q5F Qsp QPf QZP Qzr Qu4 Qsc Qju Qgd.
Import QqP Qkm QRc QMB QVb Q5Z QalX Qyi Qmm Qazp QLy Q0F.
Import Qa5I QbgA Qa5J QVK Q7p QaRj QaKl QawO QbY QUu Qbj8.
Import Qbj9 QaX8 QaJh QaPZ QaPg Qbgz QaE6 QaM1 Q7d QmD.
Import QbiD Qbgy QaVk QXp Qa3i QaiJ QacO QBF QsK QeV QxQ QbgU.
Import Qa9W QaKI QXQ Qbgs QPY QWz QpV QbL QUL QRK QaRi.
Import QaX5 Qa9X QvG Qa7o QaUD Qbgt Qa3a Qbgu QU1 QQC.
Import QMa QKT QUV QaiY Qsb QbZ QaHA QbeN QkW QaVn QSX.
Import Qgg QFC QBe QbiC QmP QZi Qbgv QzY QSu QEr.
Import Qba4 QaDC Qbgw QSv Qa09 QE0 Qbgx QaRX.
Import QaRb QakG Qvg QeH Qas Qb9 QhC QFO Qa4D Qa4E.
Import Qa7n Qa5X Qa7p Qa7q Qa7r QbgT Qa93 Qa7m.
Import QcW Qcc Qq7 QjL Qjp QTS Qgx Q7B QEZ Qo3 Qku.
Import Qyh QaSz QA3 QHL QBw QCr Qlg Q3D QmK QiV Q2q.
Import QRs QX7 QaWs Qho QVS QcO Qkf QaE5 QaUA QoW QaH0.
Import Qk6 QhR QEj QaHx QaHv QaTc QdA Qga Qor QSU QbV.
Import Qit QaL Qiy QjF QcP Qbo QbU QdO QfF Qjt QjE.
Import QdS QgR Qhw QeT QeO Qkt Qbr QHg QHm QGN.
Import QJx Qpl Qdw QIS QuB QahS Qvn Q4t QiM QpA QaiV.
Import QOh QaY Ql4 Qrq Qail QahU QeL QaiD QE6 Qx9.
Import Qv8 Qvk QbK Qel QAB QFU Qdi QLO QAj Qkc.
Import QhH QHv QJR Qk7 QcL Qc6 QFV QNL QMD QBL.
Import QyP Qpp QHr Q2A QiU QahV Que QCW QI4 Q6P QAC.
Import Qgb Qbw QahI QUt QiY Qj6 QgZ Qad2 QwK Qdr QPL.
Import QB3 QPC Qwe QabE QEi QeN Qagw Qaf2 QMz Q7J QHj Qd1.
Import QaiE Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg.
Import QzF QajI QEB Qdt QJw QmJ QaX Qa7 Qia QpG Qp2.
Import Qb8 Qpf Qeq Qbh QaiN QZ1 Q2B Q3q QcK QaJ Qhz QcZ.
Import QOG Qaki Qaeg QO6 Qkq Qkx Qi1 Qq1 QYD.
Import Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qab1.
Import Q6W Qfc QdE Qre Qcl QaQ QiH Qbj.
Import Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw QmC Qer Qap Qox.
Import Qa1 QiT QaC QGF Qbp Qd6 QGO Qoq QdN Qeg QGs.
Import Qqe Qup Qr9 Qcf Qkl Qch QcR QbE QsD.
Import Qdy QOI Qcz Qeh QrO Qjy QO5 QgW QyG.
Import Qep Qdu Qca Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg QmV QdC.
Import QcB Qqj Qaam.
Import QQB Qab2 Qacm Qnz QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qkw Qaee Qaes.
Import Qaef Qom Qbv QZS Qxl Q8K Qet Qakh Qab3 QBE.
Import QoH Qbe QlM Qjg Qh9 QjP QdX Qi6 QbF.
Import QoT Qaet QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY.
Import Qkp Qxp QRW QBq QuN QGu QL4 Qt3 QMF QnQ QK1 QDE Qjz.
Import QeX QeJ Qfq Qbn QfV Qfh QgL Qgu Qaf Qd8.
Import Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg.
Import QcI ProtectedGlobal Qby Qcg Qax Qba Qfz QbG Qfj Qa0 Qc0.
Import Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae QbO QcS Qef.
Import Qbb QbI QdR QaO QaI Qda QcT QdD Qev.
Import Qco Qd4 Qau QU Qat Qak Qdo Qc8 QcF Qfl QaU Qbk.
Import Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM QgO Qfs QgQ Qgo QgT.
Import QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm.
Import Qg2 Qg4 QaN QgX Qg5 Qcm Qhc.
Import Qha Qhb QfP QaB Qhe Qg8 QcM QgN Qdq.
Import Qav Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import QbH QeY Qaw Qah Qhh Qb0 Qey Qg3 Qf5.
Import QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh.
Import Qej Qfd Qe3 Qa9 Qar Qb4 QeB Qeb Qfy.
Import QaD Qbx QaT QcV Qdk Qa4 Qbm QaG QaA Qbf.
Import Qf8 Qaz Qbc QjW QpP QaiT Qcq QaR QoI Q1l.
Import QaIv QaTg QaEI Qgw QgS QjY QaEg QaLS QaLT QaH2.
Import QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt.
Import QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs.
Import QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK Qf7 QaE.
Import QbQ Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ.
Import QaW Qac QbA QjA Qaa QN Qaq QdY Qa3 QaKk QuH Qaup.
Import Qj9 Qjf Qaj QG QZ QvO Qiz Q4Q Qrd QEv QEA QDH.
Import Qkv QaF Qek Q0Q QaLl Qzy QjI Q7I QjM QaH1 Qk4 Q5H.
Import QaWt Qa5H QasW QavU QamA QbdI QR3 QSg QWE QSy QZR.
Import QZ9 Q0a Q0l QZ8 Q0b Q3Y Q6a QPT QIA.













Import QPT QIA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3Y QaZt Qbvr.
Theorem Ykp0 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YRS[60;59]start lower ->
forall byte,(byte=244 \/byte=250) ->YeVw start lower(YwF byte).
Proof.
intros D start U P Warm Core byte Which head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC & pc & b & Byte & Pc & Fetch & NE & NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Loop.
assert(Writer:List.In byte Yfi)by(unfold Yfi;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
refine(Yfzb input ctxt s0 k b x y credit j pc D ltac:(destruct Kind as[->| ->];discriminate)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Frame:Yl en=Yl x)by reflexivity.
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(proj2 Al)as Aligned.
pose proof Fetch as Fe.
pose proof(YWq input ctxt s0 k lower byte _ D Writer(Yc3r start lower byte Core Which)
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:Yqc en).
{ exact(YtM(Ybj(Ya2(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yqp bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame AW)
as(child & cur & aa & ak & _ & _ & _ & St & L).
pose proof(proj1 L)as T.
pose proof(Yiw _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:Yaw en ev rec)by(change(Yaw(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 en fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(YlL input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:Y7 en)by(change(Y7(Yl en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached Yz en(Yh(Yaz(w2n b)))h ->Yl h=Yl en ->
Yawy h(Yaz(w2n b))ev rec).
{ intros h Hit H;exact(Ya7I input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
split.
- refine(Yczo(w2n b)en u _ Kinds Fe Men _ _ Call).
{ intros a z Same(Pos & Res);split;[exact Pos|change(YlF(less98 en ev)(Yl z)ev rec);rewrite Same;exact Res]. }
intros h z r Hit H Body.
exact(YgJP input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned r eq_refl).
- refine(YcmK(w2n b)en u ev rec Kinds Fe Men Fr Gap _ Call).
intros h z r Hit H Body.
exact(YdOM input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned eq_refl).
Qed.
Theorem Ykpp input ctxt s0 k lower byte:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
byte<>253 ->List.In byte Yfi ->dispatch_ready byte(Ygmi lower byte)start lower ->
YeVw start lower(YwF byte).
Proof.
intros D start NR Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC & pc & b & Byte & Pc & Fetch & NE & NS).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Loop.
refine(Yfzb input ctxt s0 k b x y credit j pc D ltac:(rewrite Byte;exact NR)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YWq input ctxt s0 k lower byte _ D Writer Ready
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite <-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem Ykqc input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->YAs start lower ->
forall byte,(byte=241 \/byte=242) ->YeVw start lower(YwF byte).
Proof.
intros D start U P Warm Sites Paid byte Which.
apply(Ykpp input ctxt s0 k lower byte D).
{ destruct Which as[->| ->];discriminate. }
{ unfold Yfi;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap
u' Body' Low' Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same,<-E.
exact(YgKO input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len).
Qed.
Theorem Ya2L input ctxt s0 k cut(x y:S)n pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Y7 x ->Yln x ->Yfv x n ->
forall j,source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)) ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->YdlD x y n.
Proof.
intros D start(Layout & U & P & Warm & Light & Paid & Made & Clean & Wide & Above & Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
destruct(Ya4q(dec_clock x)y j C Run W)as(e & Event & _ & _).
assert(In:List.In(w2n b)YajN)by(rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[[->| ->]|[->| ->]];auto 40).
assert(N82:w2n b<>82)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(N83:w2n b<>83)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(NR:w2n b<>253)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
pose proof(Ydt7(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(YdSn b In N82 N83 e Kind)as(Need & Push & Imm).
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
- assert(Stay:YatT(dec_clock x)y)by(apply Yb2a;exact(YerE input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm)).
right;right;split;[exact Stay|].
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
destruct e as[q|b0 q|b0 q h].
+ exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event).
+ exfalso;pose proof Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez).
pose proof(Yj3(dec_clock x)p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct Bank as(ev & rec & tail & origin & stack & Live & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Ybev(Ybj(Ya2(dec_clock x))pc)z ev rec b rv In Short Mx Fr(proj1 Live)Body).
+ exact(YbQS y(YbDO(dec_clock x)y _ _ _ _ Mx Run W Event NC)).
- assert(Wr:YwF(w2n b)(dec_clock x)y j).
{ split;[exact NC|exists pc,b;split;[reflexivity|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]]. }
destruct Which as[V|Q].
+ exact(Ykqc input ctxt s0 k(cut+1)D U P Warm Light Paid _ V head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
+ destruct Light as(_ & _ & _ & _ & _ & _ & Look).
exact(Ykp0 input ctxt s0 k(cut+1)D U P Warm Look _ Q head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
Qed.
End Qbyg.

Module QaZu.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QDV QaZt Qbvr Qbyg QSU.
 
Definition Yafk {F}(s:state 64 F)q:=exists n l b,Yfv s n /\frames s l /\
b<=32 /\(b=32 \/cold s) /\q=n+64*N.of_nat l+b.
Lemma YGs {F}(s:state 64 F)n l:Yfv s n ->frames s l ->Yafk s(n+64*N.of_nat l+32).
Proof. intros P L;exists n,l,32;exact(conj P(conj L(conj(N.le_refl _) (conj(or_introl eq_refl)eq_refl)))). Qed.
Lemma YcKu {F}(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->Yafk s q ->Yafk t q.
Proof.
intros M G(n & l & b & P & L & B & C & Q).
exists n,l,b;refine(conj(YOs s t n G M P)(conj(YQw s t l M G L)(conj B(conj _ Q)))).
destruct C as[->|C];[left;reflexivity|right].
intros ev rec A R;unfold YD in A;rewrite G in A,R.
unfold YgO,Qbh.Ybh,Yj;rewrite M;exact(C ev rec A R).
Qed.
End QaZu.

Module QdT9.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QeO Qyf Qap QbK QaH QaE QDb QFP QfF.
Local Opaque evaluate Yi.

Import Qdi Qdu Q0Q.

Import QaF QaJ Que Qcw Qav QaZt.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}.
Definition YbI5(p:prog 64):=forall(s t:state 64 F)rv ev,
evaluate(p,s)=(Some(panSem.Return rv),t) ->YD t ev ->memory t(ev+n2w 104)%w=panSem.Word(n2w 0).
Lemma Yjoe p q:no_return p=true ->YbI5 q ->YbI5(Seq p q).
Proof.
intros N K s t v ev E A.
destruct(Ydl _ _ _ _ _(fun a b w H=>no_return_sound(p,a)N _ _ H w eq_refl)E)as(u & _ & Run).
exact(K u t v ev Run A).
Qed.
Lemma Yjn8 x sh e q:YbI5 q ->YbI5(Dec x sh e q).
Proof.
intros K s t v ev E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r z]eqn:T;injection E as -> <-;exact(K _ z v ev T A).
Qed.
Lemma Yjn9 x sh f args q:YbI5 q ->YbI5(DecCall x sh f args q).
Proof.
intros K s t v ev E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:T;injection E as -> <-;exact(K _ u v ev T A).
Qed.
Lemma Yjoi:YbI5(Seq(Store(Yfl(strlit "ev")104)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Proof.
intros s t v ev E A;destruct(YcM _ _ _ _ _ _ E)as(u & Run & Ret).
apply YoG in Ret;subst t;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in A.
rewrite(proj2(Ybi _ _ _ _ Run))in A.
exact(proj1(proj2(YbE s u _(panLang.Const(n2w 0))_(n2w 0)(Ydy s _ ev 104 A)eq_refl Run))).
Qed.
Lemma Yk6i:YbI5(Yh guestFn_op_selfdestruct).
Proof.
unfold Yh;cbn[guestFn_op_selfdestruct panLang.body].
repeat first[exact Yjoi|apply Yjn8|apply Yjn9|apply Yjoe;[reflexivity|]].
Qed.
End Return.
End QdT9.

Module QbBC.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QeO Qyf Qap QbK QaH QaE QDb QFP QfF.
Local Opaque evaluate Yi.

Import Qdi Qdu Q0Q.

Import QaF QaJ Que Qcw Qav QaZt.
Local Opaque evaluate Yi.

Import Qo3 Qyh QgZ QKe QdT9 QDV Q6a QIA.
Lemma Yk6h: YfR(n2w 255:word 64)dispatcher=Some(YYC 255,Some(YkV(strlit "op_selfdestruct"))).
Proof. vm_compute;reflexivity. Qed.
Lemma Yk6g:FLOOKUP Yi(strlit "op_selfdestruct")=Some(nil,(Yh guestFn_op_selfdestruct,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ya9Z {F}(s t:state 64 F)j pc(b:word 8):
mapped s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->~YbM s t j ->
w2n b=255 ->eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->cold t.
Proof.
intros M Run W NC Byte Pc Fetch.
destruct(Ya4q s t j(proj1 M)Run W)as(e & Event & _ & _).
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YDe s t j q(proj1 M)Run W Event).
- destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & End).
pose proof(Yj3 s p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
unfold w2w in Body;rewrite Byte in Body.
set(en:=YaY(Ybj(Ya2 s)p1)(n2w 255))in Body.
destruct(YkK _ _ _ Yk6h en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
destruct(Yakn _ _ en z rv(proj1 M)(YwS _ _ Yk6g)Body)as(v & last & E & Mem & G).
intros ev rec A R.
unfold YD in A;rewrite(f_equal(@globals 64 F)End:globals t=globals z),G in A.
pose proof(Yk6i _ last v ev E A)as Halt.
unfold YgO,Qbh.Ybh,Yj;rewrite(f_equal(@memory 64 F)End:memory t=memory z),Mem,Halt;destruct(_=?_);reflexivity.
- exact(YbQS t(YbDO s t _ _ _ _ M Run W Event NC)).
Qed.
End QbBC.

Module Qa0H.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QDV QaZt Qbvr Qbyg QSU.
Import QaZu QbBC.
End Qa0H.

Module Qabw.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT Qaw Q0M Qtk QuJ QqE QDs.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN Qyt.
Import Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA.
Import QkM Q5A QpT Q5z Q6B QPo QUo Qam Qdn Q4G.
Import Q7i QUz QxP.
Import words.
Import Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2 Qyd QiV QfD QFm QQK.
Import Qcc Q6b QcY QY9 Qdx Qu6 QA7 Qrp QkS Qbh QNw Qbj.
Import QaQ QaH QdG Qtt QQ Qa1 Q5M.
Import QcdY QiJ Qh4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import QaaX.
Import Qbh.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->Yfv s n ->P s p ->has_heap s ->
evaluate(YU,dec_clock s)=(None,u) ->Yoc u ->
source_work YI YU(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/(p'+98<=p /\exists m,Yfv u m /\m+98<=n) \/(p'+32<=p /\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:Y6H root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ych rate root start YU terminal.
Hypothesis Done:forall s t,reached root start YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Yfv s n ->P s p ->has_heap s ->reached root start Ycc s ->mapped s ->
evaluate(Ycc,s)=(r,t) ->r<>Some TimeOut ->source_work YI Ycc s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YbMh s n Pot)as Positive.
assert(Idle:forall x h,~Yoc x ->has_heap x ->evaluate(Ycc,x)=(r,t) ->source_work YI Ycc x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YbH7 x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Yoc s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as(v & G & NZ).
unfold Ycc in E,W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-Ybn,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite <-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Ycc u=Some h ->evaluate(Ycc,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as -> by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YamX _ _ _ B)]).
assert(Next:reached root start Ycc u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YP _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Yoc u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s -> 4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m(dear*p') (dear*p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
destruct Pay as[(Le & K)|[(Le & m' & Pm' & Dm)|(Le & K)]].
+ apply Step;assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(YJn u _ _ Pm Pm')as <-.
pose proof(N.mul_le_mono_l _ _(4+cheap)Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+ apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(YaQ YI Ycc u)as[h H].
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[apply YaKC in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(YamX _ _ _ B)];
change(While Yap YU)with Ycc in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YaKC in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yfv s n /\n<=cap /\P s p /\p<=tokens) ->
Ych rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Ycc _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YOs s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Ycc _ x))M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End Qabw.

Module Qcod.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 Qku Qyh Q0Q QoW QdA QaSz QA3 Qjf Qb8 QHL QaK Qek Qdi Qa1 Qbj QbF Qap Qca Qak QbK Qa5 QQ QMz QEB QbS Qbp QaH QBw QCr QJ Qlg Q3D QSU QN QG Qay Qbh QgS QmK Qaw.
Import SourceSemantics.
Import QiV QEv QEA QDH QcB QdC Q2q Qzy QRs QX7 QaWs.
Import Qho QVS QaLl QcO Qkf.
Import QaE5 QaUA QoW QaH0 Qk6 QhR QEj QaHx QaHv QaTc QdA Qga QjM QjI Qor QSU.
Import QbV Qa2 Qbp QdE Qit QaL Qiy QaQ Qac.
Import QjF QaA QcP Qbo Qah QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS.
Import QgR Qam Qao Qbg Qa6 QaV Qhw QeT.
Import Qd6 Qjg QeO QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.

Import QHg QHm QGN QJx Qpl Qdw QIS QlM.

Import QuB QahS.
Import Qvn Q4t Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QbS QhH QHv QJR.
Import Qk7 Qfq QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre QaE Qcl QaQ QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw.

Import QmC QaK Qer Qap Qox Qa1 QiT QaC QGF Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QcR QbE.
Import QsD.
Import Qdy QOI Qcz Qeh QrO.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx QbQ Qacn Qkw QbA.
Import Qaee.
Import Qaes Qaef Qom QaV Qbv.
Import QZS Qxl Q8K Qet Qakh.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import QoT Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Import Qxp QRW QBq.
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
Import Ast HostMemory.
Import QaIv QaTg QaEI Qgw Qk4 QgS.
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3.
Import QaKk QuH Qaup Qj9 Qjf Qaj QG.
Import panSem.
Import QvO Qiz.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import alignment.
Import SourceSemantics.
Import QjY Qap Qj9 Qeg QbZ QlB QZO QEZ.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.

Import QpE.
Import Qo3 BBPc Q5F Qsp Qor QPf QZP Qsc QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd.
Import QEv QEA QDH.
Import Qkv QaF Qek Q0Q QaLl Qzy QjI Q7I QjM QaH1 Q5H QSg QR3 QSy QaWt.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd QSg.
Import Qek QEv QEA QDH.

Import Qbe QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Qiw Q3k QRi Qel Qt5 QbV QaiY Qij Qqw QatO QaE8 Qd7 Qis Qbh Qa9U.
Import QaEH QaYN Qxu QU QeJ QZ Qbr Q19 Qaco Qab4 Qa1T Qbv QaS Qet.
Import QcK QbA QBE Qatc.
Import QlJ Qba QGB QaTW Qag QZO.
Import Qsb QVO QEZ.
Import Qht QeH Qau QaU QcI Qdg Qnz Qb4 Qbk Qa03 Qc8 Qa02.
Import QFj QaKE QaTb QaSw Qfq QaS8 QaYJ QaS7 QaIr QaA7 Qah QR6 QQH QaDp QaBA Qawa QuH QacC QdN Qaf Qc1 Q6C.
Import QaW QNg.
Import QjB QYI QaRQ QaAD Qcn Qac Qa3 Qao.
Import QcH Qaq.
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qan Qga Qm4 QaV8 Qhk QaV Qsg Qp1 QbZ QbS Qbp QCW QiU Qaa QkW QgS Que Qae.
Import QaGx QFB Qy3 QEK FirstDirectRows QEj QaG Qby Qaz QaD Qa6.
Import QiD QapH Qkm BBCopy QdA QuC QvU QaJl Qjf Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN Qc6 QRc Qaz5 Qk4 QaSH QaVv QaNz QaBq Qazr QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qgd QN QacP Qy9 QG Qay Qsq Qsc Qju Qaw.
Import Qgj Qa7e QW4 QatD Qa7f QY Qj9.
Import HostMemory.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import Qbdz Qa9E Qbe3 QUA.
Import Qyi Qmm.
Import Q4Q QalW Qrd QR3 QV6 Q3F QbiP.
Import QSg QWE QSy Q26 QHL Q3D QbK Qcc Qia Qq7 Qlg QjL Qjp QY9 Q0Q Q20.
Import Qb6 Qay QaH Qtt QXU Q3H QIH QbsQ QbsR QPT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaZt QIA.
Theorem YfBL input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
eval en Yan=Some(ValWord(w2w byte)) ->
YbL start x ->Yln x ->reached QG.entry_call start Ycc x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yfv x credit ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
charged_call start x y pc byte ->
(exists m,Yfv y m /\m+100<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya4 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:YhM en ev rec).
{ refine(YvK x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yej x en ev eq_refl Buf)Fr Gap)as((Next & Keep) & Ret).
destruct(proj1(Yei u y ev rec(f_equal(@Yx _)End)Next))as(Et & Rt & _).
assert(Obs:YdV(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YHh(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(Ya4q(dec_clock x)y j(proj1 Mx)Run W)as(e & Event & _ & _).
assert(Em:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+100<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez);pose proof(Yj3(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
left;change(spendable(Yl y)ev+100<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply YbQS;exact(YbDO(dec_clock x)y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:YgO y ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
refine(YbKu(dec_clock x)y ev rec tail origin stack credit 100 Nest(conj E(conj R(Qkv.Yim x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YOs x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+YgO y ev rec+100<=spendable(dec_clock x)ev+1+YgO(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
End Qcod.

Module IRLowerReadDebit.

Import Qzl.
Import QfT QpO Qpn.

Import Qtl.
Import Qf0 Qir Qx0.

Import QWI QKr Qui.
Import QLH.
Import Q5C QPd.
Import QBy.
Import Q1r.
Import Q4A.
Import QA0.
Import Q9M.









Import Qawl.

Import QawK.

Import Qmv.
Import QVq.






























Import QFq.
Import QCt.




Import Qauo Qvz QdY.



















Import QarE.
Import Qar2.
Import QFy QxW Qapa QrC Qaka.
Import Qsz.




Import Qn5.
Import QlY.






Import Qas8.
Import Qavs.

Import Qmy.














Import Qach.

Import Qk2 QOC Qim.
Import QaqM Qar4 Qapo QarG.
Import Qarm Q8H Qaf3 Qau8 QavN Qawb.


Import Qfw Qc7.
Import QkH Qg0.
Import Qg7 QfO.
Import Qlf QlQ QlR QiA.
Import Qlh Qh3 Qi5.

Import QhT.
Import QlS.
Import Qlx.
Import QlU Qhg.
Import Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp.
Import QmB QlD Qmi Qk3 Qjd QkU.
Import Qh6 Qnd Qo0 Qmx QlE.
Import Qud QtH QkA.


Import QyO Qgt.
Import Qsj QBI.
Import Qq8.
Import QBV QBW.
Import QB4 QBC.
Import QBu.
Import Qats.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qawi QhV.


Import QPq.
Import Qawm QavO QTy Qv3 Q0P Qsk.

Import QabI.
Import QKO.
Import QarH.
Import Qarb Qaqv Qaia.

Import Qzq Qse Qfk.
Import Qvc QCd Qc2.
Import QGp Q3m Q16.
Import Qth.
Import QaxN.

Import Qatj Qawq QL2 QoD.


Import Qww QaxP QNg.

Import QeS QmZ.

Import Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI.
Import Qh2.
Import Qhj Ql6.

Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjv Ql9.


Import Qf9 Qrv.


Import Qpw Qn3 Qp3.
Import QkR Qk0.
Import QvB QMi QiE QfC QzE Qq3.
Import Qpq Qjr.
Import QFQ QbY Qlb.
Import Qf1.
Import QnH.
Import QiB.


Import QMS.
Import QNk Qg1.


Import QOP.
Import QFl.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Q9A.
Import Qacg Qadf.
Import Qabf QLC QabF Qaar Qabh Qacj QJ1 QabS Q8E QKv QGK QvE QMh Qac5 QOt Qack.
Import Qlm Q2o QjT QLZ.
Import Q9C.
Import Q9D.
Import QXo.




Import Qit Qiy.




Import Qkt.


Import QO3 QQX.

Import QT2 QUi.
Import QUr.



Import QyW QVD.
Import QUN QN4.


Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.









Import QHg QHm QGN QJx QIS.



Import QXb QZL QZY.
Import Qaaw Qav6.


Import QQt.

Import Qab4.

Import QakF Qahi Qiu QabM Qaje Q95 QlG.

Import Qaco.
Import Qamt Qaot Qafx QWz.

Import QagM QFK Qae0 Qaim QZq.


Import Qnv Qkb.
Import QCD.
Import Qajf.

Import Ql3.
Import Qaou Qjn QanE.

Import QajH Q06.

Import QE6.
Import Qx9 Qv8.
Import Qvk.
Import QFU.
Import QLO QAj.
Import QHv.

Import QFV QNL.
Import QMD QyP.
Import QajV Qahf QBL.


Import Qkv.


Import QakS QafM.

Import QalE.
Import QacI Qamu.
Import QxG Q07.
Import Qakj.
Import Qsl.


Import Qatx.
Import QBO.


Import Q2N QIK QTV.
Import QXP QKc.

Import Qyh QRg.

Import Qor.


Import Qahp QQQ.
Import QSC QBw.
Import QCr.

Import Qon.

Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s.
Import QO9.
Import QRm.
Import Qaky.


Import QzD.
Import QWo.

Import QmT QlF QjC QLN Qdc.
Import QaoB.
Import Qaos.


Import QLr QuE.
Import QyZ Qq7 QAB.

Import QBe Qwn.

Import QPe.
Import Quv.



Import QxF.
Import Qakk.

Import QTg.

Import QajJ Q96 QamK QaoC.
Import Qqp QKo QkT.





Import Qafr Q3M Qaoy.


Import QRJ Qpp Qaab QG2 Qln QjN.
Import Qxq.
Import QagX Q4k.


Import Qs8.

Import Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA QnT.
Import QjZ QKa.
Import QxT.
Import QvP.
Import QEy QML.


Import QCC Qky.
Import QQ2.


Import QM0 Qh8.


Import QpY Qkc.
Import Q7B.
Import QahA.


Import QCx.
Import QalZ.
Import Qal0.
Import Qamh.
Import QamN.


Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm.
Import QOU Q1C QafL Q4S.

Import Q3J.
Import Qaof.
Import Qavc QWA.


Import QTI.

Import QuB QahS.

Import QaiV QOh Qail QahU.
Import QJR QaiD.


Import QahV.

Import QI4.
Import QAC.
Import QahI QUt.
Import Qad2.
Import QPL QPC.

Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj.
Import QaiE Qaet Qaf5 QaiW Qajr QzF.
Import QajI QEB.
Import Qdt Q35 QJw QmJ.
Import Qia.

Import QaiN Q3q.
Import QOG Qaki.
Import Qaeg QO6.
Import Qkq Qkx Qi1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre QEw.
Import QmC QGF.
Import Qr9.

Import Qch.
Import QsD.
Import Qdy QOI Qcz QrO.
Import Qjy QO5 QyG.
Import Qep.
Import Qld QC3 Qei Qfo QdF QoX.
Import Qsd QAU Qjq.
Import QmV Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn.
Import Qaee QjI.
Import Qaes Qaef.
Import Q8K Qakh.
Import QlM Qjg Qh9 QjP.
Import QhF.
Import Qab3 QafP Q7I Qxl.
Import QamZ Qla Qhw QaoY QapG QgM QTS QHr QZ1 Q2B QLI.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QaiU.

Import QjW.
Import QpP.
Import QaiT QoI Q1l.
Import QjM.
Import Qasy Qpl QauY QauZ Qau0 QR0.




Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QpK.



Import QoZ.


Import QhD Qf2.

Import QXi QO4.


Import Q0x.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QXC QXk.


Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qgw QV7.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QaR QGu.
Import QsU Qvn Qdj Qih.
Import QLs QBl QUY Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.
Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhG QhL QdX QQ8.
Import Qm3 QhH Qs9 QKw.
Import QmS Qv5 Qd1.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qfz.
Import Qfj Qa0 QbH.
Import Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qc8.
Import Qfl Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QgN Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qfv QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QUA.
Import QTw QRr Q5n Q5t Q5N.
Import Qpu Qgb Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71 Qaaf.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.

Import Qqe Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy.
Import QazJ.

Import Qatl Qatb.
Import QaX Qat QhI Qav QbD QdQ Qdr QcE.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP QaC.
Import QL6 Qkr.
Import QEU Qt1.

Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb Qjc QKh Qg6 Qa9 QbW QbI Qbm QaT.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn.
Import Qrd QB3.

Import QUS Qdu QayQ.
Import Qa7 QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QaM QdG Qdn Qb6 QqD QPo.
Import QkZ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qank.
Import QBE QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.
Import QiD Q5c QiH QGO QGs QdN.
Import Qayr QNK Qsr QayM Qoq Qup.
Import Qpb.
Import Qfq.
Import Ql2 QOR.
Import QBo QOY QPP QeE QaO QcD QbC Qb1.
Import Qgh QaI.
Import Qaxo.
Import Q9n Qaw0 QasR.
Import Q7S.
Import QNr QN1.
Import QKZ QayL.
Import Qgr.

Import QPs Q0n.

Import QgW Qcj QeV QtS QiY Qcf.
Import QacX.

Import Q39.
Import QYO QaDl.
Import Qbn Q9b QaA Qaq.
Import QKX QbyZ.

Import Q5d Q4c.
Import QatV Qbm2 Qa2W QMX.
Import QdV QKg.
Import Qbo Qbf QW9 QaO4.
Import QcF QiM Qdq Qdo Qbk QaU Qez QbB.
Import Qblo Q6C QacC QR6 Qnz Qw0 QcM.
Import Qb4.
Import QaBE Qa4g Qape.
Import Qaxt QZy QaoA.

Import QEj.
Import Q2D Qadp.

Import QoH QiU QaaD QaTM.
Import QvG QQC QeD QXQ Q8P QFb QdO Q4u QjF QajX QhJ Qa2 QaiY QpV QaG.
Import Qaup QRc QMB QbAh QZO QEZ.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics Parameters.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb.
Import QbAi QaVv QacP.
Import Q4Q Qyi Qmm.
Import Q5Z Qaol QUt Qxu QhY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition gas_drop {F}(h t:state 64 F)ev:=spendable t ev+100<=spendable h ev.
Lemma gas_drop_data {F}(h x y:state 64 F)ev:Yx y=Yx x ->gas_drop h x ev ->gas_drop h y ev.
Proof. intro Eq;unfold gas_drop,spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory y=memory x). Qed.
Lemma gas_drop_tail {F}(h x y:state 64 F)ev rec:gas_drop h x ev ->Yhd x y ev rec ->gas_drop h y ev.
Proof. intros A(_ & B);unfold gas_drop in *;lia. Qed.

 
Lemma charge_call_exact {F} e c(x u:state 64 F)ev:
mapped x ->YG ev ->YD x ev ->eval x e=Some(ValWord c) ->
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[e],x)=(None,u) ->
spendable u ev+w2n c=spendable x ev.
Proof.
intros M Fr V Arg Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & A & L & E & _ & ->).
cbn[extra.OPT_MMAP]in A;rewrite Arg in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in L.
destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(amount & Ev & W & ->).
injection Ev as <-.
exact(YaGa(set_locals ls(dec_clock x))z ev c v M Fr V W E).
Qed.

Lemma light_pop_return {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q rv:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=((Some(panSem.Return rv)),t) ->
exists u last,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
evaluate(q,u)=((Some(panSem.Return rv)),last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(YhH body start s t key sh _[]q _ Site E Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(YZU s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yb3N ev i Fr I). }
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YTY body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)];[|discriminate Bad].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YgC o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_access_return {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q rv:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=((Some(panSem.Return rv)),t) ->
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
(w=n2w 100 \/w=n2w 3000) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=((Some(panSem.Return rv)),last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q _ Site E Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(YbtU o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;refine(reader_invocation body start(fun u=>Yj u ev i=Yj s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)];[|discriminate Bad].
assert(W:exists w,v=ValWord w /\(w=n2w 100 \/w=n2w 3000)).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YbaZ _ _ v Body)as[Ev|Ev];eexists;(split;[exact Ev|auto]). }
destruct W as(w & -> & Price).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YQD o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj Price(conj eq_refl(conj Tail Ft))))] ]].
Qed.

Lemma charge_never_returns {F} args(x y:state 64 F)v:
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")args,x)=(Some(panSem.Return v),y) ->False.
Proof.
intro E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & rt & v0 & z & _ & _ & _ & Bad & _);discriminate Bad.
Qed.

Theorem light_tail_drop input ctxt s0 k fb T h t rv lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YjM(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function Ytc 3)T=true ->
(forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->exists amt,eval x(panLang.Var Local(strlit "c"))=Some(ValWord amt) /\100<=w2n amt) ->
reached QG.entry_call start fb h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=((Some(panSem.Return rv)),t) ->lower<=clock t ->
Ydp h ev ->gas_drop h t ev.
Proof.
intros D start Shape Ct Amount Root Bh U P Run Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
set(r:=Some(panSem.Return rv))in *;assert(Good:Yaf r)by exact Logic.I;assert(Lf:YaU r)by exact Logic.I.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:Yhd h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_return _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ rv Ms S0 Bh Run)
as(u1 & l1 & S1 & M1 & B1 & K1 & R1 & F1).
apply(gas_drop_data h l1 t ev(f_equal(@Yx _)F1)).
pose proof(Yph h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(YbtX _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & K2 & A2 & _ & R2 & F2).
apply(gas_drop_data h l2 l1 ev(f_equal(@Yx _)F2)).
pose proof(Yph h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_return _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ rv Ms S2 B2 R2)
as(u3 & l3 & c & S3 & M3 & B3 & K3 & Price & Loc3 & R3 & F3).
apply(gas_drop_data h l3 l2 ev(f_equal(@Yx _)F3)).
pose proof(Yph h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Fee:Yd9(effect_function Ytc 2)YjM=true)by(vm_compute;reflexivity).
assert(Ch:Yd9(effect_function YcE 2)YjM=true /\
keeps_local(strlit "addr")YjM=true /\keeps_local(strlit "c")YjM=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & Ro)|(u4 & E & S4 & R4)].
{ injection Ro as <-;exfalso;exact(charge_never_returns _ _ _ _ E). }
destruct(YaRW u3 u4 h ev rec YjM 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & _).
pose proof(YFp h u3 u4 ev rec G3(YCg YjM u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as Gh.
assert(Drop:gas_drop h u4 ev).
{ destruct(Amount u3 c C3 Price)as(amt & Arg & Pos).
pose proof(charge_call_exact _ amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Arg E)as Paid.
pose proof(proj2 G3)as Before;unfold gas_drop;lia. }
assert(G4:Yhd u4 u4 ev rec)by exact(conj(proj1 Gh)(N.le_refl _)).
pose proof(Yqa YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & Ro)|(u5 & E5 & S5 & R5)].
{ injection Ro as <-;exfalso;exact(YSX u4 l3 _ M4 E5 Good). }
destruct(YbtV u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
pose proof(Ycrg u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:Yhd u4 u5 ev rec).
{ apply(Yph u4 u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)].
2:{ discriminate Bad. } apply(gas_drop_data h last l3 ev(f_equal(@Yx _)Ft)).
pose proof(YgC h u5 en ev rec eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YbZQ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:Yhd u4 z ev rec).
{ apply(Yph u4 en z ev rec(Ymo u4 u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
exact(Y1a input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(Ymo u4 z u6 ev rec eq_refl Z)as G6.
refine(gas_drop_tail h u4 last ev rec Drop _);exact(YFp u4 u6 last ev rec G6(YCg T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.

Theorem light_ext_drop input ctxt s0 k fb e chg T h t rv lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function Ytc 3)T=true ->
Yd9(effect_function YcE 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yd9(effect_function Ytc 2)chg=true ->
chg=panLang.Call(Some(None,None))(strlit "charge_gas")[e] ->
(forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->exists amt,eval x e=Some(ValWord amt) /\100<=w2n amt) ->
Yah bs tx ->
reached QG.entry_call start fb h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=((Some(panSem.Return rv)),t) ->lower<=clock t ->
Ydp h ev ->gas_drop h t ev.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Shc Amount Order Root Bh Sponge U P Run Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
set(r:=Some(panSem.Return rv))in *;assert(Good:Yaf r)by exact Logic.I;assert(Lf:YaU r)by exact Logic.I.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:Yhd h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_return _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ rv Ms S0 Bh Run)
as(u1 & l1 & S1 & M1 & B1 & K1 & R1 & F1).
apply(gas_drop_data h l1 t ev(f_equal(@Yx _)F1)).
pose proof(Yph h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(YbtX _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & K2 & A2 & _ & R2 & F2).
apply(gas_drop_data h l2 l1 ev(f_equal(@Yx _)F2)).
pose proof(Yph h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_return _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ rv Ms S2 B2 R2)
as(u3 & l3 & c & S3 & M3 & B3 & K3 & Price & Loc3 & R3 & F3).
apply(gas_drop_data h l3 l2 ev(f_equal(@Yx _)F3)).
pose proof(Yph h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & Ro)|(u4 & E & S4 & R4)].
{ injection Ro as <-;exfalso;rewrite Shc in E;exact(charge_never_returns _ _ _ _ E). }
destruct(YaRW u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & _).
pose proof(YFp h u3 u4 ev rec G3(YCg chg u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as Gh.
assert(Drop:gas_drop h u4 ev).
{ destruct(Amount u3 c C3 Price)as(amt & Arg & Pos).
pose proof(charge_call_exact _ amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Arg(eq_ind _(fun q=>evaluate(q,u3)=(None,u4))E _ Shc))as Paid.
pose proof(proj2 G3)as Before;unfold gas_drop;lia. }
assert(G4:Yhd u4 u4 ev rec)by exact(conj(proj1 Gh)(N.le_refl _)).
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & Ro)|(u5 & E5 & S5 & R5)].
{ injection Ro as <-;exfalso;exact(YSX u4 l3 _ M4 E5 Good). }
destruct(YbtV u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
pose proof(YeFp u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c _ M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
pose proof(Ycrg u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:Yhd u4 u5 ev rec).
{ apply(Yph u4 u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)].
2:{ discriminate Bad. } apply(gas_drop_data h last l3 ev(f_equal(@Yx _)Ft)).
pose proof(YgC h u5 en ev rec eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz & _).
assert(Cache:YfC en tx(YE bs)).
{ exact(YiI u5 en _ _ eq_refl Cache5). }
assert(Z:Yhd u4 z ev rec).
{ apply(Yph u4 en z ev rec(Ymo u4 u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
refine(YbJj input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Gap Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
Cache(YdD u5 en _ _ eq_refl Idx5)Order Kaddr
ltac:(rewrite Off;change(w2n Yy)with scratchStart;lia)ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body _ _).
rewrite Slot by exact I;lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(Ymo u4 z u6 ev rec eq_refl Z)as G6.
refine(gas_drop_tail h u4 last ev rec Drop _);exact(YFp u4 u6 last ev rec G6(YCg T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End IRLowerReadDebit.

Module Qcoe.

Import Qzl.
Import QfT QpO Qpn.

Import Qtl.
Import Qf0 Qir Qx0.

Import QWI QKr Qui.
Import QLH.
Import Q5C QPd.
Import QBy.
Import Q1r.
Import Q4A.
Import QA0.
Import Q9M.









Import Qawl.

Import QawK.

Import Qmv.
Import QVq.






























Import QFq.
Import QCt.




Import Qauo Qvz QdY.



















Import QarE.
Import Qar2.
Import QFy QxW Qapa QrC Qaka.
Import Qsz.




Import Qn5.
Import QlY.






Import Qas8.
Import Qavs.

Import Qmy.














Import Qach.

Import Qk2 QOC Qim.
Import QaqM Qar4 Qapo QarG.
Import Qarm Q8H Qaf3 Qau8 QavN Qawb.


Import Qfw Qc7.
Import QkH Qg0.
Import Qg7 QfO.
Import Qlf QlQ QlR QiA.
Import Qlh Qh3 Qi5.

Import QhT.
Import QlS.
Import Qlx.
Import QlU Qhg.
Import Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp.
Import QmB QlD Qmi Qk3 Qjd QkU.
Import Qh6 Qnd Qo0 Qmx QlE.
Import Qud QtH QkA.


Import QyO Qgt.
Import Qsj QBI.
Import Qq8.
Import QBV QBW.
Import QB4 QBC.
Import QBu.
Import Qats.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qawi QhV.


Import QPq.
Import Qawm QavO QTy Qv3 Q0P Qsk.

Import QabI.
Import QKO.
Import QarH.
Import Qarb Qaqv Qaia.

Import Qzq Qse Qfk.
Import Qvc QCd Qc2.
Import QGp Q3m Q16.
Import Qth.
Import QaxN.

Import Qatj Qawq QL2 QoD.


Import Qww QaxP QNg.

Import QeS QmZ.

Import Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI.
Import Qh2.
Import Qhj Ql6.

Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjv Ql9.


Import Qf9 Qrv.


Import Qpw Qn3 Qp3.
Import QkR Qk0.
Import QvB QMi QiE QfC QzE Qq3.
Import Qpq Qjr.
Import QFQ QbY Qlb.
Import Qf1.
Import QnH.
Import QiB.


Import QMS.
Import QNk Qg1.


Import QOP.
Import QFl.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Q9A.
Import Qacg Qadf.
Import Qabf QLC QabF Qaar Qabh Qacj QJ1 QabS Q8E QKv QGK QvE QMh Qac5 QOt Qack.
Import Qlm Q2o QjT QLZ.
Import Q9C.
Import Q9D.
Import QXo.




Import Qit Qiy.




Import Qkt.


Import QO3 QQX.

Import QT2 QUi.
Import QUr.



Import QyW QVD.
Import QUN QN4.


Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.









Import QHg QHm QGN QJx QIS.



Import QXb QZL QZY.
Import Qaaw Qav6.


Import QQt.

Import Qab4.

Import QakF Qahi Qiu QabM Qaje Q95 QlG.

Import Qaco.
Import Qamt Qaot Qafx QWz.

Import QagM QFK Qae0 Qaim QZq.


Import Qnv Qkb.
Import QCD.
Import Qajf.

Import Ql3.
Import Qaou Qjn QanE.

Import QajH Q06.

Import QE6.
Import Qx9 Qv8.
Import Qvk.
Import QFU.
Import QLO QAj.
Import QHv.

Import QFV QNL.
Import QMD QyP.
Import QajV Qahf QBL.


Import Qkv.


Import QakS QafM.

Import QalE.
Import QacI Qamu.
Import QxG Q07.
Import Qakj.
Import Qsl.


Import Qatx.
Import QBO.


Import Q2N QIK QTV.
Import QXP QKc.

Import Qyh QRg.

Import Qor.


Import Qahp QQQ.
Import QSC QBw.
Import QCr.

Import Qon.

Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s.
Import QO9.
Import QRm.
Import Qaky.


Import QzD.
Import QWo.

Import QmT QlF QjC QLN Qdc.
Import QaoB.
Import Qaos.


Import QLr QuE.
Import QyZ Qq7 QAB.

Import QBe Qwn.

Import QPe.
Import Quv.



Import QxF.
Import Qakk.

Import QTg.

Import QajJ Q96 QamK QaoC.
Import Qqp QKo QkT.





Import Qafr Q3M Qaoy.


Import QRJ Qpp Qaab QG2 Qln QjN.
Import Qxq.
Import QagX Q4k.


Import Qs8.

Import Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA QnT.
Import QjZ QKa.
Import QxT.
Import QvP.
Import QEy QML.


Import QCC Qky.
Import QQ2.


Import QM0 Qh8.


Import QpY Qkc.
Import Q7B.
Import QahA.


Import QCx.
Import QalZ.
Import Qal0.
Import Qamh.
Import QamN.


Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm.
Import QOU Q1C QafL Q4S.

Import Q3J.
Import Qaof.
Import Qavc QWA.


Import QTI.

Import QuB QahS.

Import QaiV QOh Qail QahU.
Import QJR QaiD.


Import QahV.

Import QI4.
Import QAC.
Import QahI QUt.
Import Qad2.
Import QPL QPC.

Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj.
Import QaiE Qaet Qaf5 QaiW Qajr QzF.
Import QajI QEB.
Import Qdt Q35 QJw QmJ.
Import Qia.

Import QaiN Q3q.
Import QOG Qaki.
Import Qaeg QO6.
Import Qkq Qkx Qi1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre QEw.
Import QmC QGF.
Import Qr9.

Import Qch.
Import QsD.
Import Qdy QOI Qcz QrO.
Import Qjy QO5 QyG.
Import Qep.
Import Qld QC3 Qei Qfo QdF QoX.
Import Qsd QAU Qjq.
Import QmV Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn.
Import Qaee QjI.
Import Qaes Qaef.
Import Q8K Qakh.
Import QlM Qjg Qh9 QjP.
Import QhF.
Import Qab3 QafP Q7I Qxl.
Import QamZ Qla Qhw QaoY QapG QgM QTS QHr QZ1 Q2B QLI.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QaiU.

Import QjW.
Import QpP.
Import QaiT QoI Q1l.
Import QjM.
Import Qasy Qpl QauY QauZ Qau0 QR0.




Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QpK.



Import QoZ.


Import QhD Qf2.

Import QXi QO4.


Import Q0x.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QXC QXk.


Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qgw QV7.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QaR QGu.
Import QsU Qvn Qdj Qih.
Import QLs QBl QUY Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.
Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhG QhL QdX QQ8.
Import Qm3 QhH Qs9 QKw.
Import QmS Qv5 Qd1.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qfz.
Import Qfj Qa0 QbH.
Import Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qc8.
Import Qfl Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QgN Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qfv QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QUA.
Import QTw QRr Q5n Q5t Q5N.
Import Qpu Qgb Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71 Qaaf.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.

Import Qqe Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy.
Import QazJ.

Import Qatl Qatb.
Import QaX Qat QhI Qav QbD QdQ Qdr QcE.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP QaC.
Import QL6 Qkr.
Import QEU Qt1.

Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb Qjc QKh Qg6 Qa9 QbW QbI Qbm QaT.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn.
Import Qrd QB3.

Import QUS Qdu QayQ.
Import Qa7 QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QaM QdG Qdn Qb6 QqD QPo.
Import QkZ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qank.
Import QBE QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.
Import QiD Q5c QiH QGO QGs QdN.
Import Qayr QNK Qsr QayM Qoq Qup.
Import Qpb.
Import Qfq.
Import Ql2 QOR.
Import QBo QOY QPP QeE QaO QcD QbC Qb1.
Import Qgh QaI.
Import Qaxo.
Import Q9n Qaw0 QasR.
Import Q7S.
Import QNr QN1.
Import QKZ QayL.
Import Qgr.

Import QPs Q0n.

Import QgW Qcj QeV QtS QiY Qcf.
Import QacX.

Import Q39.
Import QYO QaDl.
Import Qbn Q9b QaA Qaq.
Import QKX QbyZ.

Import Q5d Q4c.
Import QatV Qbm2 Qa2W QMX.
Import QdV QKg.
Import Qbo Qbf QW9 QaO4.
Import QcF QiM Qdq Qdo Qbk QaU Qez QbB.
Import Qblo Q6C QacC QR6 Qnz Qw0 QcM.
Import Qb4.
Import QaBE Qa4g Qape.
Import Qaxt QZy QaoA.

Import QEj.
Import Q2D Qadp.

Import QoH QiU QaaD QaTM.
Import QvG QQC QeD QXQ Q8P QFb QdO Q4u QjF QajX QhJ Qa2 QaiY QpV QaG.
Import Qaup QRc QMB QbAh QZO QEZ.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics Parameters.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb.
Import QbAi QaVv QacP.
Import Qyi Qmm.
Import Q5Z Q4Q Qaol QbxY QSy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import IRLowerReadDebit.

Theorem Yht5(op:account_operation)input ctxt s0 k lower(s t:S)ev rec z rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->(op=ReadBalance \/op=ReadHash) ->
eval s Yan=Some(ValWord(YP0 op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->YG ev ->w2n rec+104<=w2n ev ->
YPZ s ev rec ->Ydp s ev ->
evaluate(dispatcher,YaY s(YP0 op))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al Disp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & LF & LH).
assert(Route:exists cost,YfR(YP0 op)dispatcher=Some(cost,Some(YkV(Ya1I op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(Ya1I op)=Some([],(Yh(YcGo op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YTs _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
refine(QIA.YcZk s z _ _ _ rv ev Route Fn Ms _ Disp).
intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(YP0 op))))in *.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)).
assert(Amount:forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->
exists amt,eval x(panLang.Var Local(strlit "c"))=Some(ValWord amt) /\100<=w2n amt).
{ intros x c C Which0;exists c;split;[exact C|destruct Which0 as[->| ->];vm_compute;discriminate]. }
change(gas_drop h y ev);destruct Which as[->| ->].
- exact(light_tail_drop input ctxt s0 k _ YCA h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tail_meter_checks)Amount Site Bh U P Body Time Al).
- exact(light_tail_drop input ctxt s0 k _ QjY.hash_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tail_meter_checks)Amount Site Bh U P Body Time Al).
Qed.

Example size_charge_shape:YBq=
panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Op asm.Add[panLang.Var Local(strlit "c");Const(n2w 100)]].
Proof. vm_compute;reflexivity. Qed.

 
Theorem Ylc3 input ctxt s0 k lower(s t:S)ev rec z rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 59)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->YG ev ->w2n rec+104<=w2n ev ->
YPZ s ev rec ->Ydp s ev ->
evaluate(dispatcher,YaY s(n2w 59))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Head Al Disp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & LF & LH).
assert(Route:exists cost,YfR(n2w 59)dispatcher=Some(cost,Some(YkV(strlit "op_extcodesize"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_extcodesize")=Some([],(Yh guestFn_op_extcodesize,One)))by(vm_compute;reflexivity).
pose proof(YTs _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
refine(QIA.YcZk s z _ _ _ rv ev Route Fn Ms _ Disp).
intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 59))))in *.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
pose proof(proj1(proj2 LF))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k s D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)).
assert(Amount:forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->
exists amt,eval x(panLang.Op asm.Add[panLang.Var Local(strlit "c");Const(n2w 100)])=Some(ValWord amt) /\100<=w2n amt).
{ intros x c C Which0;unfold Ya in C;cbn[eval extra.OPT_MMAP];rewrite C;
destruct Which0 as[->| ->];eexists;(split;[reflexivity|vm_compute;discriminate]). }
destruct size_checks as(_ & Cc & Ka & Kc);destruct size_meter_checks as(Ct & Fee).
change(gas_drop h y ev).
exact(light_ext_drop input ctxt s0 k _ _ YBq size_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct Cc Ka Kc Fee size_charge_shape Amount Order Site Bh Floor U P Body Time Al).
Qed.
End Qcoe.

Module Qcof.
Import Qa04.







Import Qank QaW.
Import Qiq Qf9 Qax QcL Q7S QaXR QaoA Qpd.
Import QZq QHj QiY QB3.
Import QaAl Qbf.
Import QavQ QeV QoH.
Import QaVf QaIq.
Import Qasy Qbex.

Import Qbnj.

Import Qasz Qau Qclk Qcll.
Import QaKO.
Import Qxp QpV QdN Ql3 QjM QdO.
Import QaTN QhS Qclm Qcln QbAi Qadp Qaw.
Import QbDd.
Import Q0R Q7K Qom Qon QaiY Qao Qbv.


Import Qa4j Qa5u Qaup QRc QMB QbHp QbHq QZO QEZ.
Import Q2D QW4 QVO Qfq.
Import Qel Qbr6 QiD QlB QUk.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics Parameters.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb.
Import Qaz5.
Import Q5Z Q4Q Qyi Qmm.
Import Qaph QaHY QLx Qxu QgS Qrd QbxY QV6 QR3 QSy Q3Q.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fits_nil {F}(s:state 64 F):fits[]s.
Proof. intros x i Q;discriminate Q. Qed.
Example YcMq:Y6u(strlit "add_sat")(List.map(erange 6[(strlit "acc",(100,3000));(strlit "w",(0,576460752303423487))])
[panLang.Op asm.Add[panLang.Var Local(strlit "acc");panLang.Const(n2w 100);Panop Mul[panLang.Const(n2w 3);panLang.Var Local(strlit "w")]];
panLang.RField 0(panLang.Var Local(strlit "x"))])=Some(200,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_returned {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->returned r ->
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept s u ev /\locals u=locals s |+ (key,w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Rt;assert(Fl:Yaf r)by(destruct r as[[]|];cbn in *;tauto).
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(YhH body start s t key sh _[]q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:kept s z ev).
{ intros i I;pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(YZU s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yb3N ev i Fr I). }
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YTY body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[|destruct Rt].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(YgC o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma reader_returned {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->returned r ->
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept s u ev /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last /\
(forall env i,fits env s ->Y6u f(List.map(erange 6 env)es)=Some i ->exists n,w=ValWord n /\YaBH n i).
Proof.
intros Ar Mst Site Bs E Rt;assert(Fl:Yaf r)by(destruct r as[[]|];cbn in *;tauto).
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.

destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=fun y:state 64 F=>Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b y /\kept s y ev).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx(B & P);split;[exact(YbtU o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|intros i I;unfold Yj;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact(P i I)]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs(fun _ _=>eq_refl))Entry Body Fl0)as(Qz & Slot).
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
- exists(set_var key v(set_locals(locals s)z)),last,v.
refine(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YQD o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail(conj Ft _))))))).
intros env i Fit R;destruct Entry as(vs & A & L & _);exact(Ya8z s z f es vs bd ls rt v env i Ms Fit A L Body R).
- destruct Rt.
Qed.

Theorem bindings_returned {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
mapped h ->Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->returned r ->
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept h u ev /\Ya u(strlit "addr")(ev+n2w 240)%w /\(Ya u(strlit "acc")c /\exists k,Ya u(strlit "cost")k /\100<=w2n k) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Bh Run Rt;assert(Good:Yaf r)by(destruct r as[[]|];cbn in *;tauto).
set(Post:=fun t:state 64 F=> exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept h u ev /\Ya u(strlit "addr")(ev+n2w 240)%w /\(Ya u(strlit "acc")c /\exists k,Ya u(strlit "cost")k /\100<=w2n k) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame(u & last & c & A & M & I & Ptr & D & C & E & Eq).
exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(pop_returned _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Rt)
as(u1 & l1 & v1 & S1 & M1 & B1 & P1 & L1 & R1 & F1).
apply(Back _ _ F1).
destruct(YbtX _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & P2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(kept_trans _ _ _ _ P1 P2)as K_;clear P2;rename K_ into P2.
destruct(pop_returned _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Rt)
as(u3 & l3 & v3 & S3 & M3 & B3 & P3 & L3 & R3 & F3).
apply(Back _ _ F3).
pose proof(kept_trans _ _ _ _ P2 P3)as K_;clear P3;rename K_ into P3.
destruct(pop_returned _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Rt)
as(u4 & l4 & v4 & S4 & M4 & B4 & P4 & L4 & R4 & F4).
apply(Back _ _ F4).
pose proof(kept_trans _ _ _ _ P3 P4)as K_;clear P4;rename K_ into P4.
destruct(pop_returned _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Rt)
as(u5 & l5 & v5 & S5 & M5 & B5 & P5 & L5 & R5 & F5).
apply(Back _ _ F5).
pose proof(kept_trans _ _ _ _ P4 P5)as K_;clear P5;rename K_ into P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Rt)
as(u6 & l6 & v6 & S6 & M6 & B6 & P6 & L6 & R6 & F6 & N6).
apply(Back _ _ F6).
pose proof(kept_trans _ _ _ _ P5 P6)as K_;clear P6;rename K_ into P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Rt)
as(u7 & l7 & v7 & S7 & M7 & B7 & P7 & L7 & R7 & F7 & N7).
destruct(N7[](0,576460752303423487)(fits_nil _)eq_refl)as(n7 & E7 & Rg7).
apply(Back _ _ F7).
pose proof(kept_trans _ _ _ _ P6 P7)as K_;clear P7;rename K_ into P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Rt)
as(u8 & l8 & v8 & S8 & M8 & B8 & P8 & L8 & R8 & F8 & N8).
apply(Back _ _ F8).
pose proof(kept_trans _ _ _ _ P7 P8)as K_;clear P8;rename K_ into P8.
assert(Ar9:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "access_gas_cost")_ _ r Ar9 Ms S8 B8 R8 Rt)
as(u9 & l9 & v9 & S9 & M9 & B9 & P9 & L9 & R9 & F9 & N9).
destruct(N9[](100,3000)(fits_nil _)eq_refl)as(c9 & E9 & Rg9);subst v9.
apply(Back _ _ F9).
pose proof(kept_trans _ _ _ _ P8 P9)as K_;clear P9;rename K_ into P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Rt)
as(u10 & l10 & v10 & S10 & M10 & B10 & P10 & L10 & R10 & F10 & N10).
assert(Fit10:fits[(strlit "acc",(100,3000));(strlit "w",(0,576460752303423487))]u9).
{ intros x i Q;cbn[look]in Q;destruct(bool_decide _)eqn:Qa in Q.
- injection Q as <-;apply bool_decide_spec in Qa;subst x;exists c9;split;[|exact Rg9].
unfold Ya;rewrite L9,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
- destruct(bool_decide _)eqn:Qw in Q;[|discriminate Q].
injection Q as <-;apply bool_decide_spec in Qw;subst x;exists n7;split;[|exact Rg7].
unfold Ya;rewrite L9,L8,L7;repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|?];[first[rewrite E7;reflexivity|exfalso;revert Eq;vm_compute;discriminate]|]).
exfalso;lazymatch goal with N:?k<>?k|-_=>exact(N eq_refl)end. }
pose proof(N10 _(200,18446744073709551615)Fit10 YcMq)as(n10 & E10 & Rg10).
apply(Back _ _ F10).
pose proof(kept_trans _ _ _ _ P9 P10)as K_;clear P10;rename K_ into P10.
exists u10,l10,c9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold Ya in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
split;[|exists n10;split;[unfold Ya;rewrite L10,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[rewrite E10;reflexivity|exfalso;exact(No eq_refl)]|
destruct Rg10 as(Rg10 & _);cbn[fst]in Rg10;lia]].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.

Theorem charge_returned input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->returned r ->lower<=clock t ->Ydp h ev ->
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Y7 u /\
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u /\
(spendable u ev+100<=spendable h ev /\Yhd h u ev rec) /\Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Bh U P Run0 Rt Low Al;assert(Good:Yaf r)by(destruct r as[[]|];cbn in *;tauto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Mh:Yhd h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
assert(Fee:Yd9(effect_function Ytc 2)Ye6=true)by(vm_compute;reflexivity).
destruct(bindings_returned h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Bh Run0 Rt)
as(u3 & l3 & c & S3 & M3 & B3 & Ptr3 & A3 & (C3 & amt & Amt & Pos) & R3 & F3).
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
pose proof(Yph h h u3 ev rec Mh(proj1(proj1 I3))(YcVo _ _ _ Ptr3))as G3.
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exfalso;destruct o as[| | | |v0|? ?|?];try destruct Rt;exact(charge_never_returns _ _ _ _ E). }
pose proof(YFp h u3 u4 ev rec G3(YCg Ye6 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
destruct(YcCf u3 u4 h ev rec Ye6 2 None msg ev 112(or_introl(conj eq_refl eq_refl))Cc M3 Fr Gap I3 E Logic.I(Ptr3 112 ltac:(tauto)))as(I4 & _).
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YdDK u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
pose proof(Yph h u4 u5 ev rec G4(proj1(proj1 I5))(fun i I=>High5 i ltac:(lia)))as G5.
pose proof(charge_call_exact(panLang.Var Local(strlit "cost"))amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Amt E)as Exact.
assert(Drop:spendable u5 ev+100<=spendable h ev).
{ rewrite(YLH u4 u5 ev(High5 64 ltac:(lia))(High5 192 ltac:(lia)));pose proof(proj2 G3);lia. }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(conj Drop G5)(conj A5(conj R5 F3))))))).
Qed.

Theorem lookup_returned input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->
Yah bs tx ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->returned r ->lower<=clock t ->Ydp h ev ->
Yy2 fb h ev(strlit "warm_after_charge") /\Yy2 fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h YzS u /\mapped u /\qbb h ev rec u /\spendable u ev+100<=spendable h ev /\Ydp u ev /\
evaluate(YzS,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start fb Root Order Bh Sponge U P Run Rt Low Al;assert(Good:Yaf r)by(destruct r as[[]|];cbn in *;tauto).
pose proof Bh as(N & _).
destruct N as(Fr & Gap).
destruct(charge_returned input ctxt s0 k YyH h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Root Bh U P Run Rt Low Al)as(Warm & x & last & a1 & b1 & S & M & Ba & Bx & (Dropx & Ptrx) & Addr & Rx & F).
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(Ydol start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ev 112(or_introl(conj eq_refl eq_refl))
C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By & Bfy & Bay & _).
pose proof(YQD h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YQD h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & Ien & _ & (RMen & Cache & Idx) & _).
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Yn _ _ _ _ _ _ Root In)as HitCode.
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz & _).
pose proof(YbJj input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Gu:Yhd x u ev rec).
{ set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start YcX dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yrr start dx C Inside)as(amount & Arg & Small).
pose proof(YX4 start x ev rec Ms Fr Gap dx y amount rv Inside M(conj(proj1 Ptrx)(N.le_refl _))
(proj1(proj1(proj1(proj2 Bx))))(proj2(proj1(proj2 Bx)))Ba Arg Small Eval)as Gy.
pose proof(Ymo x y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yph x u5 u ev rec G5(proj1(proj1(YgC h z u ev rec eq_refl Iz)))_).
intros i I;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)
(conj(YgC h z u ev rec eq_refl Iz)(conj(N.le_trans _ _ _(proj1(N.add_le_mono_r _ _ 100) (proj2 Gu))Dropx)(conj(proj2(proj1 Gu))(conj Tail(eq_trans F Ft))))))).
Qed.

Import QIA.
Theorem YiGX input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->YG ev ->w2n rec+104<=w2n ev ->YdU s ->
YPZ s ev rec ->Ydp s ev ->
forall z rv,evaluate(dispatcher,YaY s(n2w 60))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Route:exists cost,YfR(n2w 60)dispatcher=Some(cost,Some(YkV(strlit "op_extcodecopy"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_extcodecopy")=Some([],(Yh guestFn_op_extcodecopy,One)))by(vm_compute;reflexivity).
pose proof(YTs _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 60))))in *.
assert(E:Yl h=Yl s)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k s D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;reflexivity. }
intros z rv Disp;refine(YcZk s z _ _ _ rv ev Route Fn M _ Disp);intros v y Body.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Run Body)).
change(spendable y ev+100<=spendable h ev).
destruct(lookup_returned input ctxt s0 k h y _ lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Order Bh Floor U P Body Logic.I Time Al)as(Warm & Code & x & last & Visit & Mx & Ix & Dx & Lx & Tail & Frame).
assert(Q:qbb x ev rec x)by(destruct Ix as((Sx & _) & Bx);exact(conj(conj Sx(fun _ _=>eq_refl))Bx)).
pose proof(YejL x last x ev rec _ Mx Fr Gap Q(conj(conj(proj1(proj1 Ix))Lx)(N.le_refl _))
(Y49 s ev rec M Fr Gap St Pb Ready h E(Y6A h ev(proj1 Mh)Warm Code)x Visit)
Tail Logic.I)as(_ & Le).
change(spendable(Yl y)ev+100<=spendable h ev);rewrite Frame;change(spendable last ev+100<=spendable h ev);lia.
Qed.
End Qcof.

Module Qbyh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 Qku Qyh Q0Q QoW QdA QaSz QA3 Qjf Qb8 QHL QaK Qek Qdi Qa1 Qbj QbF Qap Qca Qak QbK Qa5 QQ QMz QEB QbS Qbp QaH QBw QCr QJ Qlg Q3D QSU QN QG Qay Qbh QgS QmK Qaw.
Import SourceSemantics.
Import QiV QEv QEA QDH QcB QdC Q2q Qzy QRs QX7 QaWs.
Import Qho QVS QaLl QcO Qkf.
Import QaE5 QaUA QoW QaH0 Qk6 QhR QEj QaHx QaHv QaTc QdA Qga QjM QjI Qor QSU.
Import QbV Qa2 Qbp QdE Qit QaL Qiy QaQ Qac.
Import QjF QaA QcP Qbo Qah QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS.
Import QgR Qam Qao Qbg Qa6 QaV Qhw QeT.
Import Qd6 Qjg QeO QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.

Import QHg QHm QGN QJx Qpl Qdw QIS QlM.

Import QuB QahS.
Import Qvn Q4t Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QbS QhH QHv QJR.
Import Qk7 Qfq QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre QaE Qcl QaQ QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw.

Import QmC QaK Qer Qap Qox Qa1 QiT QaC QGF Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QcR QbE.
Import QsD.
Import Qdy QOI Qcz Qeh QrO.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx QbQ Qacn Qkw QbA.
Import Qaee.
Import Qaes Qaef Qom QaV Qbv.
Import QZS Qxl Q8K Qet Qakh.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import QoT Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Import Qxp QRW QBq.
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
Import Ast HostMemory.
Import QaIv QaTg QaEI Qgw Qk4 QgS.
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3.
Import QaKk QuH Qaup Qj9 Qjf Qaj QG.
Import panSem.
Import QvO Qiz.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import alignment.
Import SourceSemantics.
Import QjY Qap Qj9 Qeg QbZ QlB QZO QEZ.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.

Import QpE.
Import Qo3 BBPc Q5F Qsp Qor QPf QZP Qsc QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd.
Import QEv QEA QDH.
Import Qkv QaF Qek Q0Q QaLl Qzy QjI Q7I QjM QaH1 Q5H QSg QR3 QSy QaWt.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd QSg.
Import Qek QEv QEA QDH.

Import Qbe QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Qiw Q3k QRi Qel Qt5 QbV QaiY Qij Qqw QatO QaE8 Qd7 Qis Qbh Qa9U.
Import QaEH QaYN Qxu QU QeJ QZ Qbr Q19 Qaco Qab4 Qa1T Qbv QaS Qet.
Import QcK QbA QBE Qatc.
Import QlJ Qba QGB QaTW Qag QZO.
Import Qsb QVO QEZ.
Import Qht QeH Qau QaU QcI Qdg Qnz Qb4 Qbk Qa03 Qc8 Qa02.
Import QFj QaKE QaTb QaSw Qfq QaS8 QaYJ QaS7 QaIr QaA7 Qah QR6 QQH QaDp QaBA Qawa QuH QacC QdN Qaf Qc1 Q6C.
Import QaW QNg.
Import QjB QYI QaRQ QaAD Qcn Qac Qa3 Qao.
Import QcH Qaq.
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qan Qga Qm4 QaV8 Qhk QaV Qsg Qp1 QbZ QbS Qbp QCW QiU Qaa QkW QgS Que Qae.
Import QaGx QFB Qy3 QEK FirstDirectRows QEj QaG Qby Qaz QaD Qa6.
Import QiD QapH Qkm BBCopy QdA QuC QvU QaJl Qjf Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN Qc6 QRc Qaz5 Qk4 QaSH QaVv QaNz QaBq Qazr QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qgd QN QacP Qy9 QG Qay Qsq Qsc Qju Qaw.
Import Qgj Qa7e QW4 QatD Qa7f QY Qj9.
Import HostMemory.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import Qbdz Qa9E Qbe3 QUA.
Import Qyi Qmm.
Import Q4Q QalW Qrd QR3 QV6 Q3F QbiP.
Import QSg QWE QSy Q26 QHL Q3D QbK Qcc Qia Qq7 Qlg QjL Qjp QY9 Q0Q Q20.
Import Qb6 Qay QaH Qtt QXU Q3H QIH QbsQ QbsR QPT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcod QIA Qcoe Qcof QSy Qaol Qaph.
Definition read_rule start lower byte := forall head x y j pc b,YdPV start lower byte head x y j pc b -> charged_call start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In byte Yfi ->byte<>253 ->dispatch_ready byte precondition start lower ->
(forall a en u(b:word 8)ev rec,Yl en=Yl a ->reached QG.entry_call start Yz en ->
w2n b=byte ->eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yaw en ev rec ->Yab a ev ->Yab en ev ->
YG ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->Ydp en ev ->YdU en ->
Ydo en u ev rec /\
forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev) ->
read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b(At & Past & On & Run & Next & Time & Bank & Meter & W & NC & Byte & Pc & Fetch & NE & NS).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Loop.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Al:forall ev rec,Yaw x ev rec ->Ydp en ev).
{ intros ev rec((Ev & _) & _);destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _).
unfold YD in Ev,A;rewrite Ev in A;injection A as <-;exact L. }
pose proof(proj1(YpZ x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,Yaw x ev rec ->Yab x ev).
{ intros ev rec((Ev & _) & _);destruct Bank as(a & r & tl & root & st & Lv & _ & _ & _ & _ & B & _).
pose proof(proj1(proj1 Lv))as E;unfold YD in *;rewrite E in Ev;injection Ev as <-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->
clock y<=clock u ->Yaw x ev rec ->YG ev ->w2n rec+104<=w2n ev ->
Ydo en u ev rec /\
forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YWq input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next
ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(Yei x en ev rec eq_refl Live)
(Yei x en ev rec eq_refl Live)(Yej x en ev eq_refl(Buf ev rec Live))
(Yej x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }

intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_account_debits input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YRS[60;59]start lower ->
read_rule start lower 49 /\read_rule start lower 63 /\read_rule start lower 59.
Proof.
intros D start U P Warm Core.
assert(Go:forall op,(op=ReadBalance \/op=ReadHash) ->forall byte,(byte=49 \/byte=63) ->List.In byte Yfi ->
n2w byte=YP0 op ->read_rule start lower byte).
{ intros op Which byte Acc In Code.
refine(range_ready_debit input ctxt s0 k lower byte YPZ D In ltac:(lia)
(YceA _ _ _ Warm(YanS _ _ _ Core)Acc)_).
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in *;rewrite Byte,Code in *.
pose proof(YapR a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(YcV8 op input ctxt s0 k lower en u ev rec D U P Site Which Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(Yht5 op input ctxt s0 k lower en u ev rec z rv D U P Site Which Fetch Run Low Se Pe Fr Gap He Al Disp). }
split;[apply(Go ReadBalance);first[reflexivity|now left|now right|cbn;tauto]|
split;[apply(Go ReadHash);first[reflexivity|now left|now right|cbn;tauto]|]].
refine(range_ready_debit input ctxt s0 k lower 59 YPZ D _ ltac:(lia)
(Ya36[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl)))_);[unfold Yfi;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in *;rewrite Byte in *.
pose proof(YapR a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(YdDR input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(Ylc3 input ctxt s0 k lower en u ev rec z rv D U P Site Fetch Run Low Se Pe Fr Gap He Al Disp).
Qed.

Theorem range_extcopy_debit input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YRS[60;59]start lower ->read_rule start lower 60.
Proof.
intros D start U P Warm Core.
refine(range_ready_debit input ctxt s0 k lower 60 YPZ D _ _
(Ya36[60;59]_ _ 60 Warm Core(or_introl eq_refl))_);[unfold Yfi;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al Ready.
unfold w2w in *;rewrite Byte in *.
split.
- exact(proj1(YcWa input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready
(YapR a en ev rec Frame Sa Pa Fr Gap Head)Al)).
- exact(YiGX input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready
(YapR a en ev rec Frame Sa Pa Fr Gap Head)Al).
Qed.

Theorem Ya7S input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Yln x ->Yfv x n ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
List.In(w2n b) [49;63;59;60] ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
(exists m,Yfv y m /\m+100<=n) \/QaZt.cold y.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
refine(YfBL input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Case':YtJ en b \/Ytl en b)by exact Short.
destruct(Yby5 en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(Ybev en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In |- *;tauto. }
pose proof Light as(_ & _ & _ & _ & _ & _ & Core).
destruct(range_account_debits input ctxt s0 k(cut+1)D U P Warm Core)as(Bal & Hash & Size).
pose proof(range_extcopy_debit input ctxt s0 k(cut+1)D U P Warm Core)as Copy.
cbn[List.In]in In;destruct In as[H|[H|[H|[H|[]]]]].
- refine(Bal head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Hash head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Size head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Copy head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qbyh.

Module QbMh.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT Qaw Q0M Qtk QuJ QqE QDs.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN Qyt.
Import Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA.
Import QkM Q5A QpT Q5z Q6B QPo QUo Qam Qdn Q4G.
Import Q7i QUz QxP.
Import words.
Import Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2 Qyd QiV QfD QFm QQK.
Import Qcc Q6b QcY QY9 Qdx Qu6 QA7 Qrp QkS Qbh QNw Qbj.
Import QaQ QaH QdG Qtt QQ Qa1 Q5M.
Import QcdY QiJ Qh4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import QaaX.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->Yfv s n ->P s p ->has_heap s ->
evaluate(YU,dec_clock s)=(None,u) ->Yoc u ->
source_work YI YU(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p /\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:Y6H root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ych rate root start YU terminal.
Hypothesis Done:forall s t,reached root start YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU(dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Yfv s n ->P s p ->has_heap s ->reached root start Ycc s ->mapped s ->
evaluate(Ycc,s)=(r,t) ->r<>Some TimeOut ->source_work YI Ycc s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YbMh s n Pot)as Positive.
assert(Idle:forall x h,~Yoc x ->has_heap x ->evaluate(Ycc,x)=(r,t) ->source_work YI Ycc x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YbH7 x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Yoc s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as(v & G & NZ).
unfold Ycc in E,W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-Ybn,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite <-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Ycc u=Some h ->evaluate(Ycc,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as -> by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YamX _ _ _ B)]).
assert(Next:reached root start Ycc u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YP _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Yoc u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p')) (dear*(p))j(rate*room s) (rate*room u) (owed rate r t)h terminal Less);[|exact Sum].
destruct Pay as[(Le & K)|[Le|(Le & K)]].
+ assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear*98+rate*room s)in Charged;lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(YaQ YI Ycc u)as[h H].
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[apply YaKC in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(YamX _ _ _ B)];
change(While Yap YU)with Ycc in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YaKC in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yfv s n /\n<=cap /\P s p /\p<=tokens) ->
Ych rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Ycc _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YOs s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Ycc _ x))M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End QbMh.

Module Qbbr.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QDV QaZt Qbvr Qbyg QSU.
Import QaZu QbBC.
Import Qa0H QbMh.
Import Qbyh.
Definition YaYI root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60] /\~YbM s t k /\YAM s t b j /\k<=139+j) \/YbM s t k).


Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yam1(set_clock(k+3)s0)1 ->Y6H QG.entry_call start ->
YaYI QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+YUn<=cheap ->
YTD QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbM s t j ->j+rate*room t<=dear*32+rate*room s) ->
ledger_rounds QG.entry_call start Yafk cheap dear rate.
Proof.
intros D start Prem Pay Split Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(YJn s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YagI 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YagH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMp;[exact Run|discriminate]).
assert(On:Yal Yap x=true)by(apply YTv;[exact Act|lia]).
assert(On':Yal Yap y=true)by(apply YTv;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Ycc x)by(rewrite Up;exact(YadX 3 _ _ _ _ At)).
destruct(YU2 _ _(proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(YaBk _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQw s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQw y t i eq_refl eq_refl)).
destruct(YaQ YI YU(dec_clock x))as(j2 & W2).
destruct(classic(YbM(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YaU5 input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(YDm x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YGs _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YaQD 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbM(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YaYy 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(YHh _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgO s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y7 x).
{ destruct Drops as(_ & U & P & _).
exact(YlZ(set_clock(k+3)s0)x Ycc(1+1)Mu(Qau.Yad _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKL;exact Pc|].
rewrite Dx;change(Ybj(Ya2(more 3(dec_clock s)))pc)with(more 3(Ybj(Ya2(dec_clock s))pc));rewrite YKL;exact Fetch. }
pose proof(YaYi input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Yafk t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGs _ _ _ Pm(Back _(Yjm _ x y l Bank Stay Fx)))|lia].
- pose proof(YDm x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Yafk t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/p'+98<=c+64*N.of_nat l+32 \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[first[solve[right;symmetry in H;auto 10]|left;cbn[List.In];tauto]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Kill|[In2|[Which|Which]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(Ya7S input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;lia].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Ya9Z(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;first[left;lia |right;split;[lia|exact Mid]]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _ Pm3(Back _(Yjm _ x y l Bank Stay Fx)))|right;first[left;lia |right;split;[lia|exact Mid]]].
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(YaUj input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;first[left;lia |right;split;[lia|exact Mid]]].
+ pose proof(YDm x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _ Fb))|right;first[left;lia |right;split;[lia|exact Mid]]].
+ apply Cheap.
assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YaX8 input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(Ya2L input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;first[left;lia |right;split;[lia|exact Mid]]].
+ pose proof(YDm x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _ Fb))|right;first[left;lia |right;split;[lia|exact Mid]]].
+ exists(m+64*N.of_nat l+0);split;[|right;first[left;lia |right;split;[lia|exact Mid]]].
exists m,l,0;refine(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End Qbbr.

Module Qbqr.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT Qaw Q0M Qtk QuJ QqE QDs.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN Qyt.
Import Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA.
Import QkM Q5A QpT Q5z Q6B QPo QUo Qam Qdn Q4G.
Import Q7i QUz QxP.
Import words.
Import Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2 Qyd QiV QfD QFm QQK.
Import Qcc Q6b QcY QY9 Qdx Qu6 QA7 Qrp QkS Qbh QNw Qbj.
Import QaQ QaH QdG Qtt QQ Qa1 Q5M.
Import QcdY QiJ Qh4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import QaaX.
Import Qbh.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->Yfv s n ->P s p ->has_heap s ->
evaluate(YU,dec_clock s)=(None,u) ->Yoc u ->
source_work YI YU(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/((p'+98<=p /\exists m,Yfv u m /\m+98<=n) \/ (p'+5<=p /\k+rate*room u<=dear*5+rate*room s)) \/(p'+32<=p /\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:Y6H root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ych rate root start YU terminal.
Hypothesis Done:forall s t,reached root start YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Yfv s n ->P s p ->has_heap s ->reached root start Ycc s ->mapped s ->
evaluate(Ycc,s)=(r,t) ->r<>Some TimeOut ->source_work YI Ycc s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YbMh s n Pot)as Positive.
assert(Idle:forall x h,~Yoc x ->has_heap x ->evaluate(Ycc,x)=(r,t) ->source_work YI Ycc x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YbH7 x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Yoc s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as(v & G & NZ).
unfold Ycc in E,W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-Ybn,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite <-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Ycc u=Some h ->evaluate(Ycc,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as -> by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YamX _ _ _ B)]).
assert(Next:reached root start Ycc u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YP _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Yoc u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s -> 4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m(dear*p') (dear*p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
destruct Pay as[(Le & K)|[[(Le & m' & Pm' & Dm)|(Le & K)]|(Le & K)]].
+ apply Step;assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(YJn u _ _ Pm Pm')as <-.
pose proof(N.mul_le_mono_l _ _(4+cheap)Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+ apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
+ apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(YaQ YI Ycc u)as[h H].
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[apply YaKC in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(YamX _ _ _ B)];
change(While Yap YU)with Ycc in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YaKC in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yfv s n /\n<=cap /\P s p /\p<=tokens) ->
Ych rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Ycc _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YOs s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Ycc _ x))M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End Qbqr.

Module QbMi.
Import QdV QbI QaO Qco QeQ QaI Qaq Qe2.
Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qfu.
Import Qfw Qat Qtc.
Import QlY QbT Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev.
Import Qbd QWI QKr Qaf Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QmT Q9M.
Import QaG QPP Qgr.
Import Qbm Qbf.
Import Qmy QaA.
Import Qa4 Qsz QPs.
Import QeE QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QxW Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qcq.
Import QcA Qau Qdw QaN QawK QfE Qcs Qao Qcm QKX QdY QfS Qjx QfN QfW.

Import QPq QaU Qba Qjk Qbk Qdc QiO Qmv QhV.
Import QVq.


Import QaW.
Import QfV.
Import Qfh QgL Qgu.
Import QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qfz QbB QbG Qfj Qav Qa0.
Import QbH Qc0 Qfa QfA Qdb QeA Qbz Qa8 QbO.
Import QcS Qef QdR Qbi.
Import QdD.
Import Qd4.
Import Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QgX Qg5.
Import Qaw Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej.
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import Qbx QcV.
Import QFq Qb5.
Import QCt QbC.

Import QcP.
Import Qe0 Qk2.
Import Qbo.
Import Qauo Qvz QbN Qe4 QoD.
Import Qpu Qgb.
Import Qbh Qvf QzR.
Import Qmj Qid QaJ Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qfb Qv6.
Import Qj3 QnL Qri Qcv QAe Qkw Qbl QeK Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import QzG Qlo.
Import QFh QjR Qgx.
Import QoB QkZ.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY.
Import QarE QR4.
Import Qoi Qar2.
Import QFy Qapa QrC Qaka Qfp.

Import Qwh.


Import QNr Qaf3.
Import QRr Qn5 QKg Qip QTw.

Import Qhy.
Import Qfv.

Import Qii.

Import Qrx.
Import Qas8.
Import Qavs QsA.
Import Qarm.
Import Qar4 QarG Qapo.
Import QEH QM5.
Import Qcu.

Import QDX.
Import QUR QLe QzA Qwx QBs Qxw.

Import QPB Q3A Q1N QfU.
Import QVo QiN Q4a Q4J QVu Q2z Q4b.
Import QW9 QUA.


Import QN1.
Import Q5d Q4c Q5n.
Import Q5t Q5N.
Import QacX Qach.
Import QaqM QAu.
Import QaR QOC Qov QlZ Qh6 Qim.
Import Qau8.
Import Q8H QmP QavN Qawb.
Import QOR Qsk.
Import QOm Q0P.
Import QaC QaL QbL QgV QdF Qc7.
Import QkH Qg0.
Import Qg7 QfO.
Import Qlf QlQ QlR.
Import Qlh Qh3 Qi5.
Import QiE.
Import QhT.
Import QlS QhU QdK.
Import Qlx.
Import QlU.
Import QjT Qls.
Import QlW QlX.
Import Qlw.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qnd Qo0 Qmx QlE.
Import Qud Qlm QtH QkA Qq8 Qgt.


Import QyO.
Import Qsj QBI QbP.

Import QBV QBW.
Import QB4 QBC QbY.
Import QBu.
Import Qats.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb Qawi.

Import QKO QMX Qv3.

Import Qawm QavO QTy.
Import QV8 Qawq.
Import QabI.

Import QarH QatV.
Import Qarb Qaqv Qaia.

Import Qzq Qse Qfk.
Import Qvc QCd Qc2.
Import QGp Q3m Q16.

Import QaxN.

Import Qatj QL2.

Import QdH.
Import Qww QaxP QNg.

Import QeS QmZ QhP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2.
Import QdQ Qhj Ql6.

Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 QcJ Qnm Qlt Qjl.

Import Qfe Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr Qjv Ql9.
Import QkR Qk0.
Import QiB.
Import Qf9 Qrv.
Import QbU Qbw.

Import Qpw Qn3 Qp3.

Import QvB QMi QfC QzE Qq3.
Import Qpq.
Import QFQ Qlb.
Import Qf1.
Import QnH.

Import Qdr QfX.
Import QmM Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qf2.
Import QsH QNH.
Import Q2y.
Import Q1E QfZ.

Import QabU Qfi QkN Q2o Qik Qxo QmG QAb Q9A.
Import Qme Qk9 Qacg QlN Qadf.
Import Qabf QLC QabF QwH Qaar QTg QOA Q00 Q1v Qabh QsR QuM Qacj Qvx QJ1 QabS Q8E QKv QGK QvE QMh Qac5 QOt QsO Qack.
Import QXo Q2n QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h Q6O.
Import QjA Qf7 Qjz QnQ.
Import QK1 Qcc QqM QBm QCq.
Import QDE.
Import QFV QdS QdX Qpf.
Import QdE Qit Qiy Qek.
Import QjF.
Import QdO Qkt QeO QfF.
Import QeN QiY Qjt QjE.
Import QgR Qhw QeT.
Import Qjg.
Import Qi6 QjP Qh9.
Import QmC QlM.
Import QO3 QQX.

Import Qvk QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import QsG Qjp QjL Qq7 Qeq.
Import QN4 QpG QoK QAC Q8F QGr.
Import Qt3 Q06 QOF QBl Qni.
Import QyW QVD.
Import QUN QGC QHe.


Import Qahd.


Import QhH Qel Qgw.
Import Qk5 QeX.
Import QQt QMF QeJ QZq.
Import QsS.
Import Qiu QBF Qom.
Import Qd9 Qon Qet QRW.
Import QHj Qxl QhS Qxp QjM QB3 QBq Qkp.
Import Qfq.
Import QHg QHm QGN QJx Qpl QIS.
Import Qaaw QFU.

Import Qia.
Import QXb QZL QZY.
Import Qav6 QE6 Qx9.
Import QSr.
Import QdL.

Import Q8s.
Import Qab4 Q1w Q19 Qac6.
Import QiZ.
Import QakF Qahi QabM Qaje Q95 QgM QlG Qa3.

Import Qaco QiU Qsl QR8.
Import Qamt Qaot Qafx QWz.

Import QagM QFK Qae0 QoH Qaim Qqk.


Import Qnv Qkb QeV QhF.
Import Q4k QCD.
Import Qajf QacI.

Import MessageFields Ql3 QMG QlO.
Import Qaou QRJ Qjn QtS QanE QjN.
Import QBE.
Import QajH QMD.
Import QzF.

Import Qqe Qv8.
Import Qce Qm3 QAB.

Import QLO.
Import Qkc QHv QJR.
Import Qk7 QcL Qc6 Qcy.
Import QNL.
Import QBL QyP Qpp QHr Qr9.
Import QajV Qahf.

Import QDb Qku QyZ.
Import Qkv.
Import Q96.
Import Qxg.
Import QakS QafM.
Import QPe QkT Qaky.
Import QalE.
Import Qamu Qr1.
Import Q9s QxG Qko Qmh Q07 Qj7.
Import Qakj QkG QdW Q61.
Import QamK.
Import QagX QajJ QTj Qakk QaaR Qor.
Import Qox.
Import Qatx QFp QQu QCW QTS.
Import Qwn QBO.
Import QxF.
Import Qyh.
Import Q2N QTV QIK Qpb QiV QKc.
Import QXP.

Import QhE QRg.

Import QL4 QI4.
Import Qadj QZS QGu.
Import Q1l QQB.
Import Qahp QQQ.
Import QoI QSC QBw.
Import QoT QEB QCr.
Import QjI.

Import QR0.
Import Qru.
Import Qatw Qrs QTW.

Import QO9.
Import QRm.



Import QcY Qji QuE.
Import QWo QCC.

Import QmS QLP Qn1 Qdd QlF QjC Qj5 QLN Qcl.
Import QaoB.
Import Qaos QML.


Import QLr Qmc.


Import QBe Qks.


Import Quv.

Import QvP QEy QxT.






Import QaoC.
Import Qqp QKo.



Import Qxq.
Import Qaab.
Import Qln Qafr Q3M Qaoy.
Import QG2.



Import QTs Q3J.


Import Qs8.

Import QnT Qoj.
Import QJM.
Import QJD.
Import Qou QvJ QKk.
Import QlA.
Import QjZ QKa.



Import Qcz.
Import QB2 Qow QpY.
Import Qky.
Import QQ2 Qjq.
Import Qeh Qq1.
Import Qok Qep.
Import QM0 Qh8.



Import Q7B.
Import QahA.


Import QCx.
Import QalZ.
Import Qal0.
Import Qamh.
Import QamN.

Import QoZ.
Import QKb.
Import Q21 QyE QuS Qm5.
Import QJ8.

Import QTm Qs9.
Import QOU Q1C QBN QafL Q4S QBM QBa.


Import Qaof QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p.

Import QhJ QTI QFC.

Import QuB QahS.
Import Qvn Q4t QiM QpA Q6P Q7J QEi.
Import QaiV QOh Qail QPL QahU.
Import Qd1 Qaf2 QaiD.
Import Q2A.

Import QahV.



Import QahI QUt QwK.
Import Qad2.
Import QPC Qrd.

Import Qwe.
Import QaiW QabE QmJ.
Import Qaf5 Qagw QMz.
Import QaiE Qaet Qajr Q35 QLs.
Import QZ1 Q2B Qaeg QajI QOG.
Import Qdt QJw.


Import QaiN Q3q.
Import Qaki.
Import QO6.
Import Qkq Qkx Qi1 QcB QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc Qre QiH QEw.
Import QGF.
Import QGO Qoq QGs Qup.

Import Qch QcR.
Import QsD.
Import QOI QrO.
Import Qjy QO5.
Import Qdu.
Import Qld QC3 Qei Qfo QoX.
Import Qsd QAU QmV.
Import QdC Qqj.


Import Qaam.
Import Qab2.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QNx Qacn.
Import Qaee.
Import Qaes Qaef.
Import Qakh Q7I.
Import Qab3 QaiU.
Import QamZ QnG.
Import Q5c QafP.
Import Qla QaoY QapG QLI.
Import QPx Qjb QaoZ.
Import Qapr.



Import QpP.
Import QaiT.

Import Qasy QauY QauZ Qau0.
Import QTx.



Import QkY QpN QG0 QD7 Qmq QoM.
Import QJZ QmR Qxv Qp0 QqF QtV.
Import Qut QqD QpK Qdn Qb6.






Import QhD QhI.

Import QXi Qmo QO4 QEU.

Import QXk.
Import QXC Q0x QSA QRS.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i.

Import QXZ.
Import Qun QfD QvX.

Import QH6.
Import Qs4.


Import QFP QHl QkS Qyd.
Import QHd QGL.

Import QHG.
Import QJ5 QAA QwQ.

Import QrV.


Import Qv5 QDt.
Import QkO QZo QLG.
Import QLw Q15.
Import Q2X.
Import Q3s.
Import Q3i QZf.
Import Q3C Q1j QXO QxN QKd QfB.
Import QaiR.

Import Qavb.
Import Qkr.
Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS Q1k.


Import Qge Qie.


Import QmF.
Import Qatv QQd.







Import Qaer QlK.

Import Qarc QatN.

Import QME.
Import QuL QmE.

Import Qgk.




Import QnO QwW.

Import QMs.
Import QHY.
Import Qr4.
Import QwX QanN.

Import QaoI.
Import Qvr Qap0 QTN QX0.
Import QPv QOV QPI QPJ QxJ QJ0.
Import QNv.
Import QPp.
Import QP0 Qra QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC QQW QQF QQp QQb Qjo QFL.
Import QTo QTp QQ7.
Import QTG.
Import QT1 QTT QnD.

Import QUQ QTH QUH Qli.
Import QabY QVn.
Import QYV.
Import Qafc.
Import Qaft QaeI.



Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import QUY QauE.
Import QV7.
Import QsU QaxX QawN QavI.
Import Qaw3.



Import Qdj Qih.
Import QawM.
Import Qash.

Import Qh5 Qayp.
Import Qatl Qata.
Import Qatb QPf.

Import QhG QKw.
Import Qmn.
Import QND.
Import Q2J Qvm QatK QawI Q6n QAf.
Import QatU Qft.
Import QaxR QaoX.
Import QVl QU4.
Import QjD QoE.
Import QKR.
Import QM3 Qu9 QhL QQ8.


Import QkD QaxY Qeo.




Import QYX.





























Import Qafe QacB Q8T Qahc Q7S Qagg Qy8.
Import QWx QGP QEI Q1s Q9n Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QasS QKZ Q8p.
Import QaoL.
Import QH1.
Import Q71 Qaaf.









Import QK6 Q7D.
Import Qatt QauD.
Import Qiw Qaul.

Import QavP QCX.


Import QNK.
Import Qaw4 Qsr.
Import Qaw6.
Import QawP.
Import Qaxr Qaxs QTa.
Import QaxZ Qax0 Qaw5.
Import Qayu Qayv.
Import Qax1 QauG.
Import Qayw.
Import Qjh QwI.
Import Qayx.
Import QawQ QiD QHo.
Import Qayr.
Import Qay5.
Import QazI QayM.
Import QazJ.



Import Qrm.
Import QnN.
Import Qi3.
Import QAz Qvj.

Import QL6.
Import Qt1.


Import QqB Qjm QVC.



Import Qamn.


Import QUS QayQ.

Import Qav5.
Import Qar1 QPh QajO QahO QdG QPo.



Import Qank.
Import QQl.
Import Q1F.
Import Q1O.








Import Qaxo.
Import Qaw0 QasR.

Import QayL.
Import Q0n QZy.
Import QaoA.


Import Qaxt.


Import QaDl.


Import Q9b.
Import QbyZ.
Import QaO4.
Import Qbm2.
Import Qa2W.


Import Qw0.
Import Qblo Q6C QacC QR6.

Import QaBE Qa4g Qape.


Import Q4u QEj.
Import Q2D Qadp Qa6.

Import QaaD QaTM.
Import QvG QQC QeD QXQ Q8P QFb QajX QaiY QpV.
Import Qb8 QbQ Qaup QRc QMB QbAh QZO QEZ.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QaQ QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL QY Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QVG.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QuH.
Import Q2Q BBCopy.
Import Qd6 Qbe Qh1 QjY Qas QT QU QZ Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW.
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

Import Qi7 Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import QJt QVO.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QUJ QVb QMB Q2D QRc.
Import Qto.
Import Qvp.
Import Quy Qve.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.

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




Import QnJ Qqx.
Import QmK.
Import Qnq Qtv.
Import Qqd QtP.
Import Qj2 QhR QjJ Qho Quf Qpx QdA Qkf Qlg.
Import QiF Qpz QcX Qcn.
Import QlJ Qvb Qqu.

Import SourceSemantics Parameters.
Import QkB.
Import Qmm.
Import Qo3 BBPc Q5F Q5H Qsp Qzy QZP Qu4 Qsc Qju Qkm Q5Z Qyi.
Import QbAi QaVv Q4Q QacP.

Import Qaol QaHY QLx Qxu QbxY QV6 QR3 QSy Q3Q.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Q4X.
Lemma YeL1 {F}(en z:state 64 F)op f p rv ev:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(p,One)) ->mapped en ->
(forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->
spendable u ev+5<=spendable en ev) ->
evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Proof.
intros(cost & R)Fn M Pay Body.
destruct(YkK _ _ _ R(YaY en op)eq_refl)as(_ & Eq & _);rewrite Eq in Body.
destruct(Yakn f p(YaY en op)z rv(proj1 M)(YwS _ _ Fn)Body)as(v & last & E & Mem & _).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybh,Yj in *;rewrite Mem;exact Drop.
Qed.
Theorem Yk5V input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->Ydp a ev ->
forall z rv,evaluate(dispatcher,YaY a(n2w 71))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable a ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Route:exists cost,YfR(n2w 71)dispatcher=Some(cost,Some(YkV(strlit "op_selfbalance"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_selfbalance")=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YTs _ _ a u _ _ _ Route Fn(reached_root _ _)Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(YaY a(n2w 71))))in *.
assert(E:Yl h=Yl a)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(I:qbb a ev rec h)by exact(YgC a a h ev rec E(conj(conj St(fun _ _=>eq_refl))Pb)).
assert(Mt:Yhd a h ev rec)by exact(Ymo a a h ev rec eq_refl(conj(conj St Al)(N.le_refl _))).
destruct(YfS bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n Yy)with scratchStart in Cap;lia. }
intros z0 rv0 Disp;refine(YeL1 a z0 _ _ _ rv0 ev Route Fn M _ Disp);intros v0 t Body.
pose proof(Logic.I:returned(Some(panSem.Return v0)))as Flow.
change(evaluate(Yh guestFn_op_selfbalance,h)=(Some(panSem.Return v0),t))in Body.
set(Low2:=fun x:S=>qbb a ev rec x /\Ydp x ev /\spendable x ev+5<=spendable a ev).
refine(proj2(proj2(YfXw Yz a h t ev cm target _(fun x=>qbb a ev rec x /\Yhd a x ev rec)Low2
At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1(proj1 Q)))))_ _ _ _ _(conj I Mt)Body Flow))).
- intros x y Eq(Q & G);exact(conj(YgC a x y ev rec Eq Q)(Ymo a x y ev rec(f_equal(@Yx _)Eq)G)).
- intros x y Eq(Q & L & D2);split;[exact(YgC a x y ev rec Eq Q)|].
change(Ydp(Yl y)ev /\spendable(Yl y)ev+5<=spendable a ev);rewrite Eq;exact(conj L D2).
- intros stmt x y o' fuel Meter Check Mx((Bw & Buf) & G)Phr Fl.
split;[|exact(YFp a x y ev rec G(YCg stmt x y ev rec fuel o' Meter Mx Fr Gap(proj1 G)Phr Fl))].
exact(conj(YLp x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl)
(proj2(Yr8 stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros stmt x y o' fuel Meter Check Mx((Bw & Buf) & L & D2)Phr Fl.
pose proof(YCg stmt x y ev rec fuel o' Meter Mx Fr Gap(conj(proj1 Bw)L)Phr Fl)as((_ & Ly) & Le).
split;[|split;[exact Ly|lia]].
exact(conj(YLp x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl)
(proj2(Yr8 stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros en z v Site(mid & Fee & Eq)Arg(Q & G)Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Yaa1 a h en ev(YQL a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(YEf ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfh a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YFw true en tx target).
{ destruct(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeK en ev rec(proj1(proj1 Q)))as(sp & Sp & Bound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Ya7T input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q)as Qz.
assert(Den:spendable en ev+5<=spendable a ev).
{ assert(Paid:spendable mid ev+5<=spendable h ev).
{ pose proof(charge_call_exact(panLang.Const(n2w 5))(n2w 5)h mid ev Mh Fr(proj1(proj1(proj1(proj1 I))))eq_refl Fee)as X.
change(w2n(n2w 5:word 64))with 5 in X;lia. }
change(spendable(Yl en)ev+5<=spendable a ev);rewrite Eq;exact Paid. }
assert(Gz:Yhd en z ev rec).
{ assert(Gn:Yhd en en ev rec)by exact(conj(proj1 G)(N.le_refl _)).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
apply(Yph en en z ev rec Gn(proj1(proj1 Qz))).
intros i Ii;unfold Yj.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YHS input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)Live target Phase Arg Sp ltac:(rewrite Off;lia)ltac:(rewrite Off;lia)U P Get ltac:(lia)). }
exact(conj Qz(conj(proj2(proj1 Gz))(N.le_trans _ _ _(proj1(N.add_le_mono_r _ _ 5) (proj2 Gz))Den))).
Qed.
End QbMi.

Module Qbor.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 Qku Qyh Q0Q QoW QdA QaSz QA3 Qjf Qb8 QHL QaK Qek Qdi Qa1 Qbj QbF Qap Qca Qak QbK Qa5 QQ QMz QEB QbS Qbp QaH QBw QCr QJ Qlg Q3D QSU QN QG Qay Qbh QgS QmK Qaw.
Import SourceSemantics.
Import QiV QEv QEA QDH QcB QdC Q2q Qzy QRs QX7 QaWs.
Import Qho QVS QaLl QcO Qkf.
Import QaE5 QaUA QoW QaH0 Qk6 QhR QEj QaHx QaHv QaTc QdA Qga QjM QjI Qor QSU.
Import QbV Qa2 Qbp QdE Qit QaL Qiy QaQ Qac.
Import QjF QaA QcP Qbo Qah QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS.
Import QgR Qam Qao Qbg Qa6 QaV Qhw QeT.
Import Qd6 Qjg QeO QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.

Import QHg QHm QGN QJx Qpl Qdw QIS QlM.

Import QuB QahS.
Import Qvn Q4t Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QbS QhH QHv QJR.
Import Qk7 Qfq QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre QaE Qcl QaQ QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw.

Import QmC QaK Qer Qap Qox Qa1 QiT QaC QGF Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QcR QbE.
Import QsD.
Import Qdy QOI Qcz Qeh QrO.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx QbQ Qacn Qkw QbA.
Import Qaee.
Import Qaes Qaef Qom QaV Qbv.
Import QZS Qxl Q8K Qet Qakh.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import QoT Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Import Qxp QRW QBq.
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
Import Ast HostMemory.
Import QaIv QaTg QaEI Qgw Qk4 QgS.
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3.
Import QaKk QuH Qaup Qj9 Qjf Qaj QG.
Import panSem.
Import QvO Qiz.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import alignment.
Import SourceSemantics.
Import QjY Qap Qj9 Qeg QbZ QlB QZO QEZ.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.

Import QpE.
Import Qo3 BBPc Q5F Qsp Qor QPf QZP Qsc QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd.
Import QEv QEA QDH.
Import Qkv QaF Qek Q0Q QaLl Qzy QjI Q7I QjM QaH1 Q5H QSg QR3 QSy QaWt.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd QSg.
Import Qek QEv QEA QDH.

Import Qbe QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Qiw Q3k QRi Qel Qt5 QbV QaiY Qij Qqw QatO QaE8 Qd7 Qis Qbh Qa9U.
Import QaEH QaYN Qxu QU QeJ QZ Qbr Q19 Qaco Qab4 Qa1T Qbv QaS Qet.
Import QcK QbA QBE Qatc.
Import QlJ Qba QGB QaTW Qag QZO.
Import Qsb QVO QEZ.
Import Qht QeH Qau QaU QcI Qdg Qnz Qb4 Qbk Qa03 Qc8 Qa02.
Import QFj QaKE QaTb QaSw Qfq QaS8 QaYJ QaS7 QaIr QaA7 Qah QR6 QQH QaDp QaBA Qawa QuH QacC QdN Qaf Qc1 Q6C.
Import QaW QNg.
Import QjB QYI QaRQ QaAD Qcn Qac Qa3 Qao.
Import QcH Qaq.
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qan Qga Qm4 QaV8 Qhk QaV Qsg Qp1 QbZ QbS Qbp QCW QiU Qaa QkW QgS Que Qae.
Import QaGx QFB Qy3 QEK FirstDirectRows QEj QaG Qby Qaz QaD Qa6.
Import QiD QapH Qkm BBCopy QdA QuC QvU QaJl Qjf Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN Qc6 QRc Qaz5 Qk4 QaSH QaVv QaNz QaBq Qazr QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qgd QN QacP Qy9 QG Qay Qsq Qsc Qju Qaw.
Import Qgj Qa7e QW4 QatD Qa7f QY Qj9.
Import HostMemory.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import Qbdz Qa9E Qbe3 QUA.
Import Qyi Qmm.
Import Q4Q QalW Qrd QR3 QV6 Q3F QbiP.
Import QSg QWE QSy Q26 QHL Q3D QbK Qcc Qia Qq7 Qlg QjL Qjp QY9 Q0Q Q20.
Import Qb6 Qay QaH Qtt QXU Q3H QIH QbsQ QbsR QPT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcod QIA Qcoe Qcof QSy Qaol Qaph.
Import QbMi QaZt QeD QvG.
Definition Ycm9(start:S)(x y:S)pc(byte:word 8):=let en:=Ybj(Ya2(dec_clock x))pc in
forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->
clock y<=clock u ->mapped en ->Yaw x ev rec ->YhM en ev rec ->Yab en ev ->YG ev ->w2n rec+104<=w2n ev ->
Ydo en u ev rec /\
forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Theorem YetZ input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
eval en Yan=Some(ValWord(w2w byte)) ->
YbL start x ->Yln x ->reached QG.entry_call start Ycc x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yfv x credit ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
Ycm9 start x y pc byte ->
(exists m,Yfv y m /\m+5<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya4 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:YhM en ev rec).
{ refine(YvK x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yej x en ev eq_refl Buf)Fr Gap)as((Next & Keep) & Ret).
destruct(proj1(Yei u y ev rec(f_equal(@Yx _)End)Next))as(Et & Rt & _).
assert(Obs:YdV(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YHh(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(Ya4q(dec_clock x)y j(proj1 Mx)Run W)as(e & Event & _ & _).
assert(Em:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+5<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez);pose proof(Yj3(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
left;change(spendable(Yl y)ev+5<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply YbQS;exact(YbDO(dec_clock x)y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:YgO y ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
refine(YbKu(dec_clock x)y ev rec tail origin stack credit 5 Nest(conj E(conj R(Qkv.Yim x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YOs x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+YgO y ev rec+5<=spendable(dec_clock x)ev+1+YgO(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Definition read_rule start lower byte := forall head x y j pc b,YdPV start lower byte head x y j pc b -> Ycm9 start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In byte Yfi ->byte<>253 ->dispatch_ready byte precondition start lower ->
(forall a en u(b:word 8)ev rec,Yl en=Yl a ->reached QG.entry_call start Yz en ->
w2n b=byte ->eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yaw en ev rec ->Yab a ev ->Yab en ev ->
YG ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->Ydp en ev ->YdU en ->
Ydo en u ev rec /\
forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev) ->
read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b(At & Past & On & Run & Next & Time & Bank & Meter & W & NC & Byte & Pc & Fetch & NE & NS).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Loop.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Al:forall ev rec,Yaw x ev rec ->Ydp en ev).
{ intros ev rec((Ev & _) & _);destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _).
unfold YD in Ev,A;rewrite Ev in A;injection A as <-;exact L. }
pose proof(proj1(YpZ x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,Yaw x ev rec ->Yab x ev).
{ intros ev rec((Ev & _) & _);destruct Bank as(a & r & tl & root & st & Lv & _ & _ & _ & _ & B & _).
pose proof(proj1(proj1 Lv))as E;unfold YD in *;rewrite E in Ev;injection Ev as <-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->
clock y<=clock u ->Yaw x ev rec ->YG ev ->w2n rec+104<=w2n ev ->
Ydo en u ev rec /\
forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YWq input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next
ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(Yei x en ev rec eq_refl Live)
(Yei x en ev rec eq_refl Live)(Yej x en ev eq_refl(Buf ev rec Live))
(Yej x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }

intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_self_drop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
dispatch_ready 71 YaD4 start lower ->read_rule start lower 71.
Proof.
intros D start U P Ready.
refine(range_ready_debit input ctxt s0 k lower 71 YaD4 D _ _ Ready _);[unfold Yfi;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in *;rewrite Byte in *.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & T).
split.
- exact(proj1(YdDQ input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Low Se Pe Fr Gap(Yfh a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix)
(YfS bs tx msg fence first a en ev Frame T)Al)).
- exact(Yk5V input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Low Se Pe Fr Gap(Yfh a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix)
(YfS bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem YbyO input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Yln x ->Yfv x n ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
List.In(w2n b) [71] ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
(exists m,Yfv y m /\m+5<=n) \/QaZt.cold y.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
refine(YetZ input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Case':YtJ en b \/Ytl en b)by exact Short.
destruct(Yby5 en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(Ybev en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In |- *;tauto. }
destruct Light as(L71 & _).
refine(range_self_drop input ctxt s0 k(cut+1)D U P L71 head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qbor.

Module QdUa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.


Import Qa6V Qy3 Qap Qij QtW.


Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.

Import QHj Qjf Qgw Qfq Qd6 QZ QFC.

Import extra.
Import panProps.
Import Qd6 Qbe Qxu QLx QEj Qbh4 QaA7 QaDt Qbgc QahW Qaqw QaGx QHj QaQ7 QY QT Qah Qa2 Qjf Qfq FirstDirectRows Qa21 Qt5 QZ Qap Qij Qnf QdN Qa6 QEi QeV QhJ Qd7 QJ Qd1 Qis Qa3 Qaz Qby Qae.
Import Qbv Qdf Qh2 Qao QN Qf2 QaV QCx QcE QgS Qab QFC QbxY.
Import QU Qcw Qrm QhY QdQ QhI Qat Qam QQ QaE QV6.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QR3.
 
Definition positive_range(i:option(N*N)):bool:=match i with Some(l,_)=>99<?l|None=>false end.
Definition is_nullary_charge f:=bool_decide(f=strlit "charge_gas").
 
Fixpoint no_return(p:prog 64):bool:=match p with
| Seq a b=>no_return a && no_return b
| If _ a b=>no_return a && no_return b
| Raise _ _=>true
| _=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(Yih _ H _ _ _ E)as Bad;contradiction].
- apply andb_true_iff in H as(A & B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in E.
+ injection E as -> <-;exact(IHp1 A _ _ _ L).
+ exact(IHp2 B _ _ _ E).
- apply andb_true_iff in H as(A & B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]in E;try discriminate E.
destruct(negb _)in E;[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat lazymatch type of E with context[match ?q with _=>_ end]=>destruct q in E end;discriminate E.
Qed.
Section Paid.
Variable leaf:prog 64->bool.
Fixpoint must_pay(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with
| panLang.Call(Some(None,None))f[e]=>is_nullary_charge f && positive_range(erange 6 env e)
| Seq a b=>must_pay env a || (no_return a && must_pay(after env a)b)
| If _ a b=>must_pay env a && must_pay env b
| Dec x _ e b=>must_pay(put env x(erange 6 env e))b
| DecCall x _ f args b=>must_pay(put env x(Y6u f(List.map(erange 6 env)args)))b
| _=>false end.

Definition returning_flow(r:option(result 64)):Prop:=match r with None=>True|Some(panSem.Return _)=>True|_=>False end.
Lemma returning_launch r:returning_flow r ->YaU r.
Proof. destruct r as[[| | | |v|tag ex|evt]|];cbn;tauto. Qed.

Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YG ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YD x ev /\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,YeM leaf callee p=true ->lreach root start p x ->I o x ->
evaluate(p,x)=(r,y) ->YaU r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->
Yha root start(I o)(DecCall k sh f args q)f args.




Theorem must_pay_sound p:forall env o x r y,YeM leaf callee p=true ->must_pay env p=true ->
lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+100<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[must_pay]in Pay;
lazymatch type of Pay with(if leaf ?q then _ else _)=true=>
destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[YeM]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as <- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YavH env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YaG3 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A & B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+ injection Run as <- <-;apply orb_true_iff in Pay as[Pay|Pay].
* exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
* apply andb_true_iff in Pay as(Falls & _).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+ pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
* pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
* apply andb_true_iff in Pay as(_ & Pay).
pose proof(IHp2 _ x u r y B Pay Right
(YbTC p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A & B);apply andb_true_iff in Pay as(Pa & Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name & Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.ltb_lt in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as <- <-;contradiction]. }
destruct Args as(v & V);destruct(YaG3 6 env x Fit e _ R v V)as(amt & -> & Low & _);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+ exfalso;exact(charge_never_returns _ _ _ _ Run).
+ pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K & B).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
destruct(_ && _)%bool eqn:Shape in Run;[|injection Run as <- <-;contradiction].
apply andb_true_iff in Shape as(A & C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as <- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(Y6u f(List.map(erange 6 env)args)))next)end.
{ refine(YavH env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(Ya8z x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+100<=spendable u ev)in Drop;change(spendable v ev+100<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
End Paid.
Theorem paid_body_drop {F}(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:
mapped h ->YG ev ->
(forall o site f args,callee f=true ->YJ site f args ->
Yha p h(YWi h ev rec o)site f args) ->
YeM Ysa callee p=true ->must_pay Ysa env p=true ->fits env h ->
YhM h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(must_pay_sound Ysa p h ev callee(YWi h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(YaPX h ev rec o x y Eq).
- intros o x W;exact(Ycu7 h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.Qis.YbgE p h(YWi h ev rec o)(YaPX h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QdUa.

Module QdUb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qd6 Qbe Qxu QLx QEj Qbh4 QaA7 QaDt Qbgc QahW Qaqw QaGx QHj QaQ7 QY QT Qah Qa2 Qjf Qfq FirstDirectRows Qa21 Qt5 QZ Qap QFC Qij QaV Qnf QdN QQ Qa6 QEi QeV QhJ Qd7 Qao QJ Qd1 Qis QN Qa3 Qaz Qby Qae.
Import list.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Import Qa6V Qy3 Qap Qij QtW.
Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.
Import QHj Qjf Qgw Qfq Qd6 QZ QFC.
Import QgS QaIr QaGx QV6 QR3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QdUa.
Example storage_pay:must_pay Ysa[](Yh guestFn_op_tstore)=true /\
must_pay Ysa[](Yh guestFn_op_sload)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fits_none {F}(s:state 64 F):fits[]s.
Proof. intros x i L;discriminate L. Qed.

 
Theorem tstore_body_drop {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb v:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YhM h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run.
refine(paid_body_drop YJD(Yh guestFn_op_tstore)[]h t ev rec v M Fr _ tstore_checked(proj1 storage_pay)(fits_none h)Live Run).
intro o.
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(Yb5F _ h ev rec M Fr Gap o site f args _ Here).
unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(Yb5N _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt q kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(YaI6 h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
apply(YaI6 h ev rec Fr Gap o x z W).
+ exact(YaeK x z args b ls rt q(YcV _ _ _ _(proj1 M)At)En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt q
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QdUb.

Module QdeF.

Import Qbe QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Qiw Q3k QRi Qel Qt5 QbV QaiY Qij Qqw QatO QaE8 Qd7 Qis Qbh Qa9U.
Import QaEH QaYN Qxu QU QeJ QZ Qbr Q19 Qaco Qab4 Qa1T Qbv QaS Qet.
Import QcK QbA QBE Qatc.
Import QlJ Qba QGB QaTW Qag QZO.
Import Qsb QVO QEZ.
Import Qht QeH Qau QaU QcI Qdg Qnz Qb4 Qbk Qa03 Qc8 Qa02.
Import QFj QaKE QaTb QaSw Qfq QaS8 QaYJ QaS7 QaIr QaA7 Qah QR6 QQH QaDp QaBA Qawa QuH QacC QdN Qaf Qc1 Q6C.
Import QaW QNg.
Import QjB QYI QaRQ QaAD Qcn Qac Qa3 Qao.
Import QcH Qaq.
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qan Qga Qm4 QaV8 Qhk QaV Qsg Qp1 QbZ QbS Qbp QCW QiU Qaa QkW QgS Que Qae.
Import QaGx QFB Qy3 QEK FirstDirectRows QEj QaG Qby Qaz QaD Qa6.
Import QiD QapH Qkm BBCopy QdA QuC QvU QaJl Qjf Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN Qc6 QRc Qaz5 Qk4 QaSH QaVv QaNz QaBq Qazr QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qgd QN QacP Qy9 QG Qay Qsq Qsc Qju Qaw.
Import Qgj Qa7e QW4 QatD Qa7f QY Qj9.
Import HostMemory.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics Parameters.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import Qbdz Qa9E Qbe3 QUA.
Import Qyi Qmm.
Import Q4Q QalW Qrd QSg QR3 QV6 Q3F QbiP QSy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Import Qbyh QdUb.
Lemma YjPE {F}(en z:state 64 F)op f p rv ev:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(p,One)) ->mapped en ->
(forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->
spendable u ev+100<=spendable en ev) ->
evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost & R)Fn M Pay Body.
destruct(YkK _ _ _ R(YaY en op)eq_refl)as(_ & Eq & _);rewrite Eq in Body.
destruct(Yakn f p(YaY en op)z rv(proj1 M)(YwS _ _ Fn)Body)as(v & last & E & Mem & _).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybh,Yj in *;rewrite Mem;exact Drop.
Qed.
Theorem range_transient_drop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
dispatch_ready 93 Yaic start lower ->read_rule start lower 93.
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(range_ready_debit input ctxt s0 k lower 93 Yaic D _ ltac:(lia)Ready _);[unfold Yfi;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:Yaic en ev rec).
{ destruct Fields as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(YPP a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(YccY input ctxt s0 k en ev rec D Site Tab)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k en D Site)as(block & kb & Lo & Kal & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k en _ _ D Site(reached_root _ _))as(b' & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in *;rewrite Byte in *.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(Ycc3 en u ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(YjPE en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w 93))))in *.
pose proof(Yhy en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n Yy)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v
Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
End QdeF.

Module QbMj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 Qku Qyh Q0Q QoW QdA QaSz QA3 Qjf Qb8 QHL QaK Qek Qdi Qa1 Qbj QbF Qap Qca Qak QbK Qa5 QQ QMz QEB QbS Qbp QaH QBw QCr QJ Qlg Q3D QSU QN QG Qay Qbh QgS QmK Qaw.
Import SourceSemantics.
Import QiV QEv QEA QDH QcB QdC Q2q Qzy QRs QX7 QaWs.
Import Qho QVS QaLl QcO Qkf.
Import QaE5 QaUA QoW QaH0 Qk6 QhR QEj QaHx QaHv QaTc QdA Qga QjM QjI Qor QSU.
Import QbV Qa2 Qbp QdE Qit QaL Qiy QaQ Qac.
Import QjF QaA QcP Qbo Qah QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS.
Import QgR Qam Qao Qbg Qa6 QaV Qhw QeT.
Import Qd6 Qjg QeO QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.

Import QHg QHm QGN QJx Qpl Qdw QIS QlM.

Import QuB QahS.
Import Qvn Q4t Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import Qer QeL QaiD.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK Qel Qce Qm3 QAB Qb1.
Import QFU Qdi.
Import QLO QAj.
Import Qkc QbS QhH QHv QJR.
Import Qk7 Qfq QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qbj.
Import QFV QNL.
Import QMD QBL QyP Qpp QHr Qr9.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.

Import Q6W.
Import Qfc QdE Qre QaE Qcl QaQ QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw.

Import QmC QaK Qer Qap Qox Qa1 QiT QaC QGF Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QcR QbE.
Import QsD.
Import Qdy QOI Qcz Qeh QrO.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj.


Import Qaam.
Import QQB Qab2.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx QbQ Qacn Qkw QbA.
Import Qaee.
Import Qaes Qaef Qom QaV Qbv.
Import QZS Qxl Q8K Qet Qakh.
Import Qab3 QBE QoH Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 QbF.
Import QoT Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Import Qxp QRW QBq.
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
Import Ast HostMemory.
Import QaIv QaTg QaEI Qgw Qk4 QgS.
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3.
Import QaKk QuH Qaup Qj9 Qjf Qaj QG.
Import panSem.
Import QvO Qiz.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import alignment.
Import SourceSemantics.
Import QjY Qap Qj9 Qeg QbZ QlB QZO QEZ.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.

Import QpE.
Import Qo3 BBPc Q5F Qsp Qor QPf QZP Qsc QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd.
Import QEv QEA QDH.
Import Qkv QaF Qek Q0Q QaLl Qzy QjI Q7I QjM QaH1 Q5H QSg QR3 QSy QaWt.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z Qyi Qmm.
Import Q4Q Qrd QSg.
Import Qek QEv QEA QDH.

Import Qbe QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Qiw Q3k QRi Qel Qt5 QbV QaiY Qij Qqw QatO QaE8 Qd7 Qis Qbh Qa9U.
Import QaEH QaYN Qxu QU QeJ QZ Qbr Q19 Qaco Qab4 Qa1T Qbv QaS Qet.
Import QcK QbA QBE Qatc.
Import QlJ Qba QGB QaTW Qag QZO.
Import Qsb QVO QEZ.
Import Qht QeH Qau QaU QcI Qdg Qnz Qb4 Qbk Qa03 Qc8 Qa02.
Import QFj QaKE QaTb QaSw Qfq QaS8 QaYJ QaS7 QaIr QaA7 Qah QR6 QQH QaDp QaBA Qawa QuH QacC QdN Qaf Qc1 Q6C.
Import QaW QNg.
Import QjB QYI QaRQ QaAD Qcn Qac Qa3 Qao.
Import QcH Qaq.
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qan Qga Qm4 QaV8 Qhk QaV Qsg Qp1 QbZ QbS Qbp QCW QiU Qaa QkW QgS Que Qae.
Import QaGx QFB Qy3 QEK FirstDirectRows QEj QaG Qby Qaz QaD Qa6.
Import QiD QapH Qkm BBCopy QdA QuC QvU QaJl Qjf Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN Qc6 QRc Qaz5 Qk4 QaSH QaVv QaNz QaBq Qazr QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qgd QN QacP Qy9 QG Qay Qsq Qsc Qju Qaw.
Import Qgj Qa7e QW4 QatD Qa7f QY Qj9.
Import HostMemory.
Import Qgj QK7 Qkh Qj2 Qho QdA QuC QvU Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QiT QaH QcO Qzr Qlc QPM Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Import Qgd QiS Qb8.
Import Qnr QaB QE7 QcK QaE Qbq QbA Qbs QxQ QnA Qar QcZ Qhz Qad Qcd.
Import Qi7 Q2a Qxu QJt QeL Qke Qm7 Qcw Qaj Qm4 Qhk Qbr Qp1 Qer QeR QfY QkW Qae.
Import QYm Q5E QrT Qwh Qaz Qa6.
Import QuN QUJ QLx QVS QFj QgZ Qjf Qan Qga QaK Qsg QbZ QbS Qbp Qai Qaa QG QgS Que.
Import QVG QuH.
Import Q2Q BBCopy QbQ Qet QaQ.
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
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

Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Import QJt QUJ QVb QLW QMB Q2D QRc.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics.
Import QkB.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import Qbdz Qa9E Qbe3 QUA.
Import Qyi Qmm.
Import Q4Q QalW Qrd QR3 QV6 Q3F QbiP.
Import QSg QWE QSy Q26 QHL Q3D QbK Qcc Qia Qq7 Qlg QjL Qjp QY9 Q0Q Q20.
Import Qb6 Qay QaH Qtt QXU Q3H QIH QbsQ QbsR QPT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcod QIA Qcoe Qcof QSy Qaol Qaph.
Import QdeF Qbyh.
Theorem YbAn input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Yln x ->Yfv x n ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
List.In(w2n b) [93] ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
(exists m,Yfv y m /\m+100<=n) \/QaZt.cold y.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
refine(YfBL input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Case':YtJ en b \/Ytl en b)by exact Short.
destruct(Yby5 en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(Ybev en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In |- *;tauto. }
destruct Light as(_ & _ & _ & Tr & _).
refine(QdeF.range_transient_drop input ctxt s0 k(cut+1)D Tr head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QbMj.

Module Qb0N.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QDV QaZt Qbvr Qbyg QSU.
Import QaZu QbBC.
Import Qa0H.
Import Qbyh.
Import Qbbr.
Import Qabw.
Import Qbqr Qbor QbMj.
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbM s t k /\YAM s t b j /\k<=139+j) \/YbM s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yam1(set_clock(k+3)s0)1 ->Y6H QG.entry_call start ->
five_split QG.entry_call start rate cheap ->YaYI QG.entry_call start rate(dear*5) ->139+storage_cheap<=cheap ->139+YUn<=cheap ->
YTD QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbM s t j ->j+rate*room t<=dear*32+rate*room s) ->
Qbqr.ledger_rounds QG.entry_call start Yafk cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(YJn s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YagI 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YagH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMp;[exact Run|discriminate]).
assert(On:Yal Yap x=true)by(apply YTv;[exact Act|lia]).
assert(On':Yal Yap y=true)by(apply YTv;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Ycc x)by(rewrite Up;exact(YadX 3 _ _ _ _ At)).
destruct(YU2 _ _(proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(YaBk _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQw s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQw y t i eq_refl eq_refl)).
destruct(YaQ YI YU(dec_clock x))as(j2 & W2).
destruct(classic(YbM(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YaU5 input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(YDm x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YGs _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YaQD 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbM(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YaYy 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(YHh _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgO s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y7 x).
{ destruct Drops as(_ & U & P & _).
exact(YlZ(set_clock(k+3)s0)x Ycc(1+1)Mu(Qau.Yad _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKL;exact Pc|].
rewrite Dx;change(Ybj(Ya2(more 3(dec_clock s)))pc)with(more 3(Ybj(Ya2(dec_clock s))pc));rewrite YKL;exact Fetch. }
pose proof(YaYi input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Yafk t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGs _ _ _ Pm(Back _(Yjm _ x y l Bank Stay Fx)))|lia].
- pose proof(YDm x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Yafk t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32 /\exists n',Yfv t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(YbyO input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(YbAn input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(Ylt 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(Ya7S input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(Ylt 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Ya9Z(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _ Pm3(Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(Ylt 3 t m3 Pm3)]|lia]]].
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(YaUj input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(Ylt 3 t m3 Pm3)]|lia]]].
+ pose proof(YDm x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(Ylt 3 t m3 Pm3)]|lia]]].
+ apply Cheap.
assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YaX8 input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(Ya2L input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+ pose proof(YDm x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End Qb0N.

Module Qb0O.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.


Local Opaque grow Ynd Yeg known YkZ.
Import Qacy.
Lemma leaf_given {F} root(start:state 64 F):
Ycg root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ycg root start)trie_given).
{ constructor;[refine(YhB _ _ "trie_lookup" _ _ _(Yfu _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YaEQ root start trie_given(YVY trie_given)(strlit "ws_account_leaf")
(YacT root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(Ycg root start)extras ->
Yfc lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(YmZ root start extras G) (Yot root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import QdT8 QaZu Qa0H.
Import Qb0N.
Theorem quick_given quick_price(checked:Yg1(Ynd account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true):Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ G(YaI _ _ YIk QbMf.done_pairs_hold)));intros input ctxt s0 k(H & Site & Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ycg YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YaKL YU s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges quick_price
Gm _(YhP _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Yup;[exact(YmZ _ _ _ Gm)|apply Yot|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qb0O.

Module QdUc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import Qd3 QYx Q6k QcQm Qdd6.
Local Opaque evaluate source_work.
Import Qbvn.
Local Abbreviation slot:=(strlit "authority").
Section Alternate.
Variable quote:prog 64 ->option N.
Definition cheap_item C m:option N:=
match YaZ m(strlit "u256_is_zero"),YaZ m(strlit "u256_fits_word"),YaZ m(strlit "recover_authority")with Some z,Some w,Some v=>
match YaXS C m check_one,YaXS C m YdmA,quote recovered,quote closing,YaXS C m advance with Some a,Some b,Some y,Some hi,Some s=>
if y+hi<=?C*24 then Some(60+z+w+v+a+b+s)else None |_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>
paid_quote C(YNm m) (YaZ m) (YaM9 C m) (loop_mark(YI YVu+(YI YVu+n)*Yj2 120))60 YauA end.
Local Opaque YvG sharp_rows Yii Yi paid_quote.
Example flat_floors:floor_ok(Yh guestFn_u256_is_zero)=true /\floor_ok(Yh guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_is_zero"))=Some(Yh guestFn_u256_is_zero) /\
option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_fits_word"))=Some(Yh guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:Yoa.
Hypothesis Env:Ykr root start(YaZ m).
Lemma part_ok p n:YaXS C m p=Some n ->Ych C root start p n.
Proof.
intro Q;unfold YaXS in Q.
assert(N0:forall q j,List.In(q,j) (marked_regions no_mark p) ->Ych C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(YNm m) (YaZ m) (YaM9 C m)no_mark root start(YaJn root start m Env)Env(YciY root start C m Env)60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some body ->floor_ok body=true ->YaZ m f=Some n ->
forall ps b rt,FLOOKUP Yi f=Some(ps,(b,rt)) ->Ych C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(YFS C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Hypothesis Pay:forall p n,quote p=Some n ->Ych C root start p n.
Lemma cheap_item_ok n:cheap_item C m=Some n ->Ych C root start YLY n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q]end.
destruct(_<=?_)eqn:Cap in Q;[|discriminate Q];apply N.leb_le in Cap.
destruct Ybgl as(S1 & S2 & S3 & S4 & S5);destruct item_strides as(T1 & T2 & T3).
set(hi:=n6)in *.
assert(Tail:YaLX C slot root start closing(1+(YI(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(YcGb C slot root start _ _(part_ok _ _ E6))]. }
pose proof(Yfs9 C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate)
(Env _ _ _ _ _ recovery_entry E1)(Pay _ _ E4)Cap)as Rec.
pose proof(YdiX C hi slot root start eh _ _ _ _ Rec(YdiZ C hi slot root start))as Rec2.
pose proof(YdiX C hi slot root start eg _ _ _ _ Rec2(YdiZ C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(Yfta C hi slot root start _ _ _ _ Rec3 Tail(Pay _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(YcGb C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(YcGb C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(Yhs0 C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(Y8r C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with |-context[YI ?p]=>let v:=eval vm_compute in(YI p)in change(YI p)with v end.
lia.
Qed.
Local Opaque YauA YVu YLY.
Theorem low_rate_ok n:low_rate C m=Some n ->Ych C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold low_rate in Q;destruct(cheap_item C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok k I)as Item.
set(l:=YI YVu+(YI YVu+k)*Yj2 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)YauA) ->Ych C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Yebl C root start k Item). }
exact(paid_quote_ok C(YNm m) (YaZ m) (YaM9 C m) (loop_mark l)root start(YaJn root start m Env)Env(YciY root start C m Env)60%nat YauA n N1 Q).
Qed.
End Low.
End Alternate.
End QdUc.

Module QbcM.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.


Local Opaque grow Ynd Yeg known YkZ.
Import Qacy.
Import Qbvn Qb0O.
Import ListNotations.
Definition YhE2:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition Yebm:=YkZ lean_rate(known(Yeg extras)sharp_rows)Yii 200 YhE2[(strlit "ws_get_account_optional",([top],66322741437990))].
Definition Yebn:=walk lean_rate(known(Yeg extras)sharp_rows)Yii Yebm 200[].
Import Qh4 Qt9 QJv QbL1 QDV Qb0M QbVs QaSQ QdeE QUg QuR QdUc.
Definition YbT1:N:=90000000000000.
Definition signer_flat:N:=80137269894864250.
Local Opaque low_rate.
Print signer_flat.
Lemma marked_checked:Yg1(low_rate Yebn YbT1 YcBy)signer_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem signer_delegation:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych YbT1 QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)signer_flat).
Proof.
pose proof marked_checked as Q;intro O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(Ycg(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Rs:List.Forall(Yfc lean_rate(Yh guestFn_set_delegation)s)Yebm).
{ unfold Yebm;apply Yup;[exact(YmZ _ _ _ Ge)|apply Yot|].
constructor;[exact(ws_entry _ _ Ge)|constructor]. }
refine(low_rate_ok Yebn(Yh guestFn_set_delegation)s YbT1 YcBy _ _ _(YhP _ _ Q)s(reached_root _ _)).
- refine(QuR.put_given _ _ _(strlit "recover_authority",YaK0) (YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm))_).
refine(YhB _ _ "recover_authority" _ _ _(Yfu _ _ _ _(Yg7i _)));vm_compute;reflexivity.
- intros p n W z Re M H;unfold Yebn in W;exact(Qts.walk_ok lean_rate _ Yii _ _ _(YmZ _ _ _ Ge) (Yot _ _)Rs 200%nat p[]n z W Re M H(Qnj.knows_none _ z)).
Qed.
End QbcM.

Module Q4f.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import QNZ.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Import Q1d Q4e QLq.
Import QQx Q2G Q3g.

Import Q47 Qdi QiJ Qazy.


Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,
reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbM s t j ->
j+rate*room t<=price+rate*room s).
End Q4f.

Module QdUd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.


Import Qa6V Qy3 Qap Qij QtW.


Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.

Import QHj Qjf Qgw Qfq Qd6 QZ QFC.

Import extra.
Import panProps.
Import Qd6 Qbe Qxu QLx QEj Qbh4 QaA7 QaDt Qbgc QahW Qaqw QaGx QHj QaQ7 QY QT Qah Qa2 Qjf Qfq FirstDirectRows Qa21 Qt5 QZ Qap Qij Qnf QdN Qa6 QEi QeV QhJ Qd7 QJ Qd1 Qis Qa3 Qaz Qby Qae.
Import Qbv Qdf Qh2 Qao QN Qf2 QaV QCx QcE QgS Qab QFC QbxY.
Import QU Qcw Qrm QhY QdQ QhI Qat Qam QQ QaE QV6.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qd6 Qbe Qxu QLx QEj Qbh4 QaA7 QaDt Qbgc QahW Qaqw QaGx QHj QaQ7 QY QT Qah Qa2 Qjf Qfq FirstDirectRows Qa21 Qt5 QZ Qap QFC Qij QaV Qnf QdN QQ Qa6 QEi QeV QhJ Qd7 Qao QJ Qd1 Qis QN Qa3 Qaz Qby Qae.
Import list.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Import Qa6V Qy3 Qap Qij QtW.
Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.
Import QHj Qjf Qgw Qfq Qd6 QZ QFC.
Import QgS QaIr QaGx.
Import Qdt QV6 QR3.
Import Qtt QaH QdG Qay Qb6 Qdn.
Import Q3F QaYP QXU Q3H.
Open Scope N_scope.
Import ListNotations.
Import QIH QCU.
Import QcQb Qaq2 QqD.
Definition YhnT:=List.fold_left YarZ[strlit "is_warm_storage_key"] (YvG |+ (strlit "sk_make",1700)).
Lemma YlKg F:@Ydk F(YaZ YhnT).
Proof.
refine(Ya58 F _ _(YmI _ _[(strlit "addr",One);(strlit "key",One)]_ One _ YQH _(QcQb.key_budget F))).
vm_compute;reflexivity.
Qed.
Definition early_table(f:funname):=if bool_decide(f=strlit "get_storage") || bool_decide(f=strlit "warm_storage_key")then None else YaZ YhnT f.

 
Lemma early_table_sound F:@Ydk F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct(_ || _)%bool;[discriminate|exact(@YlKg F f args p sh n L)]. Qed.
Definition load_early:=Eval vm_compute in match before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.

Local Definition scratchStart:N:=2952790016.
 
Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:
List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart ->
(forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->
YhM h ev rec ->spendable h ev<100 ->
before Ysa 100 early_table Yaf1[] (Yh fn)=Some n ->
evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YI(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YFM)by(unfold YFM;cbn[List.In]in *;tauto).
assert(Sites:forall o site f args,Yaf1 f=true ->YJ site f args ->
Yha(Yh fn)h(YWi h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Yaf1 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(Yb5F _ h ev rec M Fr Gap o site f args _ Here).
unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(Yb5N _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Ywn fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(YaI6 h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z rv kaddr C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
apply(YaI6 h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(YecL Ysa 100 early_table Yaf1(Yh fn)h ev(YWi h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(YaPX h ev rec o x y Eq).
- intros o x W;exact(Ycu7 h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.Qis.YbgE(Yh fn)h(YWi h ev rec o)(YaPX h ev rec o)(proj1 M)Yaf1(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.

Print load_early.
Print store_early.
End QdUd.

Module Qbbs.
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

Import Qgj Qo3 Qmp Qj0 Qkm Qhq Qku Qyh Qpz QLy QCJ Qj2 QhR QnJ QdA QT QFm QDH Qkc QU Qmw QyP QaK Qek QiV Qdi Qa1 Qbj Qca Qzy Qak Qaj QaL QL9 QEv QEA QaV Qpb QcB Qa5 QQ Qex QZ8 QSg Q0l Q5f QWE Q5g QX7 Q3Q Q4R QR3 QZR QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 Q0k Qnb QjI Qab Qkv Qai QaH QcO QsD QJ Q4m Qgd QIp QN Qk8 Qkf QG Qay Qbh Qaw.
Import Qga.

Import QmW.
Import QYo.
Import Q0Y.
Import Q0j.

Import Qps Qkm Qms.
Import QTe QFR QXT QAr Q1B.
Import Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS QwD Qkq QeP Qk1 QkF Qai Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1 QcY QFr Qx5 QwP Qu4 Qju QkB QNB.
Import Qk4 QFJ QCK Qxj Qsq QvU QuC Qmp.
Import Q0J.
Import QaN Qqb QMR Qms Qaa QN.
Import Q3p.
Import QSg QWE QX7 Q0k Q20 Q6K Q3y Qwr Q3k QFj QGB Qaz QRi QhR Qbh QgS QkS QaQ.
Import Qb6 Qay QaH Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor.
Import QdC QcB Qcx Q3G Q3E QsD Qa5 QEj Q5I Qis.
Import QmQ QjV Qgi Qgl QhM QkJ QJV.
Import QXU Q5M Q3H QIH QPT QIA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QKe QdUd.
Definition storage_cheap:=Eval vm_compute in N.max(YYC 84+(4+load_early)) (YYC 85+(4+store_early)).
Lemma load_route_steps:YfR(n2w 84:word 64)dispatcher=Some(YYC 84,Some(YkV(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:YfR(n2w 85:word 64)dispatcher=Some(YYC 85,Some(YkV(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YYC 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YYC 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU x ->
evaluate(YU,x)=(None,y) ->source_work YI YU x=Some i ->~YbM x y i ->
List.In(w2n b) [84;85] ->eval x(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2 x)pc in
eval en Yan=Some(ValWord(w2w b)) ->source_work YI dispatcher(YaY en(w2w b))=Some j ->
Yag4 x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev & rec & Al & Fr & Gap & Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlC _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ynt x y i(proj1 Mx)Run W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YcUX x y i(proj1 Mx)Run W)as[Clean|(p & b' & z & j2 & P1 & F1 & J2 & Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as <-.
pose proof(Yj3 x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yclo input ctxt s0 k en D Site)as(bs & kb & Bs & Key & Fit & Fits).
change(w2n Qae.Yy)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv & E & _)|(exn & h & E & _)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r & Ran & Nt).
assert(One:forall v f body n,w2n b=v ->YfR(n2w v:word 64)dispatcher=Some(YYC v,Some(YkV f)) ->
FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->
before Ysa 100 early_table Yaf1[] (Yh body)=Some n ->j<=YYC v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in *.
pose proof(YTs _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in *.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qby.sk_key=Some(ValWord(YE bs))).
{ intros p u0 Here;pose proof(Yn _ _ _ _ _ _ Body Here)as Path.
destruct(Ylm input ctxt s0 k en p u0 D Site Path)as(b1 & B1 & Sk).
rewrite(YDW en u0 _(proj1 Me)Path),Bs in B1;injection B1 as <-;exact Sk. }
pose proof(YkK _ _ _ Route(YaY en(n2w v))eq_refl)as(_ & Eq & Price).
rewrite Eq in Ran.
destruct(YaQ YI(YkV f)(YaY en(n2w v)))as(l & L);rewrite L,J in Price.
assert(j=YYC v+l)by exact(Yc94 _ _ Price);subst j.
destruct(YeL2 f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' & u' & h' & E' & Nt' & H' & Le).
pose proof(poor_handler body h u' ev rec kb(YE bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All
(YvK x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
Definition storage_rounds root(start:S):=forall s t credit j b i,
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->Yfv s credit ->
evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->source_work YI YU(dec_clock s)=Some j ->
List.In(w2n b) [84;85] ->~YbM(dec_clock s)t j ->YAM(dec_clock s)t b i ->j<=139+i ->
j<=139+storage_cheap \/exists m,Yfv t m /\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yam1(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc & Pc & Fetch & I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YagI 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YagH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMp;[exact Run|discriminate]).
assert(On:Yal Yap x=true)by(apply YTv;[exists v;auto|lia]).
assert(On':Yal Yap y=true)by(apply YTv;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Ycc x)by(rewrite Up;exact(YadX 3 _ _ _ _ At)).
destruct(YU2 _ _(proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
destruct(YaQ YI YU(dec_clock x))as(j2 & W2).
assert(NC2:~YbM(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(YaQD 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc)by(rewrite Dx,YKL;exact Pc).
assert(Fetch2:eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybj(Ya2(more 3(dec_clock s)))pc)with(more 3(Ybj(Ya2(dec_clock s))pc));rewrite YKL;exact Fetch. }
destruct(YhcB input ctxt s0(k+3)1 x y credit j2 pc b D(YaBk _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter
(Yqu 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m & Pm & Deep)|Poor].
- right;exists m;split;[exact(Ylt 3 t m Pm)|exact Deep].
- left.
assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
End Qbbs.

Module Qbos.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QDV QaZt Qbvr Qbyg QSU.
Import QaZu QbBC.
Import Qa0H.
Import Qbyh.
Import Qbbr.
Import Qabw.
Import Qbqr Qbor QbMj.
 
Definition Ycav root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,w2n b<>71 /\~YbM s t k /\YAM s t b j /\k<=139+j) \/YbM s t k).
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbM s t k /\YAM s t b j /\k<=139+j) \/YbM s t k).

Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yam1(set_clock(k+3)s0)1 ->Y6H QG.entry_call start ->
five_split QG.entry_call start rate cheap ->Ycav QG.entry_call start rate(dear*5) ->139+Qbbs.storage_cheap<=cheap ->139+YUn<=cheap ->
YTD QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbM s t j ->j+rate*room t<=dear*32+rate*room s) ->
Qbqr.ledger_rounds QG.entry_call start Yafk cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(Qbbs.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(YJn s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YagI 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YagH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMp;[exact Run|discriminate]).
assert(On:Yal Yap x=true)by(apply YTv;[exact Act|lia]).
assert(On':Yal Yap y=true)by(apply YTv;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Ycc x)by(rewrite Up;exact(YadX 3 _ _ _ _ At)).
destruct(YU2 _ _(proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(YaBk _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQw s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQw y t i eq_refl eq_refl)).
destruct(YaQ YI YU(dec_clock x))as(j2 & W2).
destruct(classic(YbM(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YaU5 input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(YDm x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YGs _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YaQD 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbM(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YaYy 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(YHh _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgO s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y7 x).
{ destruct Drops as(_ & U & P & _).
exact(YlZ(set_clock(k+3)s0)x Ycc(1+1)Mu(Qau.Yad _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKL;exact Pc|].
rewrite Dx;change(Ybj(Ya2(more 3(dec_clock s)))pc)with(more 3(Ybj(Ya2(dec_clock s))pc));rewrite YKL;exact Fetch. }
pose proof(YaYi input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Yafk t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGs _ _ _ Pm(Back _(Yjm _ x y l Bank Stay Fx)))|lia].
- pose proof(YDm x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Yafk t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32 /\exists n',Yfv t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(YbyO input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(YbAn input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(Ylt 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(Ya7S input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(Ylt 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Ya9Z(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _ Pm3(Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(Ylt 3 t m3 Pm3)]|lia]]].
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(YaUj input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(Ylt 3 t m3 Pm3)]|lia]]].
+ pose proof(YDm x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(Ylt 3 t m3 Pm3)]|lia]]].
+ apply Cheap.
assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YaX8 input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(Ya2L input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+ pose proof(YDm x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGs _ _ _(Ylt 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(Yjm _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End Qbos.

Module QczV.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QbL8 QaaX.
Import QaZu Qa0H.
Import Qbbr Q4f QbMh.
Import Qbos Qbqr.
Theorem hot_frames_from five rate cheap dear terminal middle high clean:
middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->
covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+Qbbs.storage_cheap<=cheap ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>Ycav QG.entry_call(set_clock k s0)rate five) ->five<=dear*5 ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)rate cheap) ->YGj rate YU terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych rate Yar sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal YBu(YBu+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Old Fits Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _(YaI _ _ Split Old) (YaI _ _ Med Cl)))(YaI _ _(YaI _ _(YaI _ _ Dear Done)YbaF)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & (Rounds & OldRows) & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _)sys Top.
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Yafk cheap dear terminal rate _ _
(YoE rate _ _ Yar sys YU terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(Qbos.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds _ Cs Cc _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+ intros a b i Reach Map Has Run W;destruct(OldRows a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+ intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+ intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(Yn _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(YcKu s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YGs _ _ _ P L)_)));lia.
Qed.
End QczV.

Module Qcog.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbfg QaF0 Qfe Q0v Qbvf Qb6z QcdZ QcnL Qb6A QcQA QbIy.
 

Import Qkp.
Definition div_op:spec:=fun vs w kx kr=>
tracked Yhrn YaGH small_quotient vs w kx kr \/
tracked(fun _ _=>True)Qabv.Ya7F(fun _ _ _ _=>True)vs w kx kr.
Definition taylor_ops:specs:=[
(strlit "u256_from_word",YbZD);
(strlit "u256_is_zero",Ycen);
(strlit "u256_mul",Yaw2(strlit "u256_mul")YduR YbeG);
(strlit "u256_mul_full",Yaw2(strlit "u256_mul_full")Ydw8 YbZI);
(strlit "u256_div",div_op);
(strlit "u256_add",Ygt 100000);
(strlit "trap_with",trap_op)].
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply Yfk2|].
apply specs_cons;[apply YesO|].
apply specs_cons;[apply YevJ|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YLJ _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YNE _ _ _ E).
Qed.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 1700000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:YmF(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Example quick_value:Qabv.Ya7F=434100.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbeP Qabv.Ya7F.
Ltac pay_series := unfold after in *;unfold YaGH,YZi,YUq,YG2,YzU in *;
repeat match goal with H: ?X |- _ => lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den := (n2w 11684671:word 64).
Lemma quad_limit a b c d:Yxa a b c d<2^256.
Proof.
pose proof(Ymv a);pose proof(Ymv b);pose proof(Ymv c);pose proof(Ymv d).
unfold Yxa,wrap in *;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671 /\ i*11684671<2^34 /\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out);
(strlit "acc",Y39 a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0 <-> Yxa a b c d<>0) /\
YblT(w2n n)11684671 i(Yxa a b c d) /\ k+1100000*(1284-i)<=1500000000.
Ltac from_eq:=match goal with H:Ydw1[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with |- _ /\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,YbZD,Ycen,Yaw2,trap_op,div_op,Yaw2;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:YbeG _ ?v |- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:Yceo _ _ ?v _ |- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(YfE(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply YfdV;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;try(right;twalk);rewrite ?quick_value in *;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:Yxa a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(Yd1U _ _ _ _ W A))as Step.
match goal with H:YbZI _ ?p |- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:Yxa ee ff gg hh=0).
{ apply YdIO. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:YbeG _ ?x |- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
left;open_tracked.
{ exists aa,bb,cc,dd,(n2w(i*11684671):word 64);split;[reflexivity|rewrite Di;auto]. }
{ intros digitK BK;apply Hx;clear -Pay H H1 H5 H7 MC FC Step BK;unfold after,YaGH,YZi,YUq,YG2,YzU in *;lia. }
intros vq wq k4 Bq ResultQ.
twalk;try(apply Hx;first[clear -Pay H H1 H5 H7 MC FC Step Bq H8|clear -Pay H H1 H5 H7 MC FC Step Bq];unfold after,YaGH,YZi,YUq,YG2,YzU in *;lia).
match goal with H:small_quotient _ _ ?q _ |- _=>
destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:Yceo _ _ ?x _ |- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply YfdU;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B5:k5<=_ |- _=>clear -Pay H H1 H5 H7 MC FC Step Bq B5 end.
unfold after,YaGH,YZi,YUq,YG2,YzU in *;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)1700000100.
Proof.
intros D.
refine(Yta F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in *;try lia.
exists x;reflexivity.
Qed.

Import Qcoc QcnK Qdez QdeB QcQB QczT.

Import IRLowerDivExactQuotient(needed_two,exact_quotient).
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh[((a&b&c&d&x&E&P&B)&Hx&Hr)|(_&Hx&Hr)].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(YyI F _ _ _ _ _ Ycxa(Qabv.YbiX F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
exact I.
Qed.
Theorem blob_from_two F:needed_two F ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)1700000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.

Theorem Yc3l F:
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)1700000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End Qcog.

Module Qbs1.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].

 


Definition YixO:=[(strlit "calculate_blob_gas_price",1700000100);(strlit "u256_divmod",Qabv.Yaow);(strlit "u256_div",Qabv.Ya7F);(strlit "u256_mod",QNT.Ya7E);(strlit "u256_mulmod",QNT.Y1O);(strlit "u256_addmod",QNT.Y1O)].
Definition YawO:=YixO++[(strlit "memcpy",QaQR.copy);(strlit "memzero",QaQR.zero)].
Definition YcP6:=List.map strlit["stack_push";"u256_sdiv";"u256_smod";"op_add";"op_mul";"op_sub";"op_div";"op_sdiv";"op_mod";"op_smod";"op_addmod";"op_mulmod";"op_exp";"op_signextend";"stack_push_bool";"op_lt";"op_gt";"op_slt";"op_sgt";"op_eq";"op_iszero";"op_and";"op_or";"op_xor";"op_not";"stack_push_word";"op_byte";"op_shl";"op_shr";"op_sar";"op_clz";"extend_memory";"op_keccak";"op_pc";"op_gas";"charge_with_memory";"op_mstore";"op_mstore8";"op_mload";"op_msize";"op_mcopy";"buffer_read";"op_dup";"op_dupn";"lst_push";"log_append";"sk_make";"get_transient_storage";"op_tload";"op_address";"op_origin";"op_caller";"op_callvalue";"op_calldataload";"op_calldatasize";"copy_from_buffer";"op_calldatacopy";"op_codesize";"op_codecopy";"op_gasprice";"op_returndatasize";"op_returndatacopy";"op_basefee";"op_blobhash";"op_blockhash";"op_coinbase";"op_timestamp";"op_number";"op_gaslimit";"op_chainid";"op_prevrandao";"op_slotnum";"op_return";"op_revert";"op_blobbasefee"].
Definition Ygkv:=[(strlit "op_log",[(0,4)]);(strlit "op_push",[(0,32)])].
Definition YesM:=List.fold_left(YbM6 Yii sharp_rows 200)YcP6(YVY YawO).
Definition Fast f:=match YaZ YesM f with Some n=>[(f,n)]|None=>[]end.
Definition fast:=Eval vm_compute in List.flat_map Fast YcP6.
Definition YaPb:=YkZ lean_rate(known(Yeg(YawO++fast))sharp_rows)Yii 200 Ygkv account_rates.
Definition quick_ranges:=Eval vm_compute in List.filter(fun r:rng=>negb(fst r=?32))live_ranges.
Definition quick_price:=Eval vm_compute in match Ynd YaPb lean_rate(fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32]quick_ranges with Some n=>n|None=>0 end.
Print quick_price.
 
Definition YcRA:=Eval vm_compute in match Ynd YaPb lean_rate(fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges with Some n=>n|None=>0 end.
Print YcRA.
Eval vm_compute in List.map snd fast.
Print fast.
Lemma checked: Yg1(Ynd YaPb lean_rate(fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32]quick_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiTd: Yg1(Ynd YaPb lean_rate(fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)YcRA=true.
Proof. vm_compute;reflexivity. Qed.
End Qbs1.

Module QczW.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.

Import Qb0O Qbs1 QCU QaZu Qa0H.
Import Qb0N.
Lemma fast_checked:List.forallb(YadT(YaZ YesM))fast=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma checked_env {F} root(start:state 64 F)m P:
Ykr root start(YaZ m) ->
List.forallb(YadT(YaZ m))P=true ->
List.Forall(Ycg root start)P.
Proof.
intros Env Test;apply List.Forall_forall;intros[f n]I ps p sh D.
pose proof(proj1(List.forallb_forall _ _)Test _ I)as Q;unfold YadT in Q;cbn[fst snd]in Q.
destruct(YaZ m f)as[l|]eqn:L;[|discriminate];apply N.eqb_eq in Q;subst l;exact(Env f ps p sh n D L).
Qed.
Lemma fast_ok {F} root(start:state 64 F):
List.Forall(Ycg root start)YawO -> List.Forall(Ycg root start)fast.
Proof.
intros M;refine(checked_env _ _ _ _ _ fast_checked).
exact(Ycxs root start YvG Yii YQH YaKW sharp_rows 200 YcP6(YVY YawO) (Y0n F) (YacT root start _ M)).
Qed.
Import Qdi QPT.
 
Definition split_on(skip:list N)root(start:state 64 HostMemory.HostMemory)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b)skip /\~YbM s t k /\YAM s t b j /\k<=139+j) \/YbM s t k).
Theorem split_given skip ranges quick_price(checked:Yg1(Ynd YaPb lean_rate(fast++extras)skip ranges)quick_price=true):Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>split_on skip QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ G(YaI _ _ YIk QbMf.done_pairs_hold)));intros input ctxt s0 k(H & Site & Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ycg YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Mem:List.Forall(Ycg YU s)YawO).
{ constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(Qcog.Yc3l _)));vm_compute;reflexivity|].
constructor;[refine(YhB _ _ "u256_divmod" _ _ _(Yfu _ _ _ _(Qabv.Ya7G _)));vm_compute;reflexivity|].
constructor;[refine(YhB _ _ "u256_div" _ _ _(Yfu _ _ _ _(Qabv.YbiX _)));vm_compute;reflexivity|].
constructor;[refine(YhB _ _ "u256_mod" _ _ _(Yfu _ _ _ _(QNT.YbiV _)));vm_compute;reflexivity|].
constructor;[refine(YhB _ _ "u256_mulmod" _ _ _(Yfu _ _ _ _(QNT.YbiW _)));vm_compute;reflexivity|].
constructor;[refine(YhB _ _ "u256_addmod" _ _ _(Yfu _ _ _ _(QNT.YbwG _)));vm_compute;reflexivity|].
constructor;[intros ps p sh D;exact(Yfu _ _ _ _(QaQR.Yacq _ ps p sh D))|].
constructor;[intros ps p sh D;exact(Yfu _ _ _ _(QaQR.zero_bound _ ps p sh D))|constructor]. }
assert(FastOk:List.Forall(Ycg YU s)fast)by exact(fast_ok _ _ Mem).
refine(proj2(YaKL YU s YaPb lean_rate(fast++extras)skip ranges quick_price
(proj2(List.Forall_app _ _ _)(conj FastOk Gm))_(YhP _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold YaPb;apply Yup;[exact(YmZ _ _ _(proj2(List.Forall_app _ _ _)(conj Mem FastOk)))|apply Yot|].
unfold account_rates;apply Yup;[exact(YmZ _ _ _ Gm)|apply Yot|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QczW.

Module QdUe.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(71,71);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(93,93);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match Ynd account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: Yg1(Ynd account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdUe.

Module QdYT.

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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d.



Import QIB.
Import Q3f.


Local Opaque grow Ynd Yeg known YkZ.
Import Qacy.
Lemma leaf_given {F} root(start:state 64 F):
Ycg root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ycg root start)trie_given).
{ constructor;[refine(YhB _ _ "trie_lookup" _ _ _(Yfu _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YaEQ root start trie_given(YVY trie_given)(strlit "ws_account_leaf")
(YacT root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(Ycg root start)extras ->
Yfc lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(YmZ root start extras G) (Yot root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import QdUe QaZu Qa0H.
Import Qbbr.
Theorem quick_given quick_price(checked:Yg1(Ynd account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>YaYI QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ G(YaI _ _ YIk QbMf.done_pairs_hold)));intros input ctxt s0 k(H & Site & Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ycg YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YaKL YU s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price
Gm _(YhP _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Yup;[exact(YmZ _ _ _ Gm)|apply Yot|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdYT.

Module QVi.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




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
Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qdu Qhn Qfm QbS Qcc.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qk5 QaK.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE QbQ Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 Qaj QuX QQ Qai Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import panSem.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC Qaj QQ.
Import Qij.
Import QaK Qdu Qa1 Qca QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Open Scope N_scope.
Import QII QnK.
Import QhR Qga QgS Qbh Qgx QGk QE1 QGx QrO Qa3 QN3 Qlk Q8b QE2 QC8 Qv7.
Import QamD QaZs Qbbq Qbs0 QaMy Qbfm Qbvm QbMc QbMd QbMe.
Import Qam6.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YlS 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YD in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YdYp x ev credit Act Pot)as Low.
split;[apply(Yrs x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybh,Yj in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Ye1 d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds YuI)).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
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
Example round_closed:forallb(Yxh(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart YU=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YlS 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YU h ->evaluate(YU,h)=(None,t) ->pairs_ok YU h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YlS 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ stopped_rounds All))).
intros input ctxt s0 r((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(YFV start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=Yi)by exact(Yny start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(Yw1(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YU h Yqe e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Yny h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YcLW f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->pairs_funded YU s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YaAr 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YWp 3 _ _ _ _ At)(YYp 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YWp 3 _ _ _ _ He))as V.
exact V.
Qed.
End QVi.

Module QaSR.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import Qdey QaRw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.

 
Definition YaYw(n:N):N:=match n with 0=>57|_=>YaEd n end.
Definition Y9h:N:=120.
Definition three_cells(w:world) (node node':word 64):Prop:=ordinaryDomain node /\ordinaryDomain(node+n2w 40)%w /\ordinaryDomain(node+n2w 48)%w /\
YgV w node=n2w 2 /\YgV w(node+n2w 40)%w=n2w 0 /\YgV w(node+n2w 48)%w=node'.
Section Walk.
Variable F:Type.
Lemma YknC n:n<>0 ->YaYw n=YaEd n.
Proof. destruct n;[intro H;contradiction H;reflexivity|reflexivity]. Qed.
Theorem YknO:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YaYw(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)YaCr eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.

destruct(N.eq_dec(w2n n)0)as[Z|Nz].
2:{ rewrite(YknC _ Nz)in *;apply YcXP;intros;[apply Hx|apply Hr;[|exact I]];unfold YanV,Ybuz,YaIv,YaEd in *;lia. }
replace n with(n2w 0:word 64)in * by(rewrite <-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in *;change(YaYw 0)with 57 in *.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with |- goes _ _(While _ _) ?l _ ?c _ _ _ _=>
apply(YfE(fun e _ k=>e=l /\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal(n2w 0) (n2w _)then _ else _)<>_ |- _=>apply H;reflexivity end.
Qed.
Lemma Ygok:Ylk(fun _=>false) (Yh guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma memeq_reads s t r:code s=Yi ->evaluate(Yh guestFn_memeq,s)=(r,t) ->memory t=memory s /\globals t=@globals 64 F s.
Proof.
intros C E;split.
- exact(YBX(fun u:state 64 F=>memory u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ Ygok s t r C E).
- exact(YBX(fun u:state 64 F=>globals u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ Ygok s t r C E).
Qed.
Definition YeVf:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>(forall k,k<=YaYw(w2n n) ->kx k) /\forall v k,k<=YaYw(w2n n) ->kr v w k|_=>False end.
Theorem quiet_ok:@spec_ok F(strlit "memeq")YeVf.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
assert(B:body=Yh guestFn_memeq)by(rewrite YaCr in D;injection D as _ <- _;reflexivity).
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as[Hx Hr].
pose proof(YknO ps body sh D s w _(fun j=>j<=YaYw(w2n n)) (fun _ _ j=>j<=YaYw(w2n n))M W L Sh(conj(fun j Q=>Q) (fun _ _ j Q _=>Q))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx _ Q).
destruct Q as(w' & _ & Q);exists w;split;[|exact(Hr _ _ Q)].
subst body;destruct(memeq_reads s t _(proj1 M)E)as[E1 E2];destruct W as[W1 W2];split;[rewrite E1;exact W1|intro x;rewrite E2;apply W2].
Qed.
Definition node_table:specs:=[(strlit "memeq",YeVf);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact quiet_ok|apply specs_cons;[exact(mpt_fail_ok F)|apply specs_nil]]. Qed.
Lemma Ykob n:YaYw n<=YaEd n.
Proof. unfold YaYw,YaEd;destruct n;lia. Qed.
 
Lemma Ylxz pos node nibs n w:w2n pos<=w2n n ->
goes node_table 40 YAY(walking pos node nibs n)w 0(fun k=>k<=walk_round(w2n n)) (fun _ _ k=>k<=walk_round(w2n n))
(fun l _ k=>k<=walk_round(w2n n) /\ordinaryDomain node /\exists pos' node',l=walking pos' node' nibs n /\w2n pos'<=w2n n /\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos /\k<=Y9h /\three_cells w node node')) (fun _ _ k=>k<=walk_round(w2n n)).
Proof.
intro Le;unfold YAY,walking;cbn[snd YcEi Yh guestFn_trie_walk panLang.body];open_step;unfold node_table,YeVf;look.
all:unfold after,walk_round in *;tests.
all:try match goal with K:_<=YaYw(w2n ?x) |- _=>
assert(w2n x<=w2n n)by(first[match goal with Q:x=(_-_)%w |- _=>rewrite Q,sub_value by exact Le;lia end
|match goal with Q:w2n x<=w2n(_-_)%w |- _=>rewrite sub_value in Q by exact Le;lia end]);
idtac end.
all:try match goal with K:_<=YaYw ?x |- _=>pose proof(Ykob x);unfold YaEd in * end.
all:try lia.
all:repeat match goal with H:context[(?a+n2w 0)%w] |- _=>rewrite(proj1 WORD_ADD_0)in H end;try assumption.
- match goal with Q:w2n ?x<=w2n(_-_)%w |- _=>rewrite sub_value in Q by exact Le end;pose proof(Ymv n).
eexists _,_;split;[reflexivity|];rewrite sum_value by lia;split;[lia|].
destruct(N.eq_dec(w2n(YgV w(node+n2w 40)%w))0)as[Zl|Nz].
+ right;assert(Zw:YgV w(node+n2w 40)%w=n2w 0)by(rewrite <-Zl;symmetry;apply n2w_w2n).
split;[rewrite Zw;apply WORD_ADD_0|split;[rewrite Zl in *;cbn[YaYw]in *;unfold Y9h;lia|unfold three_cells;repeat split;assumption]].
+ left;lia.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n)by(intro Q;match goal with H:pos<>n |- _=>apply H end;rewrite <-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(Ymv n);rewrite YaL5 by lia;split;[lia|left;lia].
Qed.
Lemma YhhD(s t:state 64 F)w pos node nibs n r k:mapped s ->YLW s w ->env_is s(walking pos node nibs n) ->w2n pos<=w2n n ->
evaluate(YAY,s)=(r,t) ->r<>Some TimeOut ->source_work YI YAY s=Some k ->
k<=walk_round(w2n n) /\(r=None ->ordinaryDomain node /\exists pos' node',env_is t(walking pos' node' nibs n) /\w2n pos'<=w2n n /\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos /\k<=Y9h /\three_cells w node node')).
Proof.
intros M W0 E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok YAY s _ _ 0 _ _ _ _ M E W0(Ylxz pos node nibs n w Le)r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try contradiction;try(split;[exact Out|discriminate]);
[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & El & _ & Q & D & p' & n' & -> & B)];
try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QaSR.

Module QaRx.
Import Base.
Import panLang.
Import panSem.
Import Qbbx QfX QaH.
Import List.
Import ListNotations.
Open Scope N_scope.
 
Section Walk.
Context {F X:Type} (charge:prog 64->N) (p:prog 64) (frame:X->state 64 F) (good marked:X->Prop)
(terminal edge:N) (progress:X->N).
Local Definition YaTj x fuel := set_clock fuel(frame x).
Variable advance : forall x fuel r t k,good x ->
evaluate(p,YaTj x fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p(YaTj x fuel)=Some k ->
k+progress x<=terminal \/ exists y fuel' h,good y /\ fuel'<fuel /\
evaluate(p,YaTj y fuel')=(r,t) /\ source_work charge p(YaTj y fuel')=Some h /\
(k+progress x<=h+progress y \/ marked x /\ k+progress x<=edge+h+progress y).
Theorem marked_walk fuel x r t k : good x ->
evaluate(p,YaTj x fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p(YaTj x fuel)=Some k ->
exists path:list X,List.NoDup path /\ (forall y,List.In y path ->marked y) /\ k+progress x<=terminal+edge*N.of_nat(List.length path).
Proof.
intros small run ok work.
assert(trace:forall f x h,good x -> evaluate(p,YaTj x f)=(r,t) ->
source_work charge p(YaTj x f)=Some h -> exists path:list X,List.NoDup path /\
(forall y,List.In y path -> marked y /\ exists n,n<=f /\ evaluate(p,YaTj y n)=(r,t)) /\
h+progress x<=terminal+edge*N.of_nat(List.length path)).
{ clear x k small run work;induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E ok W)as[stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path & unique & seen & cost).
destruct spent as[free|[mark paid]].
+ exists path;split;[exact unique|split;[|lia]].
intros a prev;destruct(seen a prev)as[m(n & nf & visit)];split;[exact m|exists n;split;[lia|exact visit]].
+ exists(x::path);split.
* constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n & nf & again)].
apply ok. eapply(YbWf p(YaTj x f)n r t);[cbn;lia|exact E|exact again].
* split.
-- intros a[<-|prev];[split;[exact mark|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[m(n & nf & visit)];split;[exact m|exists n;split;[lia|exact visit]].
-- cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel x k small run work)as(path & unique & seen & cost).
exists path;split;[exact unique|split;[intros y Y;exact(proj1(seen y Y))|exact cost]].
Qed.
End Walk.
 
Lemma YlxE {A0 B0:Type} (f1 f2 f3:A0->B0) (path:list A0) (all:list B0):List.NoDup path ->
(forall x y,List.In x path ->List.In y path ->f1 x=f1 y ->x=y) ->
(forall x y,List.In x path ->List.In y path ->f2 x=f2 y ->x=y) ->
(forall x y,List.In x path ->List.In y path ->f3 x=f3 y ->x=y) ->
(forall x y,List.In x path ->List.In y path ->f1 x<>f2 y /\ f1 x<>f3 y /\ f2 x<>f3 y) ->
(forall x,List.In x path ->List.In(f1 x)all /\ List.In(f2 x)all /\ List.In(f3 x)all) ->
3*N.of_nat(List.length path)<=N.of_nat(List.length all).
Proof.
intros U I1 I2 I3 D A.
assert(One:forall f:A0->B0,(forall x y,List.In x path ->List.In y path ->f x=f y ->x=y) ->List.NoDup(List.map f path)).
{ intros f I;clear -U I;induction path as[|x r IH];[constructor|cbn[List.map];inversion U as[|? ? N R];subst;constructor].
- intro Q;apply List.in_map_iff in Q as(y & E & Y);apply N;rewrite <-(I y x(or_intror Y) (or_introl eq_refl)E);exact Y.
- apply IH;[exact R|intros a b Ia Ib;apply I;right;assumption]. }
assert(Two:List.NoDup(List.app(List.map f1 path) (List.app(List.map f2 path) (List.map f3 path)))).
{ apply List.NoDup_app;[exact(One f1 I1)|apply List.NoDup_app;[exact(One f2 I2)|exact(One f3 I3)|]|].
- intros y Y Z;apply List.in_map_iff in Y as(a & <- & Ia);apply List.in_map_iff in Z as(b & E & Ib);exact(proj2(proj2(D a b Ia Ib)) (eq_sym E)).
- intros y Y Z;apply List.in_map_iff in Y as(a & <- & Ia);apply List.in_app_iff in Z as[Z|Z];apply List.in_map_iff in Z as(b & E & Ib).
+ exact(proj1(D a b Ia Ib) (eq_sym E)).
+ exact(proj1(proj2(D a b Ia Ib)) (eq_sym E)). }
assert(Inc:List.incl(List.app(List.map f1 path) (List.app(List.map f2 path) (List.map f3 path)))all).
{ intros y Y;rewrite !List.in_app_iff in Y;destruct Y as[Y|[Y|Y]];apply List.in_map_iff in Y as(a & <- & Ia);apply(A a Ia). }
pose proof(List.NoDup_incl_length Two Inc)as Le;rewrite !List.length_app,!List.length_map in Le;lia.
Qed.
End QaRx.

Module Qaux.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.

Import QaQe QaRw.
Section Walk.
Variable F:Type.
 
Definition placed(s:state 64 F)pos node:=YMR YT5 YPW(ValWord pos) (ValWord node)s.
Lemma placed_env s pos node nibs n:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is(placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,YMR in *;cbn[set_var set_locals locals]in U;rewrite !FLOOKUP_UPDATE in U.
cbn[assoc]in A;change YT5 with(strlit "node")in U;change YPW with(strlit "pos")in U.
destruct(YfA x(strlit "pos"))as[->|P];[destruct(decide _)as[Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(YfA x(strlit "node"))as[->|N0];[destruct(decide _);congruence|].
destruct(decide _)as[Q|_];[congruence|];destruct(decide _)as[Q|_];[congruence|].
exact(E x v u A U).
Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. congruence. Qed.
Section Loop.
Variable s:state 64 F.
Variables(nibs:panSem.v 64) (n:word 64).
Definition W0:world:={|wm:=memory s;wg:=FLOOKUP(globals s)|}.
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While Y0w YAY).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work YI loop(set_clock f(placed s pos node))=Some k ->
k<=8+P \/ordinaryDomain node /\exists pos' node' f' h,w2n pos'<=L /\f'<f /\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\
source_work YI loop(set_clock f' (placed s pos' node'))=Some h /\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos /\k<=Y9h+4+h /\three_cells W0 node node').
Proof.
intros Le Run Nt W;set(st:=set_clock f(placed s pos node))in *.
change(YI loop)with 4 in *.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YI loop)with 4 in W.
destruct(eval st Y0w)as[[[v]|xs|nm xs]|];try solve[left;injection W as <-;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,Run;[left;injection W as <-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as <-;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W;destruct(evaluate(YAY,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as <- _;contradiction).
destruct(YaQ YI YAY(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(placed_env s pos node nibs n E).
destruct(YhhD F _ _ W0 pos node nibs n res j M' (YNF F s)E' Le B nt J)as[Cap Next].
rewrite <-Ybn,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(Yc3V YbAV YAY eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D & pos' & node' & Eu & Le' & Pay).
cbn[YmW]in W;destruct(YaQ YI loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YcVn YPW YAY eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as -> by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YPW(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yal Y0w u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite Ybn in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YT5)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YbuH;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as -> by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YT5(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold placed;rewrite <-Ybuk;apply Ybms;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(Ydel x(dec_clock st)u N0 P0 B).
unfold st,placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite <-U;exact Run|split;[rewrite <-U;exact A|]]]].
destruct Pay as[Pay|(-> & Pay & T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition walk_cell i:=Ybg7(i/(L+1)).
Definition walk_place i:word 64:=n2w(i mod(L+1)).
Lemma place_small i:w2n(walk_place i)=i mod(L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(Ymv n)as B;unfold wrap in B;pose proof(N.mod_lt i(L+1)ltac:(lia));change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma placed_index(p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<YAg*(L+1) /\walk_cell i=a /\walk_place i=p.
Proof.
intros D Le;destruct(Ycsd a D)as(c & Small & ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c)by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p)mod(L+1)=w2n p)by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize YAg L Small Le;intros m l S B;nia.
Qed.

 
Definition Ydws:list(word 64*word 64):=List.map(fun i=>(walk_cell i,walk_place i)) (List.map N.of_nat(List.seq 0(N.to_nat(YAg*(L+1))))).
Lemma Yj5J:N.of_nat(List.length Ydws)=YAg*(L+1).
Proof. unfold Ydws;rewrite !List.length_map,List.length_seq;apply N2Nat.id. Qed.
Lemma pair_in a p:ordinaryDomain a ->w2n p<=L ->List.In(a,p)Ydws.
Proof.
intros D Le;destruct(placed_index p a D Le)as(i & Small & <- & <-);unfold Ydws;apply List.in_map_iff;exists i;split;[reflexivity|].
apply List.in_map_iff;exists(N.to_nat i);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Definition stays(x:word 64*word 64):Prop:=w2n(snd x)<=L /\exists node',three_cells W0(fst x)node' /\ordinaryDomain node'.
Lemma YfRN a:ordinaryDomain a ->2<w2n a.
Proof. intro D;pose proof(YBS a D)as[A _];refine(N.lt_le_trans _ _ _ _ A);vm_compute;reflexivity. Qed.
Lemma Yg6G(a b c:word 64):(a+c)%w=(b+c)%w ->a=b.
Proof. intro Eq0;pose proof(f_equal(fun x=>(x-c)%w)Eq0)as Q;cbv beta in Q;rewrite !WORD_ADD_SUB in Q;exact Q. Qed.
Lemma YlkC path:List.NoDup path ->(forall x,List.In x path ->stays x) ->3*N.of_nat(List.length path)<=YAg*(L+1).
Proof.
intros U St;rewrite <-Yj5J.
apply(YlxE(fun x=>x) (fun x=>((fst x+n2w 40)%w,snd x)) (fun x=>((fst x+n2w 48)%w,snd x)));[exact U|..].
- intros x y _ _ Eq0;exact Eq0.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply Yg6G in Ea;congruence.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply Yg6G in Ea;congruence.
- intros x y X Y;destruct(St x X)as[_(x' & (_ & _ & _ & X1 & X2 & X3) & Dx)],(St y Y)as[_(y' & (_ & _ & _ & Y1 & Y2 & Y3) & Dy)].
pose proof(YfRN _ Dx)as Gx;pose proof(YfRN _ Dy)as Gy.
repeat split;intro Eq0;assert(Ea:=f_equal fst Eq0);cbn[fst]in Ea.
+ rewrite Ea,Y2 in X1;apply(f_equal(@w2n 64))in X1;discriminate X1.
+ rewrite Ea,Y3 in X1;subst y';change(w2n(n2w 2:word 64))with 2 in Gy;lia.
+ rewrite Ea,Y3 in X2;subst y';change(w2n(n2w 0:word 64))with 0 in Gy;lia.
- intros[a p]X;destruct(St _ X)as[Lp(x' & (D1 & D2 & D3 & _) & _)];cbn[fst snd]in *;repeat split;apply pair_in;assumption.
Qed.
Definition loop_total:N:=2*(8+P)+1000*L+(Y9h+4)*(YAg*(L+1)/3).
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work YI loop(set_clock f(placed s pos node))=Some k ->k<=loop_total.
Proof.
intros Le Run Nt W.
destruct(marked_walk YI loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L)stays
(2*(8+P)+1000*L) (Y9h+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path & Un & St & Cost);[|exact Le|exact Run|exact Nt|exact W|].
- clear -M E;intros[nd ps]g o v h Fits Run Nt W;unfold QaRx.YaTj in *;cbn[fst snd]in *.
destruct(loop_step ps nd g o v h Fits Run Nt W)as[B|(D0 & pos' & node' & g' & h' & Le' & Lt & Run' & W' & Pay)];[left;lia|].
destruct Pay as[Pay|(-> & Pay & T)].
+ right;exists(node',pos'),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|left;lia]]]].
+ destruct(classic(ordinaryDomain node'))as[D'|Out].
* right;exists(node',ps),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|right;split;[split;[exact Fits|exists node';split;assumption]|lia]]]]].
* left;destruct(loop_step ps node' g' o v h' Le' Run' Nt W')as[B|(D2 & _)];[unfold walk_round,Y9h in *;lia|].
exfalso;apply Out;exact D2.
- pose proof(YlkC path Un St)as Third;cbn[snd]in Cost;unfold loop_total.
assert(N.of_nat(List.length path)<=YAg*(L+1)/3)by(apply N.div_le_lower_bound;lia).
assert((Y9h+4)*N.of_nat(List.length path)<=(Y9h+4)*(YAg*(L+1)/3))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
 
Definition walk_total(L:N):N:=20+(2*(8+walk_round L)+1000*L+(Y9h+4)*(YAg*(L+1)/3)).
Theorem trie_walk_work(s:state 64 F)nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->Ya s(strlit "nlen")n ->w2n n<=L ->
Qdx.YbV s(Yh guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YPW One(panLang.Const(n2w 0))
(Seq(While Y0w YAY) (panLang.Return Ybg0)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(Y9h+4)*(YAg*(w2n n+1)/3)).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(Y9h+4)*(YAg*(L+1)/3)).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.div_le_mono;[discriminate|apply N.mul_le_mono_l,N.add_le_mono_r;exact Le]. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize(2*(8+walk_round L)+1000*L+(Y9h+4)*(YAg*(L+1)/3));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps Ybg0))).
eapply Yqr;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply YaA5;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YPW(ValWord(n2w 0))s)in *.
assert(Env:env_is st[(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(YfA x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];congruence|].
destruct(YfA x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP(locals st)YT5)as[[[node]|fs|nm fs]|]eqn:NN.
2-4:assert(off:Yal Y0w st=false)by(apply YbuH;unfold Ya;intros w Hw;rewrite NN in Hw;discriminate Hw);
rewrite Ybn in J;cbn[work_layer]in J;rewrite off in J;change(Some(4+0)=Some j)in J;apply some_eq in J;subst j;unfold total;clear;generalize(walk_round(w2n n)) (1000*w2n n) ((Y9h+4)*(YAg*(w2n n+1)/3));intros a b c;lia.
assert(Init:st=set_clock(clock st) (placed st(n2w 0)node)).
{ unfold placed;rewrite <-Ybuk;apply Ybms;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env(n2w 0)node(clock st)res mid j ltac:(apply N.le_0_l)run nt J).
Qed.
 
Definition walk_spec:spec:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>walk_total(w2n n)|_=>0 end) (fun _ _=>True).
Lemma walk_decl:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F(strlit "trie_walk")walk_spec.
Proof.
apply Yb6W.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as <- <- <-.
destruct vs as[|a[|b[|c[|? ?]]]];try discriminate Sh;cbn[List.map snd]in Sh.
destruct c as[[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s(entry_env[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n(w2n n)M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold Ya;rewrite Ls;apply list_env;reflexivity.
Qed.
 
Definition YaXk:N:=7000.
Definition YdHw:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32 /\(forall k,k<=YaXk ->kx k) /\forall v w' k,k<=YaXk ->kr v w' k|_=>False end.
Definition splitting(b0:N) (a n c:word 64) (l:env) (_:world) (k:N):Prop:=exists i,
l=[(strlit "i",ValWord i);(strlit "key",ValWord a);(strlit "n",ValWord n);(strlit "out",ValWord c)] /\w2n i<=w2n n /\k<=b0+200*w2n i.
Lemma nib_ok:@spec_ok F(strlit "key_to_nibbles")YdHw.
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
apply(body_ok F[]60 _ _ _ _ _(specs_nil)D eq_refl);intros vs w kx kr Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try discriminate Sh;try contradiction;destruct a as[[a]|?|? ?];try discriminate Sh;destruct c as[[c]|?|? ?];try discriminate Sh;destruct H as(Le & Hx & Hr).
unfold guestFn_key_to_nibbles;open_step;walk;try solve[apply Hx;unfold after,YaXk;lia].
apply(YfE(splitting 60 a n c)).
{ exists(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;unfold after;split;[apply N.le_0_l|lia]. }
intros l u k(i & -> & Li & Lk);reduce;walk;unfold after in *;tests;try solve[apply Hx;unfold YaXk;lia].
all:try(apply(YfE(splitting 80 a n c));[eexists;split;[reflexivity|split;[exact Li|unfold after;lia]]|]).
all:try match goal with |- goes _ _ _ _ _ _ _ _ _ _=>intros l' u' k' (i' & -> & Li' & Lk');reduce;walk;unfold after in *;tests;try solve[apply Hx;unfold YaXk;lia|apply Hr;unfold YaXk;lia]end.
all:try(intros l' u' k' (i' & -> & Li' & Lk');reduce;walk;unfold after in *;tests;try solve[apply Hx;unfold YaXk;lia|apply Hr;unfold YaXk;lia]).
all:pose proof(Ymv n).
- assert(S4:w2n(i+n2w 4)%w=w2n i+4)by(apply YaL5;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S4 in *;split;lia].
- assert(S1:w2n(i'+n2w 1)%w=w2n i'+1)by(apply YaL5;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S1;split;lia].
Qed.
Definition lookup_table:specs:=[(strlit "key_to_nibbles",YdHw);(strlit "trie_walk",walk_spec)].
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=Eval vm_compute in walk64+7100.
Theorem trie_lookup_work:@Ycm F YI(Yh guestFn_trie_lookup)trie_lookup_price.
Proof.
refine(Yta F lookup_table 30 _[strlit "root";strlit "key_hash32"]_ _ _).
{ apply specs_cons;[exact nib_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,YdHw,walk_spec;open_step;walk.
all:unfold after in *.
all:try match goal with H:_<=walk_total(w2n(n2w 64)) |- _=>rewrite(Y1m 64 ltac:(reflexivity))in H;change(walk_total 64)with walk64 in H end.
all:unfold trie_lookup_price,walk64,YaXk in *;first[lia|vm_compute;discriminate].
Qed.
End Walk.


Eval vm_compute in(walk_total 64,trie_lookup_price).
End Qaux.

Module QaAX.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.

Import QaQe QaRw.

Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
 
Definition YaMx:N:=(2952790016-2701131776)/56.
Definition Yhm9(m:YxR)kinds live:Prop:=holds(Yli kinds live)m /\
(forall n,live n ->w2n n+Yde(kinds n)<=w2n Yy) /\
(forall a b,live a ->live b ->a<>b ->w2n a+Yde(kinds a)<=w2n b \/w2n b+Yde(kinds b)<=w2n a).
Lemma YlUf:ordinaryDomain(n2w 0) ->False.
Proof. intro D;pose proof(proj1(YBS _ D))as A;vm_compute in A;apply A;reflexivity. Qed.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(Qaux.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(Qaux.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(Yli kinds live)(memory s).
Hypothesis Key:Yx4 s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+Yde(kinds x)<=w2n Yy.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+Yde(kinds a)<=w2n b \/w2n b+Yde(kinds b)<=w2n a.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While Y0w YAY).
Lemma YiWH pos node f r t k:w2n pos<=L ->Ygq live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work YI loop(set_clock f(placed s pos node))=Some k ->
k<=8+P \/ordinaryDomain node /\exists pos' node' f' h,w2n pos'<=L /\Ygq live node' /\f'<f /\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\
source_work YI loop(set_clock f' (placed s pos' node'))=Some h /\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos /\k<=Y9h+4+h /\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in *.
change(YI loop)with 4 in *.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YI loop)with 4 in W.
destruct(eval st Y0w)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as <-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as <-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YAY,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as <- _;contradiction).
destruct(YaQ YI YAY(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(Qaux.placed_env F s pos node nibs n E).
destruct(YhhD F _ _ W0 pos node nibs n res j M' (YNF F s)E' Le B nt J)as[Cap Next].
rewrite <-Ybn,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(Yc3V YbAV YAY eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D & pos' & node' & Eu & Le' & Pay).
cbn[YmW]in W;destruct(YaQ YI loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YcVn YPW YAY eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,Qaux.placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as -> by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YPW(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yal Y0w u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite Ybn in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YT5)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YbuH;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as -> by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YT5(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold Qaux.placed;rewrite <-Ybuk;apply Ybms;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(Ydel x(dec_clock st)u N0 P0 B).
unfold st,Qaux.placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:Ygq live node').
{ assert(Cu:Ya1i(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,Qaux.placed,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;
[exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgsT(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x & y & Nx & Lx & _).
unfold Ya in Nx;change(strlit "node")with YT5 in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite <-U;exact Run|split;[rewrite <-U;exact A|]]]]].
destruct Pay as[Pay|(-> & Pay & T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition still(x:word 64*word 64):Prop:=w2n(snd x)<=L /\ordinaryDomain(fst x) /\live(fst x) /\kinds(fst x)=extension_block.
Definition YbQj(x:word 64*word 64):N:=(w2n(fst x)-2701131776)/56*(L+1)+w2n(snd x).
Lemma Yh46 x:still x ->YbQj x<YaMx*(L+1).
Proof.
destruct x as[a p];intros(Lp & D & Lv & K);unfold YbQj;cbn[fst snd]in *.
pose proof(proj1(YBS _ D))as Low;pose proof(Below a Lv)as High;rewrite K in High;cbn[Yde]in High.
change(2701131776<=w2n a)in Low;change(w2n a+56<=2952790016)in High.
assert(Q:(w2n a-2701131776)/56+1<=YaMx).
{ unfold YaMx;replace((w2n a-2701131776)/56+1)with((w2n a-2701131776+1*56)/56)by(rewrite N.div_add by discriminate;reflexivity);apply N.div_le_mono;[discriminate|lia]. }
clear -Lp Q;revert Lp Q;generalize((w2n a-2701131776)/56)YaMx L(w2n p);intros u v l q;nia.
Qed.
Lemma YfXq x y:x+56<=y ->x/56<y/56.
Proof. intro H;apply N.lt_le_trans with((x+1*56)/56);[rewrite N.div_add by discriminate;lia|apply N.div_le_mono;[discriminate|lia]]. Qed.
Lemma Yh5c x y:still x ->still y ->YbQj x=YbQj y ->x=y.
Proof.
destruct x as[a p],y as[b q];intros(Lp & D & Lv & K) (Lq & D' & Lv' & K')Eq;unfold YbQj in Eq;cbn[fst snd]in *.
pose proof(proj1(YBS _ D))as Low;pose proof(proj1(YBS _ D'))as Low';change(2701131776<=w2n a)in Low;change(2701131776<=w2n b)in Low'.
assert(Both:(w2n a-2701131776)/56=(w2n b-2701131776)/56 /\w2n p=w2n q).
{ clear -Lp Lq Eq;revert Lp Lq Eq;generalize((w2n a-2701131776)/56) ((w2n b-2701131776)/56)L(w2n p) (w2n q);intros u v l x y;intros;assert(u=v)by nia;subst;lia. }
destruct Both as[Qa Qp];assert(p=q)as -> by(rewrite <-(n2w_w2n p),<-(n2w_w2n q),Qp;reflexivity).
destruct(classic(a=b))as[->|N0];[reflexivity|exfalso].
destruct(Apart a b Lv Lv' N0)as[H|H];rewrite ?K,?K' in H;cbn[Yde]in H.
- pose proof(YfXq(w2n a-2701131776) (w2n b-2701131776)ltac:(lia));lia.
- pose proof(YfXq(w2n b-2701131776) (w2n a-2701131776)ltac:(lia));lia.
Qed.
Lemma Ylk4 path:List.NoDup path ->(forall x,List.In x path ->still x) ->N.of_nat(List.length path)<=YaMx*(L+1).
Proof.
intros U St;set(all:=List.map N.of_nat(List.seq 0(N.to_nat(YaMx*(L+1))))).
assert(Len:List.length all=N.to_nat(YaMx*(L+1)))by(unfold all;rewrite List.length_map,List.length_seq;reflexivity).
assert(Nd:List.NoDup(List.map YbQj path)).
{ clear Len all;induction U as[|x l Out U IH];[constructor|cbn[List.map];constructor].
- intro I;apply List.in_map_iff in I as(y & Eq & Iy);apply Out;rewrite <-(Yh5c y x(St y(or_intror Iy)) (St x(or_introl eq_refl))Eq);exact Iy.
- apply IH;intros y I;apply St;right;exact I. }
pose proof(List.NoDup_incl_length Nd(l':=all))as Le;rewrite List.length_map,Len in Le.
assert(Inc:List.incl(List.map YbQj path)all).
{ intros c I;apply List.in_map_iff in I as(x & <- & Ix);pose proof(Yh46 x(St x Ix))as B.
apply List.in_map_iff;exists(N.to_nat(YbQj x));split;[apply N2Nat.id|apply List.in_seq;lia]. }
specialize(Le Inc);lia.
Qed.
Definition Yf32:N:=2*(8+P)+1000*L+(Y9h+4)*(YaMx*(L+1)).
Theorem YiWG pos node f r t k:w2n pos<=L ->Ygq live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work YI loop(set_clock f(placed s pos node))=Some k ->k<=Yf32.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YI loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L /\Ygq live(fst x))still
(2*(8+P)+1000*L) (Y9h+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path & Un & St & Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold QaRx.YaTj in *;cbn[fst snd]in *.
destruct(YiWH ps nd g o v h Fits Lv Run Nt W)as[B|(D0 & pos' & node' & g' & h' & Le' & Lv' & Lt & Run' & W' & Pay)];[left;lia|].
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
destruct Pay as[Pay|(-> & Pay & T)];[left;lia|right;split;[|lia]].
split;[exact Fits|cbn[fst];split;[exact D0|]].
destruct T as(_ & _ & _ & Tag & _);destruct Lv as[->|Lv];[exfalso;exact(YlUf D0)|split;[exact Lv|]].
destruct(Graph nd Lv)as(Tg & _);unfold YgV,Qaux.W0 in Tag;cbn[wm]in Tag.
assert(Same:YnA(kinds nd)=n2w 2)by(rewrite <-Tg;exact Tag);destruct(kinds nd);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)].
- pose proof(Ylk4 path Un St)as Third;cbn[snd]in Cost;unfold Yf32.
assert((Y9h+4)*N.of_nat(List.length path)<=(Y9h+4)*(YaMx*(L+1)))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
Definition Yewr(L:N):N:=20+(2*(8+walk_round L)+1000*L+(Y9h+4)*(YaMx*(L+1))).
Theorem YiWI(s:state 64 F)nb n L kinds live root:Yhm9(memory s)kinds live ->Ygq live root ->Ya s(strlit "node")root ->Yx4 s nb(w2n n) ->
mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->
Qdx.YbV s(Yh guestFn_trie_walk) (Yewr L).
Proof.
intros(Graph & Below & Apart)Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YPW One(panLang.Const(n2w 0))
(Seq(While Y0w YAY) (panLang.Return Ybg0)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(Y9h+4)*(YaMx*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(Y9h+4)*(YaMx*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold Yewr;revert Mono;generalize(2*(8+walk_round L)+1000*L+(Y9h+4)*(YaMx*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps Ybg0))).
eapply Yqr;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply YaA5;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YPW(ValWord(n2w 0))s)in *.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(YfA x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(YfA x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YT5=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold Qaux.placed;rewrite <-Ybuk;apply Ybms;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(YiWG st nb n kinds live M Env Fx Graph Key Below Apart(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition Yf31:N:=Eval vm_compute in Yewr 64.
Print Yf31.
End QaAX.

Module QaMz.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.

Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Definition YeHq:N:=Eval vm_compute in Qaux.trie_lookup_price.
Definition YdDo:specs:=[(strlit "heap_mark",Ygt 100);(strlit "alloc",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "keccak256",priced YaEc Ybfs);(strlit "trie_lookup",Ygt YeHq)].
Lemma YjrO F:@specs_ok F YdDo.
Proof.
unfold YdDo;apply specs_cons;[apply YawN|apply specs_cons;[apply Y2G|apply specs_cons;[apply Yas7|]]].
apply specs_cons;[apply Ycqu|].
apply specs_cons;[eapply(YyI F _ _ _ _ _);[look_up|exact(Qaux.trie_lookup_work F)]|].
apply specs_nil.
Qed.
Definition hash_steps:N:=Eval vm_compute in YRb 20.
Lemma Yf5M:YRb(w2n(n2w 20:word 64))=hash_steps.
Proof. vm_compute;reflexivity. Qed.
Definition leaf_steps:N:=Eval vm_compute in YeHq+hash_steps+2000.
Local Opaque YRb.
Theorem YbJf F:@Ycm F YI(Yh guestFn_ws_account_leaf)leaf_steps.
Proof.
refine(Yta F YdDo 30 _[strlit "addr"]_(YjrO F)_).
intros vs w L;destruct vs as[|a[|? ?]];try discriminate L;clear L.
unfold guestFn_ws_account_leaf,YdDo;open_step;walk.
all:unfold after in *;cbn[YaEc]in *.
all:try match goal with H:_<=YRb _ |- _=>rewrite Yf5M in H end.
all:unfold leaf_steps,hash_steps,YeHq in *;lia.
Qed.
Print leaf_steps.
Print Assumptions YbJf.
End QaMz.

Module QaeX.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Import QaQe QaRw.
Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
Import alist finite_map.
Import QaAX QAL QGV QBd QcE QbY Qad QaC Qam Qcs QaxM Qbc Q3z Qff Qee.

Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Section Rules.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@Qdx.YbV F).
Lemma flat_seq s p q a b:work s p a ->(forall u,evaluate(p,s)=(None,u) ->work u q b) ->work s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(Ps _ _ _ L Nt J);injection W as <-;change(1+j<=1+(a+b));lia.
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J).
pose proof(Q u eq_refl _ _ _ E Nt Hw).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma flat_bind s key sh f args q a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
work(set_var key v(set_locals(locals s)z))q b) ->
work s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as <-;lazymatch goal with |-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as <-;lazymatch goal with |-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as <- <-;
pose proof(Q _ _ _ _ _ En B o2 y h Qe good Hw)as X2 end.
injection W as <-;lazymatch goal with |-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma flat_call s kind f args a:kind=None \/kind=Some(None,None) ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->
work s(panLang.Call kind f args) (YI(panLang.Call kind f args)+a).
Proof.
intros Kd P r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ B Good J)as X.
destruct Kd as[->| ->];destruct o as[res|];try destruct res;cbn beta iota in W;injection W as <-;
lazymatch goal with |-?m+(_+0)<=_=>change(m+(j+0)<=m+a)end;lia.
Qed.
 
Lemma Ye9v f(Sp:spec)s args body ls rt n:@Qi2.spec_ok F f Sp ->mapped s ->QJ.entry_call s f args body ls rt ->
(forall vs w,extra.OPT_MMAP(eval s)args=Some vs ->Sp vs w(fun k=>k<=n) (fun _ _ k=>k<=n)) ->work(set_locals ls(dec_clock s))body n.
Proof.
intros Ok M(vs & Args & L & _)Pre r t k E Nt W.
rewrite(proj1 M)in L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool eqn:Q in L;[|discriminate L];injection L as <- <- <-.
apply andb_true_iff in Q as[_ Q];apply bool_decide_spec in Q.
assert(Sh:List.map snd ps=List.map(shape_of(a:=64))vs)by(clear -Q;induction Q as[|p v ps vs H Q IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]]).
pose proof(Ok _ _ _ D _ _ vs _ _(M:mapped(set_locals(FEMPTY |++ ZIP(map fst ps,vs)) (dec_clock s))) (YNF F _)eq_refl Sh(Pre vs _ Args)r t k E Nt W)as H.
destruct r as[[]|];try exact H;destruct H as(w' & _ & H);exact H.
Qed.
Lemma YcMp f s args body ls rt n:@Qi2.spec_ok F f(Ygt n) ->mapped s ->QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body n.
Proof. intros Ok M En;apply(Ye9v f _ s args body ls rt n Ok M En);intros vs w _;split;[intros k H;exact H|intros _ _ k H _;exact H]. Qed.


End Rules.
Import Qan.
Import QZ.
Open Scope N_scope.
 
Definition Y0o {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaD=Some(ValWord nib) /\
YbY s Yc3 Yc2 YF /\
memory s(ws+n2w 24)%w=Word child /\holds(Yli kinds live)(memory s) /\
(Ygq live child /\(forall n,live n ->w2n ws+40<=w2n n /\w2n n+Yde(kinds n)<=w2n top) /\
(forall a b,live a ->live b ->a<>b ->w2n a+Yde(kinds a)<=w2n b \/w2n b+Yde(kinds b)<=w2n a) /\
w2n ws+40<=w2n top /\w2n top<=w2n Yy /\w2n YF<=w2n ws /\w2n nib+64<=w2n ws).
Definition YDC:list mlstring:=[strlit "ws";YaD;strlit "keccak_st";strlit "keccak_pad"].
Lemma Yldt kinds live top a(n:word 64):live n ->w2n n+Yde(kinds n)<=w2n(top:word 64) ->
(a=n \/match kinds n with |extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qtq.slot_address n i|_=>False end) ->w2n n<=w2n a /\w2n a+8<=w2n top.
Proof.
intros Lv Fit At;pose proof(w2n_lt top)as T;destruct At as[->|Field].
- destruct(kinds n);cbn[Yde]in Fit;lia.
- destruct(kinds n);cbn[Yde]in Fit;try contradiction.
+ subst a;rewrite Yq by lia;lia.
+ destruct Field as(i & Small & ->);unfold Qtq.slot_address;rewrite Yq by lia;lia.
Qed.
Lemma YayB {F}(s t:state 64 F)ws top child nib kinds live:Y0o s ws top child nib kinds live ->
(forall key,List.In key YDC ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->Y0o t ws top child nib kinds live.
Proof.
intros(W & N & (K1 & K2 & K) & C & G & R)Gl Me.
pose proof R as(_ & Fit & _ & Room & _);pose proof(w2n_lt top)as T.
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yq by lia;lia|rewrite Yq by lia;lia]|split;[|exact R]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n & Lv & At);destruct(Fit n Lv)as(Lo & Hi);destruct(Yldt kinds live top a n Lv Hi At)as(X & Y);apply Me;lia.
Qed.
Lemma Yldu {F}(s:state 64 F)ws top child nib kinds live:Y0o s ws top child nib kinds live ->Yhm9(memory s)kinds live.
Proof.
intros(_ & _ & _ & _ & G & _ & Fit & Apart & _ & Lim & _);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
End QaeX.

Module QaSd.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.

Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Import QaQe QaRw.

Import Qag.
Import Qak.
Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
Import alist finite_map.
Import QaAX QAL QGV QBd QcE QbY Qad QaC Qam Qcs QaxM Qbc Q3z Qff Qee.


Import QZ.
Import Qae QaTL QBF Q3z Qa0 Qbc QaxM Qxy.
Import Qaux QaAX QaMz QaeX.
Import Qan QbY Qad QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
 
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@Qdx.YbV F).
Local Abbreviation kept:=(@Qa0.discard).
Lemma YxB(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma YcQL(s:state 64 F)e:work s(panLang.Return e) (YI(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-;rewrite N.add_0_r;apply N.le_refl. Qed.
Lemma Yjyf:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookb,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YjMF:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylk2:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
 
Lemma entered(s:state 64 F)f args body ls rt ps b sh vs:panSem.code s=Yi ->FLOOKUP Yi f=Some(ps,(b,sh)) ->
extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->body=b /\ls=FEMPTY |++ ZIP(map fst ps,vs).
Proof.
intros C D Ev(vs0 & Args & L & _);rewrite Ev in Args;injection Args as <-;rewrite C in L;unfold lookup_code in L;rewrite D in L.
destruct(andb _ _)in L;[|discriminate L];injection L as <- <- <-;split;reflexivity.
Qed.
Lemma Yjv8(u:state 64 F)ws v:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) ->
eval u(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]))=Some v ->v=panSem.Val(memory u(ws+n2w 24)%w).
Proof.
intros W E.
assert(A:eval u(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)])=Some(ValWord(ws+n2w 24)%w)).
{ exact(Ydy u(strlit "ws")ws 24 W). }
cbn[eval]in E;cbn[eval]in A;rewrite A in E;cbn in E;destruct(classical_dec _)in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition YdE3:N:=Eval vm_compute in YaXk+Yf31+100.
Theorem Yjyc(e:state 64 F)ws top child nib kinds live key:mapped e ->Y0o e ws top child nib kinds live ->
Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb YdE3.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W & N0 & K & Cc & G & Lc & Fit & Apart & Room & Lim & Fr & Nw).
pose proof(w2n_lt ws)as Tw.
refine(YxB e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(Ye9v(strlit "key_to_nibbles")_ e _ body ls rt YaXk(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaD)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as <-;cbn[YdHw].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YP _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaD);rewrite N0;reflexivity. }
destruct(QgM.call_none _ _ _ _ Eu)as(b & ls & rt & v & z & En & Run & Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)YjMF Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YbuY e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz & Mz).
pose proof(YgfB e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:Yx4 u nib 64).
{ rewrite Back;exact Pz. }
pose proof(YayB e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaD);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)Ylk2 Args2 En2)as(-> & ->).
match goal with |- Qdx.YbV ?x _ _=>set(e2:=x)end.
exact(YiWI F e2 nib(n2w 64)64 kinds live child(Yldu u ws top child nib kinds live Fu)Lc eq_refl Pu Mu eq_refl eq_refl ltac:(vm_compute;discriminate)).
- vm_compute;discriminate.
Qed.


Lemma Yd96:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Definition leaf_price:N:=Eval vm_compute in YdE3+hash_steps+1000.
Lemma YiWv(s z:state 64 F):Yx z=Yx s ->memory z=memory s /\globals z=globals s.
Proof. intro E;split;[exact(f_equal fst E)|exact(f_equal snd E)]. Qed.
Theorem YcVZ(e:state 64 F)ws top child nib kinds live hp addr:mapped e ->Y0o e ws top child nib kinds live ->
Ya e(strlit "addr")addr ->Yo e hp ->w2n top<=w2n hp ->w2n hp<=w2n Yy ->work e leafb leaf_price.
Proof.
intros M Fo Ad Hp Top Lim.
pose proof Fo as(W & N0 & K & Cc & G & Lc & Fit & Apart & Room & Lt & Fr & Nw).
refine(YxB e _ _ _(flat_bind e _ _ _ _ _ _ _ _ _)_).
{ intros body ls rt En;exact(YcMp(strlit "heap_mark")e _ body ls rt 100(YawN F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_ & Mg);destruct(YiWv e z Mg)as(Mz & Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YP _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YcMp(strlit "alloc")s1 _ b1 l1 r1 100(Y2G F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)Yd96 eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdK e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p & Hp1 & Grow & Q1 & -> & Mz1 & Gz1).
assert(p=hp)as ->.
{ change(FLOOKUP(globals s1)(strlit "heap_ptr")=Some(ValWord p))in Hp1;rewrite G1 in Hp1;unfold Yo in Hp;rewrite Hp in Hp1;now injection Hp1. }
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
set(s2:=set_var _(ValWord hp) (set_locals(locals s1)z1)).
assert(M2:mapped s2)by exact(YP _ _ _ _ Run1 M1).
assert(E2:memory s2=memory e)by(transitivity(memory z1);[reflexivity|rewrite Mz1;exact E1]).
assert(G2:forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals s2)key=FLOOKUP(globals e)key).
{ intros key Ne;change(globals s2)with(globals z1);rewrite Gz1,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;apply Ne;congruence|].
change(FLOOKUP(globals s1)key=FLOOKUP(globals e)key);now rewrite G1. }
assert(F2:Y0o s2 ws top child nib kinds live).
{ refine(YayB e s2 ws top child nib kinds live Fo _(fun a _ _=>f_equal(fun m=>m a)E2)).
intros key I;apply G2;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(A2:FLOOKUP(locals s2)(strlit "addr")=Some(ValWord addr)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "addr")=Some(ValWord addr)).
rewrite !FLOOKUP_UPDATE;repeat destruct(decide _)as[Bad|_];try discriminate Bad;exact Ad. }
assert(H2:FLOOKUP(locals s2)(strlit "h")=Some(ValWord hp)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "h")=Some(ValWord hp)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction]. }
refine(flat_seq s2 _ _ _ _(flat_call s2 _ _ _ _(or_intror eq_refl)_)_).
{ intros b3 l3 r3 En3.
refine(Ye9v(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(Ycqu F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as <-;unfold priced;
split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ Yf5M)). }
intros u Eu.
assert(Mu:mapped u)by exact(YP _ _ _ _ Eu M2).
pose proof(Ycqs s2 u _ _(proj1 M2)Eu)as Gu.
destruct(QgM.call_none _ _ _ _ Eu)as(_ & _ & _ & _ & zu & _ & _ & Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2 & _ & (Ks & Kp & Als & Alp & Sp1 & Sp2) & _).
assert(Fu:Y0o u ws top child nib kinds live).
{ refine(YayB s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(Ybts s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);
pose proof(w2n_lt Yy);lia. }
pose proof Fu as(Wu & _ & _ & Cu & _).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4 & Av & _);cbn[extra.OPT_MMAP]in Av |- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(Yjv8 u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)Yjyf Args4 En4)as(-> & ->).
match goal with |- Qdx.YbV ?x _ _=>set(e4:=x)end.
refine(Yjyc e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YP _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YcMp(strlit "heap_release")s5 _ b5 l5 r5 100(Yas7 F)M5 En5). }
intros u5 _;apply YcQL. }
vm_compute;discriminate.
Qed.
End Leaf.
Print YdE3. Print leaf_price.
End QaSd.

Module Qbot.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.

Import QpK Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy QaNa.
Import Qas3.

Import IRBackCapDecoderItems(Ya0k).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
 
Definition read_cost:N:=340.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8 /\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=440.
Definition header_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\
forall h b f w' k,k<=header_cost ->YA6 p ->YN3 len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k
| _=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with |- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,
l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n /\a<=80+30*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le & Hx & Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in *;try solve[apply Hx;lia].
all:apply(YfE(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' & v & c & -> & Lc & La);reduce;visit;unfold after in *;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YaL5;pose proof(Ymv n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) ->
(forall h b f w' k,k<=header_cost ->YA6 p ->YN3 len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->
goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in *;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx & Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Ycm F YI(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(Yta F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in *;try lia.
Qed.
End Reads.

Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation YbV:=(@Qdx.YbV F).
 
Lemma set_price m f n:@Ydk F(YaZ m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Ycm F YI p n) ->
@Ydk F(YaZ(m |+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaZ in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as <-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0 |+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Ydk F(YaZ walk_table).
Proof. apply set_price;[exact(Y7d 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _ <- _;exact(header_price F)]. Qed.
Definition walk_step:N:=573.
Example walk_step_checked:match YdL(YaZ walk_table) (snd YtU)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Ycm F YI(snd YtU)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(YdL(YaZ walk_table) (snd YtU))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye7 _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.

Lemma handled_call_args dst tag key h f args price handler(s:state 64 F):mapped s ->
(forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->YbV(set_locals ls(dec_clock s))p price) ->
@Ycm F YI h handler ->
YbV s(panLang.Call(Some(dst,Some(tag,(key,h))))f args) (YI(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as <-;lia].
destruct(clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(paid vs body ls ret eq_refl L res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) && is_valid_value s Local key v)|]|];try solve[injection W as <-;lia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaQ YI h entry)as[z H];rewrite H in W;
pose proof(catch entry _ _ _ mid E good H)end. injection W as <-;lia.
Qed.
Lemma bound_call_args key sh f args tail a b(s:state 64 F):mapped s ->
(forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->YbV(set_locals ls(dec_clock s))p a) ->
(forall v(u:state 64 F),mapped u ->YbV(set_var key v(set_locals(locals s)u))tail b) ->
YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as <-;lia].
destruct(clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(call vs body ls ret eq_refl L res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaQ YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as <- _;
pose proof(cont _ u mid o final z T good H)end.
injection W as <-;lia.
Qed.
Lemma validate_lookup:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma walker_lookup:FLOOKUP Yi(strlit "_rlp_validate_items_body")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_body f(vs:list(panSem.v 64))p ls ret ps q sh:lookup_code Yi f vs=Some(p,(ls,ret)) ->FLOOKUP Yi f=Some(ps,(q,sh)) ->p=q /\ls=FEMPTY |++ ZIP(map fst ps,vs).
Proof. intros L D;unfold lookup_code in L;rewrite D in L;match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as <- <- _;split;reflexivity|discriminate L]end. Qed.
Definition validate_steps size:N:=674+1154*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
YbV s(Yh guestFn_rlp_validate_items) (validate_steps(YpG(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YpG(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with |- YbV _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_ =>
assert(W:YbV s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YI(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YI c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[-> _].
intros r t k;exact(Ye7(YaZ Yak0)Yas8(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGN p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+ apply handled_call_args;[exact Mu| |].
* intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as <-.
apply(walk_entry_work walk_step _ p len walk_step_price);[exact Mu|reflexivity|reflexivity].
* apply(Ye7(YaZ Yak0)Yas8(YbN0(strlit "RlpErr"))10);vm_compute;reflexivity.
+ eapply(Ye7(YaZ Yak0)Yas8 _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in *;unfold YI in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YpG(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yb6W.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as <- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|exact(Hr _ _ _ I)].
Qed.
 
Definition total_base:N:=470.
Definition total_rate:N:=1154.
Definition total_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YpG(w2n p)0(w2n len) ->kx k) /\
forall t w' k,YA6 p ->1<=w2n t ->w2n t<=w2n len ->k<=total_base+total_rate*YpG(w2n p)0(w2n t) ->kr(ValWord t)w' k
| _=>False end.
Lemma total_lookup:FLOOKUP Yi(strlit "rlp_item_total")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YpG(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
Lemma el_values(a b c:panSem.v 64):EL 0[a;b;c]=a /\EL 1[a;b;c]=b /\EL 2[a;b;c]=c.
Proof. repeat split. Qed.


Ltac fields:=repeat match goal with |- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_span(p len h b:word 64):YN3 len h b ->
w2n(h+b)%w=w2n h+w2n b /\1<=w2n h+w2n b /\w2n h+w2n b<=w2n len /\
YpG(w2n(p+h)%w)0(w2n b)<=YpG(w2n p)0(w2n h+w2n b) /\YpG(w2n p)0(w2n h+w2n b)<=YpG(w2n p)0(w2n len).
Proof.
intros[A B];pose proof(Ymv len);pose proof(Ymv p);split;[apply sum_value;lia|split;[lia|split;[exact B|split]]].
- eapply N.le_trans;[apply Ya0k;unfold wrap in *;lia|apply YatP;lia].
- apply YatP;lia.
Qed.
Lemma Ygdl(p len h b:word 64):YN3 len h b ->YA6 p ->0<w2n h ->
YpG(w2n(p+h)%w)0(w2n b)+1<=YpG(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Pos;pose proof(Ymv len);pose proof(Ymv p).
pose proof(Ya0k p h(w2n b)ltac:(unfold wrap in *;lia))as Re.
pose proof(YbQy p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(Ybld(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(YatP(w2n p) (w2n h) (w2n h+w2n b)1(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in *;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx & Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in *;try solve[apply Hx;lia].
all:try match goal with Fit:YN3 _ ?h ?b,In:YA6 _,Fl:_ \/0<w2n ?h |- _=>pose proof(fun P=>Ygdl p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h -> _ |- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0 |- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YN3 _ ?h ?b |- _=>destruct(item_span p len h b Fit)as(E & A & B & C & D)end;try solve[apply Hx;lia].
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
 
Definition count_base:N:=560.
Definition count_rate:N:=1644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YpG(w2n p)0(w2n len)) ->kx k) /\
forall n w' k,w2n n<=YpG(w2n p)0(w2n len) ->k<=count_steps(YpG(w2n p)0(w2n len)) ->kr(ValWord n)w' k
| _=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,
l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n o<=w2n len /\w2n c<=YpG(w2n p)0(w2n o) /\a<=20+count_rate*YpG(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YA6(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YpG(w2n p)0(w2n o) ->
w2n(o+t)%w=w2n o+w2n t /\w2n o+w2n t<=w2n len /\w2n(c+n2w 1)%w<=w2n c+1 /\
YpG(w2n p)0(w2n o)+1<=YpG(w2n p)0(w2n o+w2n t) /\
YpG(w2n p)0(w2n o)+YpG(w2n(p+o)%w)0(w2n t)<=YpG(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ymv len);pose proof(Ymv p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YbQy p o B);pose proof(Ya0k p o(w2n t)ltac:(unfold wrap in *;lia)).
pose proof(Ybld(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YatP(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(Yat4 c(n2w 1))as S1;rewrite Y1m in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
count_spec[ValWord p;ValWord len]w kx kr ->
goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx & Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in *;try solve[apply Hx;lia].
apply(YfE(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c & o & -> & Lo & Lc & La);pose proof(YatP(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in *;reduce;unfold total_spec;see;unfold after in *;tests.
all:unfold count_base,total_base,total_rate in *.
all:try match goal with B:YA6 _,T1:1<=w2n ?t,T2:w2n ?t<=_ |- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E & A & C & D & G);pose proof(YatP(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Ya0k p o(w2n(len-o)%w))as R;pose proof(Ymv p);pose proof(Ymv len);rewrite sub_value in * by lia;
specialize(R ltac:(unfold wrap in *;lia));pose proof(Ybld(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;
replace(w2n o+(w2n len-w2n o))with(w2n len)in * by lia;lia.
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
End Qbot.

Module Qbao.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Q3I Qyp QqD QFl Qml.
Import QDB.
Import QpK Qu8 Qdn Qb6 Qyy Qas3.
Import Qbot.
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
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx & Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in *;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YaZx:match YaZ(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygt room_cost).
Proof.
apply(YyI F _ _ _ _ _ alloc_lookup);pose proof YaZx as Q;destruct(YaZ(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y7d 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygt room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YjN.
Lemma count_all(p len:word 64)k:k<=count_steps(YpG(w2n p)0(w2n len)) ->k<=count_steps YjN.
Proof. pose proof(YbQx(w2n p) (w2n len) (Ymv p) (N.lt_le_incl _ _(Ymv len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygt,priced].
Theorem item_price:@Ycm F YI(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Yta F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in *;
try match goal with K:_<=count_steps _ |- _=>apply count_all in K end;try solve[unfold count_steps,count_base in *;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Ycm F YI(Yh guestFn_rlp_list_count) (count_steps YjN).
Proof.
refine(Yta F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YjN in *;try lia.
all:match goal with |- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(YfE(fun l' _ a'=>l'=l /\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;
repeat match goal with x:panSem.v 64 |- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in *;lia.
Qed.
Definition decode_table:=affine_prices 0 |+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydk F(YaZ decode_table).
Proof.
apply set_price;[exact(Y7d 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _ <- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match YdL(YaZ decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Ycm F YI(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(YdL _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye7 _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YjN,item_cost,decode_cost).
End Qbao.

Module QbIz.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Q3I Qyp QqD QFl Qml.
Import QDB.
Import QpK Qu8 Qdn Qb6 Qyy Qas3.
Import Qbot.
Import Qbao QaeX.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi source_work affine_prices.
 
Definition item_slice(n:N):N:=1000+count_steps n.
Definition Yimx(n:N):N:=item_slice n+1000.
Lemma Ylga p n:p<wrap ->n<=wrap ->YpG p 0 n<=n.
Proof. intros;span_facts;lia. Qed.
Lemma Yibt a b:a<=b ->count_steps a<=count_steps b.
Proof. intro H;unfold count_steps;apply N.add_le_mono_l,N.mul_le_mono_l;exact H. Qed.
Lemma YibJ(p len n:word 64)k:w2n n<=w2n len ->k<=count_steps(YpG(w2n p)0(w2n n)) ->k<=count_steps(w2n len).
Proof.
intros Le K;refine(N.le_trans _ _ _ K(Yibt _ _(N.le_trans _ _ _(Ylga _ _(Ymv p) (N.lt_le_incl _ _(Ymv n)))Le))).
Qed.
Lemma YhJs(len n:word 64):len<>n2w 0 ->w2n n<=w2n(len-n2w 1)%w ->w2n n<=w2n len.
Proof.
intros Nz Le;assert(P:0<w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite <-(n2w_w2n len),E;reflexivity|lia]. }
rewrite(QUx.one_less len P)in Le;lia.
Qed.


Lemma YjAs(a b:word 64):(if asm.word_cmp Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;tests;numbers;lia. Qed.
Lemma YiCU(a b:word 64):(if asm.word_cmp Equal a b then n2w 1 else n2w 0:word 64)=n2w 0 ->a<>b.
Proof. intros H E;subst;tests;numbers;congruence. Qed.
Lemma Yj6t(a b n:word 64):w2n b<=w2n a ->w2n n<=w2n(a-b)%w ->w2n n<=w2n a.
Proof. intros Le H;rewrite(Qyy.sub_value a b Le)in H;lia. Qed.


Ltac shorten:=match goal with E:(if asm.word_cmp Equal ?l(n2w 0)then _ else _)=n2w 0,K:?k<=count_steps(YpG _ 0(w2n ?n)) |- _=>
apply YiCU in E;assert(k<=count_steps(w2n l))by(refine(YibJ _ l n k _ K);apply(YhJs l n E);
repeat match goal with G:(if asm.word_cmp Lower _ _ then _ else _)=n2w 0 |- _=>apply YjAs in G end;
first[assumption|eapply Yj6t;eassumption])end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygt,priced].
Section Slices.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_lookup:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.








 




End Slices.
Definition Yf6X:N:=Eval vm_compute in Yimx(2952790016-2701132496).
Print Yf6X.
End QbIz.

Module QbMk.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.

Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Import QaQe QaRw.

Import Qag.
Import Qak.
Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
Import alist finite_map.
Import QaAX QAL QGV QBd QcE QbY Qad QaC Qam Qcs QaxM Qbc Q3z Qff Qee.


Import QZ.
Import Qae QaTL QBF Q3z Qa0 Qbc QaxM Qxy.
Import Qaux QaAX QaMz QaeX.
Import Qan QbY Qad QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QaSd QbIz Qbzx QaGS Qfh Qa0T Qs5 QFe QapY Qim Qcd QlE Qcb Qar Qan.
 
 
Definition YauN(live:word 64->Prop)(v:word 64):Prop:=Ygq live(v-n2w 1)%w.
 










 


Section Read.
Context {F:Type}.
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Local Abbreviation work:=(@Qdx.YbV F).


 


 


End Read.
End QbMk.

Module QbQY.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.

Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Import QaQe QaRw.

Import Qag.
Import Qak.
Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
Import alist finite_map.
Import QaAX QAL QGV QBd QcE QbY Qad QaC Qam Qcs QaxM Qbc Q3z Qff Qee.


Import QZ.
Import Qae QaTL QBF Q3z Qa0 Qbc QaxM Qxy.
Import Qaux QaAX QaMz QaeX.
Import Qan QbY Qad QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QaSd QbIz Qbzx QaGS Qfh Qa0T Qs5 QFe QapY Qim Qcd QlE Qcb Qar Qan.
Import QbMk QbD.
 
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Definition storage_tail:prog 64:=ltac:(let b:=eval cbv[Yh guestFn_ws_get_storage body]in(Yh guestFn_ws_get_storage)in
match b with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ ?t)))=>exact t end).
Section Tail.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@Qdx.YbV F).


Lemma flat_if s g p q a:(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work s p a) ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0 ->work s q a) ->
work s(If g p q) (YI(If g p q)+a).
Proof.
intros P Q r t k E good W;rewrite Ybn in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:G;[|injection W as <-;apply N.add_le_mono_l,N.le_0_l].
destruct v as[[w]|x|x y];try solve[injection W as <-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite <-?Ybn in W.
- apply bool_decide_spec in Z;destruct(YaQ YI q s)as[j J];rewrite J in W;injection W as <-.
pose proof(Q w eq_refl Z _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
- assert(Nz:w<>n2w 0)by(intros ->;rewrite bool_decide_eq_true_2 in Z by reflexivity;discriminate Z).
destruct(YaQ YI p s)as[j J];rewrite J in W;injection W as <-.
pose proof(P w eq_refl Nz _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
Qed.
Lemma YbZj s:work s panLang.Skip 1.
Proof. intros r t k _ _ W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-;vm_compute;discriminate. Qed.


 
Lemma guard_off s u g q:(forall t,evaluate(q,s)<>(None,t)) ->evaluate(If g q panLang.Skip,s)=(None,u) ->u=s /\exists w,eval s g=Some(ValWord w) /\w=n2w 0.
Proof.
intros Out;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[v|];[|intros B;discriminate B].
destruct v as[[w]|x|x y];try(intros B;discriminate B);destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- rewrite evaluate_eqn;cbn[evaluate_body];intros B;injection B as <-;split;[reflexivity|exists w;split;[reflexivity|apply bool_decide_spec in Z;exact Z]].
- intro B;exfalso;exact(Out u B).
Qed.








Definition Yf55:N:=Eval vm_compute in YRb 32.


Definition tail_price:N:=Eval vm_compute in YdE3+Yf55+Yf6X+10000.


End Tail.
Print tail_price.
End QbQY.

Module QbVx.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.

Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Import QaQe QaRw.

Import Qag.
Import Qak.
Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
Import alist finite_map.
Import QaAX QAL QGV QBd QcE QbY Qad QaC Qam Qcs QaxM Qbc Q3z Qff Qee.


Import QZ.
Import Qae QaTL QBF Q3z Qa0 Qbc QaxM Qxy.
Import Qaux QaAX QaMz QaeX.
Import Qan QbY Qad QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QaSd QbIz Qbzx QaGS Qfh Qa0T Qs5 QFe QapY Qim Qcd QlE Qcb Qar Qan.
Import QbMk QbD.
 
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Import QbQY.
 
Definition walkb0:prog 64:=Yh guestFn_trie_walk.
Definition YlI2:prog 64:=match walkb0 with Dec _ _ _(Seq w _)=>w|_=>panLang.Skip end.
Definition YlI9:prog 64:=match YlI2 with While _ b=>b|_=>panLang.Skip end.
Definition no_leaf:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].


Local Opaque evaluate Yi guestAst source_work YlI9.


Local Abbreviation lookz:=(Yh guestFn_trie_lookup).


Lemma YbeQ {F} (s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->@Qdx.YbV F(set_var key v s)q n) ->
@Qdx.YbV F s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;lia].
rewrite <-?Ybn in W;change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(bool_decide _)eqn:Bs;cbn beta iota in W;[|injection W as <-;lia].
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
pose proof(Q v eq_refl o z j B Nt J);lia.
Qed.




Definition YlUa:N:=Eval vm_compute in YaXk+300.


Definition YiAF:N:=Eval vm_compute in YlUa+Yf55+10000.
Print YiAF.
End QbVx.

Module Qa0I.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import QaSQ.

Import Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy Qas3 QaNa.
Import IRBackCapDecoderItems QOO QDq QaNf Qac QpK QFl Qaq2.
Import QaSR QaRx.
Import QaQe QaRw.

Import Qag.
Import Qak.
Import Qae QaL Qaux QwB Qnk QaSA QaRU Qxy QTn.
Import alist finite_map.
Import QaAX QAL QGV QBd QcE QbY Qad QaC Qam Qcs QaxM Qbc Q3z Qff Qee.


Import QZ.
Import Qae QaTL QBF Q3z Qa0 Qbc QaxM Qxy.
Import Qaux QaAX QaMz QaeX.
Import Qan QbY Qad QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QaSd QbIz Qbzx QaGS Qfh Qa0T Qs5 QFe QapY Qim Qcd QlE Qcb Qar Qan.
Import QbMk QbD.
Import QbQY.
Import QbVx Qsx QmE.
 
Local Abbreviation work:=(@Qdx.YbV _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Lemma seq_none {F} (s u:state 64 F)p q:evaluate(Seq p q,s)=(None,u) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]m];[discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma if_none {F} (s u:state 64 F)g p q:evaluate(If g p q,s)=(None,u) ->exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma YdWy {F} (s u:state 64 F)x e:evaluate(Assign Local x e,s)=(None,u) ->exists v,eval s e=Some v /\u=set_var x v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _)in E;[injection E as <-;exists v;split;reflexivity|discriminate E].
Qed.
Lemma skip_none {F} (s u:state 64 F):evaluate(panLang.Skip,s)=(None,u) ->u=s.
Proof. intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;congruence. Qed.
Lemma YaDi {F} (s:state 64 F)p n:mapped s ->(match YdL YvA p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q r t k E Nt W;destruct(YdL YvA p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
exact(N.le_trans _ _ _(Ye7 _ Yy7 _ _ P s _ _ _ M E Nt W)Q).
Qed.
Lemma keep {F} (s:state 64 F)x y v w:x<>y ->Ya s x w ->Ya(set_var y v s)x w.
Proof. intros N H;unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[congruence|exact H]. Qed.
Lemma put {F} (s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Q];[reflexivity|congruence]. Qed.
Lemma YcMi:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbBt:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_scan base rate n b:n<=b ->Qsx.scan_steps base rate n<=base+rate*(b/8+7).
Proof.
intro L;unfold Qsx.scan_steps;pose proof(N.Div0.div_le_mono n b 8 L);pose proof(N.mod_lt n 8 ltac:(discriminate)).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma copy_at {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->
QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs & Args & _).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args |- *;rewrite C in Args |- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va & vb & A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YcMi A2 En)as(-> & ->).
refine(YxB _ _ _ _(YdF7 _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Lemma zero_at {F} (s:state 64 F)a c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->
QJ.entry_call s(strlit "memzero") [a;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs & Args & _).
assert(A2:exists va,extra.OPT_MMAP(eval s) [a;c]=Some[va;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args |- *;rewrite C in Args |- *;destruct(eval s a);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va & A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YbBt A2 En)as(-> & ->).
refine(YxB _ _ _ _(YbuB _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 36 65 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
 
Definition Yfr8:exp 64:=Cmp Lower(Var Local(strlit "start")) (Var Local(strlit "buf_len")).
Definition Yebw:prog 64:=Assign Local(strlit "avail") (Op Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition Yebv:prog 64:=If(Cmp Lower(Var Local(strlit "size")) (Var Local(strlit "avail"))) (Assign Local(strlit "avail") (Var Local(strlit "size")))panLang.Skip.
Definition Ydix:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "out");Op Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition Ydiz:prog 64:=panLang.Call(Some(None,None)) (strlit "memzero") [Op Add[Var Local(strlit "out");Var Local(strlit "avail")];Op Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Lemma read_shape:readb=Dec(strlit "avail")One(panLang.Const(n2w 0)) (Seq(If Yfr8(Seq Yebw(Seq Yebv Ydix))panLang.Skip) (Seq Ydiz(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YchA {F} (s u:state 64 F)sz a:Ya s(strlit "size")sz ->Ya s(strlit "avail")a ->evaluate(Yebv,s)=(None,u) ->
Ya u(strlit "size")sz /\exists b,Ya u(strlit "avail")b /\w2n b<=w2n sz.
Proof.
intros Sz Av E;destruct(if_none _ _ _ _ _ E)as(w & G & E2).
assert(G2:w=if word_lo sz a then n2w 1 else n2w 0).
{ cbn[eval lookup_kvar]in G;unfold Ya in Sz,Av;rewrite Sz,Av in G;cbn[ValWord word_cmp]in G;destruct(word_lo sz a);injection G as <-;reflexivity. }
rewrite word_lo_w2n in G2;destruct(w2n sz<?w2n a)eqn:C;subst w.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E2;cbn iota in E2.
destruct(YdWy _ _ _ _ E2)as(v & V & ->);cbn[eval lookup_kvar]in V;unfold Ya in Sz;rewrite Sz in V;injection V as <-.
split;[apply keep;[discriminate|exact Sz]|exists sz;split;[apply put|apply N.le_refl]].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E2;cbn iota in E2;rewrite(skip_none _ _ E2).
split;[exact Sz|exists a;split;[exact Av|apply N.ltb_ge in C;exact C]].
Qed.
Lemma YbVo {F} (s u:state 64 F)f args x w:evaluate(panLang.Call(Some(None,None))f args,s)=(None,u) ->Ya s x w ->Ya u x w.
Proof. intros E H;destruct(QgM.call_none _ _ _ _ E)as(_ & _ & _ & _ & y & _ & _ & Back);unfold Ya;rewrite Back;exact H. Qed.
Lemma YcCU {F} (s u:state 64 F):evaluate(Yebw,s)=(None,u) ->exists a,u=set_var(strlit "avail") (ValWord a)s.
Proof.
intro E;destruct(YdWy _ _ _ _ E)as(v & V & ->);cbn[eval extra.OPT_MMAP]in V.
cbn[lookup_kvar]in V;destruct(FLOOKUP(locals s)(strlit "buf_len"))as[[[a]| |]|],(FLOOKUP(locals s)(strlit "start"))as[[[b]| |]|];try discriminate V;cbn in V;injection V as <-;eexists;reflexivity.
Qed.
Definition short_read:N:=Eval vm_compute in 2000+(38+96*(32/8+7))+(36+65*(32/8+7)).
Theorem YlbS {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=32 ->work s readb short_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(YxB s _ _ _(YbeQ s _ _ _ _(1+((300+(38+96*(32/8+7)))+(1+((200+(36+65*(32/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as <-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(YxB s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(32/8+7)))_ _)_);[| |vm_compute;discriminate].
+ intros w _ _.
refine(YxB s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(32/8+7))) (YaDi s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YP _ _ _ _ Em M1)as Mm;destruct(YcCU _ _ Em)as(a & Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(YxB m _ _ _(flat_seq m _ _ 50(30+(38+96*(32/8+7))) (YaDi m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YP _ _ _ _ Eu Mm)as Mu;destruct(YchA _ _ sz a Sm Am Eu)as(_ & b & Ab & Lb).
refine(YxB u _ _ _(flat_call u _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 32 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+ intros w _ _;refine(YxB _ _ _ _(YbZj _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YP _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz /\exists b,Ya u(strlit "avail")b /\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w & _ & E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m & E3 & E4);destruct(seq_none _ _ _ _ E4)as(m2 & E5 & E6).
destruct(YcCU _ _ E3)as(a & Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YchA _ _ sz a Sm Am E5)as(S2 & b & A2 & L2).
split;[exact(YbVo _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YbVo _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su & b & Ab & Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=32).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(YxB u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(32/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(zero_at u _ _ _ 32 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(YxB _ _ _ _(YcQL _ _)_);vm_compute;discriminate.
Qed.
Print short_read.
 
Definition YaVe k:exp 64:=panLang.Load panLang.One(Op Add[Var Global(strlit "ev");panLang.Const(n2w k)]).
Definition YdOb:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "ns");YaVe 8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YbiN:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq(If _ g _)_))=>g|_=>panLang.Skip end.
Definition YbMH:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition push_full:prog 64:=match YbiN with Seq a _=>a|_=>panLang.Skip end.
Definition YgIx:prog 64:=match YbiN with Seq _(Dec _ _ _(Seq a _))=>a|_=>panLang.Skip end.
Definition YeUD:prog 64:=match YbiN with Seq _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition Yc29:exp 64:=Cmp NotLower(Var Local(strlit "sp")) (Var Local(strlit "cap")).
Lemma push_shape:pushb=Dec(strlit "sp")One(YaVe 16) (Dec(strlit "cap")One(YaVe 232) (Seq(If Yc29 YbiN panLang.Skip)YbMH)).
Proof. vm_compute;reflexivity. Qed.
Lemma grow_shape:YbiN=Seq push_full(Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])
(Seq YgIx(DecCall(strlit "ns")One(strlit "scratch_alloc") [Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] (Seq YdOb YeUD)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YfzT:exists g e,YgIx=If g(Assign Local(strlit "ncap")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YcRB:exists g e,push_full=If g(Raise(strlit "EvmErr")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YgKt {F} (s u:state 64 F)t e:evaluate(Raise t e,s)=(None,u) ->False.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E.
Qed.
Definition Yab9:N:=Eval vm_compute in match YaZ(YbBb Ybk2) (strlit "scratch_alloc")with Some n=>n|None=>0 end.
Print Yab9.
Lemma Yg2N {F} (s:state 64 F)args body ls rt:mapped s ->QJ.entry_call s(strlit "scratch_alloc")args body ls rt ->work(set_locals ls(dec_clock s))body Yab9.
Proof.
intros M(vs & _ & L & _)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi(strlit "scratch_alloc"))as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as <- <- <-.
refine(YQH _ ps b sh Yab9 D _(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W);vm_compute;reflexivity.
Qed.
Definition push_fee:N:=Eval vm_compute in 2000+Yab9+(38+96*(32768/8+7)).
Print push_fee.
Theorem YlbR {F} (s:state 64 F)h:mapped s ->eval s(YaVe 16)=Some(ValWord h) ->w2n h<=1024 ->work s pushb push_fee.
Proof.
intros M Hh Le;rewrite push_shape.
refine(YxB s _ _ _(YbeQ s _ _ _ _(100+(Yab9+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as <-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
set(s1:=set_var _ _ s)in *;clearbody s1;clear Hh M s.
refine(YxB s1 _ _ _(YbeQ s1 _ _ _ _(Yab9+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V;clear V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
set(s2:=set_var _ _ s1)in *;clearbody s2;clear P1 M1 s1.
refine(YxB s2 _ _ _(flat_seq s2 _ _(Yab9+(38+96*(32768/8+7))+1200)200(YxB s2 _ _ _(flat_if s2 _ _ _(Yab9+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YaDi u _ _(YP _ _ _ _ Eu M2)_))_);
[| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(YxB _ _ _ _(YbZj _)_);vm_compute;discriminate. }
intros w _ _;rewrite grow_shape.
refine(YxB s2 _ _ _(flat_seq s2 _ _ 100(Yab9+(38+96*(32768/8+7))+900) (YaDi s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as ->.
{ destruct YcRB as(g & e & Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b & _ & E2);destruct(negb _)in E2;[destruct(YgKt _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
clear Eu.
refine(YxB s2 _ _ _(YbeQ s2 _ _ _ _(Yab9+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 _.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in *;clearbody s3;clear P2 M2 s2.
refine(YxB s3 _ _ _(flat_seq s3 _ _ 100(Yab9+(38+96*(32768/8+7))+600) (YaDi s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YP _ _ _ _ Eu M3)as M4.
assert(P4:Ya u(strlit "sp")h).
{ destruct YfzT as(g & e & Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b & _ & E2);destruct(negb _)in E2.
- destruct(YdWy _ _ _ _ E2)as(v3 & _ & ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(YxB u _ _ _(flat_bind u _ _ _ _ _ Yab9((38+96*(32768/8+7))+500) (fun body ls rt En=>Yg2N u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z _ Run.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YP _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in *;clearbody s6;clear Run P4 M4 z u.
assert(Arg:eval s6(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in P5;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite P5;reflexivity. }
assert(Small:w2n(h*n2w 32)%w<=32768).
{ rewrite <-(n2w_w2n h),word_mul_n2w,w2n_n2w;refine(N.le_trans _ _ _(N.Div0.mod_le _ _)_);lia. }
refine(YxB s6 _ _ _(flat_seq s6 _ _(100+(38+96*(32768/8+7)))200(YxB s6 _ _ _(flat_call s6 _ _ _(38+96*(32768/8+7)) (or_intror eq_refl)_)_) (fun x Ex=>YaDi x _ _(YP _ _ _ _ Ex M5)_))_);
[|vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
intros b1 l1 r1 En;exact(copy_at s6 _ _ _ _ 32768 b1 l1 r1 M5 Arg Small ltac:(discriminate)En).
Qed.
End Qa0I.
