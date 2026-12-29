From Candidate Require Import ProofBatch0037 ProofBatch0011 ProofBatch0040 ProofBatch0055 ProofBatch0083 ProofBatch0081 ProofBatch0045 ProofBatch0084 ProofBatch0056 ProofBatch0067 ProofBatch0057 ProofBatch0089 ProofBatch0025 ProofBatch0026 ProofBatch0035 ProofBatch0036 ProofBatch0034 ProofBatch0012 ProofBatch0018 ProofBatch0007 ProofBatch0046 ProofBatch0053 ProofBatch0054 ProofBatch0052 ProofBatch0076 ProofBatch0058 ProofBatch0062 ProofBatch0039 ProofBatch0080 ProofBatch0042 ProofBatch0038 ProofBatch0049 ProofBatch0004 ProofBatch0024 ProofBatch0028 ProofBatch0002 ProofBatch0000 ProofBatch0009 ProofBatch0001 ProofBatch0029 ProofBatch0006 ProofBatch0030 ProofBatch0031 ProofBatch0013 ProofBatch0082 ProofBatch0041 ProofBatch0003 ProofBatch0059 ProofBatch0008 ProofBatch0010 ProofBatch0022 ProofBatch0021 ProofBatch0073 ProofBatch0005 ProofBatch0065 ProofBatch0077 ProofBatch0044 ProofBatch0047 ProofBatch0050 ProofBatch0014 ProofBatch0051 ProofBatch0032 ProofBatch0023 ProofBatch0063 ProofBatch0085 ProofBatch0086 ProofBatch0019 ProofBatch0092 ProofBatch0158 ProofBatch0121 ProofBatch0123 ProofBatch0097 ProofBatch0100 ProofBatch0122 ProofBatch0120 ProofBatch0064 ProofBatch0075 ProofBatch0070 ProofBatch0111 ProofBatch0125 ProofBatch0078 ProofBatch0098 ProofBatch0099 ProofBatch0072 ProofBatch0043 ProofBatch0095 ProofBatch0124 ProofBatch0126 ProofBatch0127 ProofBatch0096 ProofBatch0128 ProofBatch0157 ProofBatch0155 ProofBatch0156 ProofBatch0147 ProofBatch0087 ProofBatch0090 ProofBatch0101 ProofBatch0060 ProofBatch0088 ProofBatch0102 ProofBatch0069 ProofBatch0119 ProofBatch0109 ProofBatch0066 ProofBatch0093 ProofBatch0131 ProofBatch0149 ProofBatch0138 ProofBatch0129 ProofBatch0130 ProofBatch0114 ProofBatch0091 ProofBatch0104 ProofBatch0118 ProofBatch0134 ProofBatch0106 ProofBatch0061 ProofBatch0146 ProofBatch0136 ProofBatch0144 ProofBatch0154 ProofBatch0094 ProofBatch0103 ProofBatch0107 ProofBatch0027 ProofBatch0020 ProofBatch0017 ProofBatch0015 ProofBatch0152 ProofBatch0153 ProofBatch0150 ProofBatch0079 ProofBatch0112 ProofBatch0105 ProofBatch0137 ProofBatch0115 ProofBatch0068 ProofBatch0074 ProofBatch0139 ProofBatch0113 ProofBatch0071 ProofBatch0132 ProofBatch0140 ProofBatch0116 ProofBatch0133 ProofBatch0135 ProofBatch0142 ProofBatch0148 ProofBatch0145 ProofBatch0151 ProofBatch0117.
From Galette Require Classical Base.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_simp pan_globals pan_to_crep.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceAllocation Challenge NatE Observations Parameters SourceSemantics SubmissionModel SourceDeclarations.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Stdlib Require Relations ZArith List Lia.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QdSe.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import QNA QIH QOI.
Import SourceAllocation.
Import QkF QbCy QbAJ Qe8 Q2y QdB QA5 Qmr QVT QCs Qj3 QpW Qph QxO QSx Qa9S Qa9W Qa9X QCI QQu Q5L.
Import Base.
Import Qa56 QQi QaER QyR Qgj Q0d Q8e Qar.
Import words alignment.
Import panSem.
Import Qdv Qnd QVR.
Import Ast HostMemory.
Import Qadb Qadc Qaam Qacu Q9Q.
Import extra.
Import Qih Qjn QlO QjO QfV QqF QVn QwZ Q47 Qaix QBb QsS Qc5 Qvp Qb9L Qb9K QOd.
Import option.
Import Qyp QeS QnF QlM QlY Qk9 Qip Qhu.
Import panProps.
Import QbL Qdl QfI Qj9 QdY Ql8 Qfu Qpr Qfw Qjr Qot Qrl QrE QMm QiO Qql Qow Q0Z Qjd QCd QqG QbEQ QD5 Q3k QbDb Qng QpA QbEL Qpz QUM QxQ Qyx QbCQ QbCV QaFW QRi Qc2 QP7.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC Qnh Qck QQe Qcx Qeu QdT QjB Qkf Ql4 QhL Qhw QXd Q4w Qel Qa2 QjD Qnz Qo0 QbCq QlH Qnt Q5m Qi7.
Import list.
Import QFQ Qeg QnN Qqb Qt3 QbW QcV QX3.
Import ffi.
Import QFt QcP Qnu Qmy Qpt Qbp QbA6 QbS QgT QiZ Qbc Qgs Qec QaO QvH QlP QTb QIX QadB QUx QaAD QaMi Qkw QbCU Qmz Qxa Qjp QeF Qoy Qo2 Qde Qfc QU6 QkS Qg7 QgN QaU QdP Qet Q2G QIl QPZ Qgo Qeq QcG Qfh QcU Qdu QdN Qbk Qam Qa1 QaT Qfs QeB Qbx Qa7 QbN Qab Qey Qd2 Qc8 QcE QcS QeD Qg2 QgW Qhp Qhf Qhn QhC QhD QcQ QhG Qho Qg3 Qea QhJ Qb0 Qhk QhW Qb5 QhO Qd6 Qhc QhS QhU QhX QhM Qfr Qcr QhK Qdw Qdq Qfx Qfe Qca QeR Qa5 Qcl QfZ QcF Qcs Qj0 QFb Qsm QYc QAn Qa8 QcW QSJ Qf8 QYN Q7J QwC Q6i Q8I Q8N Q8Y Q9c QhR Qmd Qa0 QqM Ql5 Qq7 QBN QcI QgM QbI Qa3 QGT QajR QajE Qbw Qbu QEN Qbg QXn QajW QaE Qat QaJ Qa4 Qbe Qaf QQH QAh QHR QiE QU Qaw Qig QbD Qdt QcK Qbm QsK QoV QaP QaK QjK Qll QFo Qac Qbt QbEX Qxe Qgw QD8 Qaj QG Qa6 QqH QR1 QkE QS6 Qas Qgr QgL QG8 Qj8 Qwm QaA QbG Qoe QB1 QaI Qbj QbU QgD ProtectedGlobal Qah QUT QhE QkU QJ QaN Qbr QbZ Qaa Qap QbHJ Qjl Qmc.
Import finite_map alist.
Import QrR Qao Qor Qa9O Qr4 QiY Qax QxD QmA QbK Qav QN QT QQ Qiw Qyi Qp8 Qmg Qo9 Qsz Qai Qkh Qau QVe. Import Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yl48 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(Yfzb(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(YgBS input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)warm_safe YgBP Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdSe.

Module QdSf.
 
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
Import QT Qnk QaJ Qap Qbr Qaj QVe Qsz QQ Qab QVg Qai QcLS Qao QJ Qbw Qaa QN QkE QG Qam QcNu QcNv.
Import SourceSemantics.
Import QcNy. Import QdSe Q61 QdSU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yl49 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
YiBp(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yl48 input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
exact(YiBn _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At
(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma Yl4A {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x))) ->
YiBp(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yl3w input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YIF input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdSf.

Module QdSg.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QbfD Qef QT QcLu QcLt QcM3 Qan QaJ Qap Qcb QXU Qbq Qsz QQ Qa8 Qab QA1 QcNy QZs Q5v Qai QJ QcOH QcOF QS8 QcOd Qaa QN QG QtX.
Import SourceSemantics Parameters.
Import extra.
Import QcOe. Import Q61 QdSf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4B {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
QcM3.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhyu e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor).
}
refine(YiCj msg 32 start e pre e d ev rec r(or_intror(Yhyw e msg Msg))C Root M Fr Gap _
(YiCh e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(Yl4A input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5g start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YHF a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5f start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBE e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKf 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylm bs tx msg fence first e x addr Pass))
as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjJ e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiDj input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QdSg.

Module QdSh.
 
Import panLang.
Import ffi.
Import string.
Import mlstring.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qef QY QcNE QcNB QcLv Qau Qb3 Qly Qan QaJ Qap QbM Qaj QwN QgL QbEJ QbEK Qcb Quo QpW QQ Qab Qai QJ Qac Qag QcNR QcOb Qaa QN QdF QG Qee QlF QaW Qav QJj Qke Q6A Qhh QU Qbq QcOF QtX QcOf. Import QdSc QdSd QdSg.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma Yl4C {ow} input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->
YjK a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
forall d e,reached YA a(Yff d)e ->Yl e=Yl a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity.
}
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(Yl4B input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
}
intros en AtG.
pose proof(Yl46 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yl47 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link.
}
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y4k a e msg Ea Init))))].
Qed.
End QdSh.

Module QyW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qag Qaf Qao QT QN QQ QJ Qaa QaN Qbr Qch Qka Qa2 Qax.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Section Through.
Context {F:Type}(mark:prog 64->bool)(named allow:funname->bool).
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Local Abbreviation ok:=(excludes_site mark(fun f=>named f||allow f)).
Lemma Yl4D(p:prog 64)(s:state 64 F)q u:ok p=true ->lchild p s q u ->ok q=true.
Proof.
intros O L;destruct L;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Theorem Yop(root:prog 64)(s:state 64 F)q u:code s=Yi ->ok root=true ->reached root s q u ->mark q=true ->
exists f c x args b ls rt,named f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\
reached b(set_locals ls(dec_clock x))q u.
Proof.
intros C O R Q.
assert(I:(lreach root s q u/\ok q=true) \/(excludes_site mark allow q=true/\code u=Yi) \/
exists f c x args b ls rt,named f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\
reached b(set_locals ls(dec_clock x))q u).
{ clear Q;induction R as[|p v q u R IH Edge];[left;split;[apply lr0|exact O]|].
destruct IH as[(L&K)|[(X&Cv)|(f&c&x&args&b&ls&rt&N&Lc&Here&En&In)]].
- destruct(YdOJ _ _ _ _ Edge)as[Down|(f&args&ls&rt&Here&En& ->)].
+left;exact(conj(lrs _ _ _ _ _ _ L Down)(Yl4D _ _ _ _ K Down)).
+pose proof(Yc2 _ _ _ _ C L)as Cv.
assert(A:named f||allow f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site]in K;
apply andb_true_iff in K as[_ K].
- destruct o as[[? [[? [? ?]]|]]|];try(apply andb_true_iff in K as[K _]);exact K.
- apply andb_true_iff in K as[K _];exact K. }
destruct(named f)eqn:N.
*right;right;exists f,p,v,args,q,ls,rt;repeat split;try assumption;apply reached_root.
*right;left;split;[exact(Yeq mark allow closed v f args q ls rt Cv En A)|exact Cv].
- right;left;split.
+exact(YC7 mark allow closed p v q u Cv Edge X).
+exact(YP _ _ Cv _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
- right;right;exists f,c,x,args,b,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ In Edge). }
destruct I as[(_&K)|[(X&_)|All]];[| |exact All].
- destruct q;cbn[excludes_site]in K;rewrite Q in K;discriminate K.
- destruct q;cbn[excludes_site]in X;rewrite Q in X;discriminate X.
Qed.
End Through.
Section Cut.
Context {F:Type}(site:prog 64->bool)(cut:prog 64->bool).
Hypothesis head_dec:forall k sh e a b,site(Dec k sh e a)=site(Dec k sh e b).
Hypothesis head_seq:forall p a b,site(Seq p a)=site(Seq p b).
Hypothesis head_call:forall k sh f args a b,site(DecCall k sh f args a)=site(DecCall k sh f args b).
Local Abbreviation free:=(excludes_site site(fun _=>true)).
Lemma Y9q(p:prog 64):free p=true ->site p=false.
Proof. destruct p;cbn[excludes_site];rewrite andb_true_iff,negb_true_iff;tauto. Qed.
Lemma Y9r(p:prog 64)(s:state 64 F)q u:free p=true ->lreach p s q u ->free q=true.
Proof.
intros O L;induction L as[|a v q u L IH Down];[exact O|].
destruct Down;cbn[excludes_site]in IH;repeat rewrite andb_true_iff in IH;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Lemma YXi(p:prog 64)(s:state 64 F)q u:lreach p s q u ->(q=p/\u=s) \/exists a v,lchild p s a v/\lreach a v q u.
Proof.
induction 1 as[|a v q u L IH Down];[left;auto|].
destruct IH as[(-> & ->)|(b&w&E&Later)];right.
- exists q,u;split;[exact Down|apply lr0].
- exists b,w;split;[exact E|exact(lrs _ _ _ _ _ _ Later Down)].
Qed.
Theorem Yl4E(p target:prog 64):prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->
forall(s:state 64 F)q u,site q=true ->lreach p s q u ->exists v,caller_path cut target v p s/\lreach target v q u.
Proof.
induction p;intros T O st q u Q L;cbn[prefix_target]in T;
match type of T with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Cut end;
try solve[injection T as<-;exists st;split;[apply at_mark;exact Cut|exact L]];try discriminate T;
cbn[before_mark]in O;rewrite Cut in O;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;rewrite negb_true_iff in O;
destruct(YXi _ _ _ _ L)as[(-> &_)|(a&v&E&Later)].
- rewrite(head_dec _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp T(proj2 O)_ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_dec;eauto|exact In].
- rewrite(head_seq _ _ p2)in O;destruct O as(O&_);congruence.
- destruct(_&&_)%bool in T;[|discriminate T];destruct O as(_&O1&O2).
inversion E;subst.
+exfalso;pose proof(Y9q _(Y9r _ _ _ _ O1 Later));congruence.
+match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 T O2 _ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_seq;eauto|exact In].
- rewrite(head_call _ _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
destruct(IHp T(proj2(proj2 O))_ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_bind;eauto|exact In].
Qed.
 
Corollary cut_state(p target:prog 64)(s:state 64 F)q u:prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->
site q=true ->lreach p s q u ->
exists v pre,lreach target v q u/\caller_path cut target v p s/\reached p s target v/\evaluate(before_mark cut p,s)=(None,pre) /\Yy pre=Yy v.
Proof.
intros T O Q L;destruct(Yl4E p target T O s q u Q L)as(v&Path&In).
destruct(YfH _ _ _ _ _ Path)as(pre&Run&Same).
exists v,pre;exact(conj In(conj Path(conj(cut_path_reaches _ _ _ _ _ Path)(conj Run Same)))).
Qed.
End Cut.
 
Definition YnZ(names:list funname)(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>existsb(fun g=>bool_decide(g=f))names|_=>false end.
Lemma Yw4 names c f args:YN c f args ->existsb(fun g=>bool_decide(g=f))names=true ->YnZ names c=true.
Proof. intros H N;destruct c;cbn in H;try contradiction;destruct H as[->_];exact N. Qed.
End QyW.

Module QdSi.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QzX QkQ Qqa QY QT Qkd Qau QaJ QZ Qap Qbr Qaj Qkb QpW QQ Qe8 Qaw Qab Qai QfW Qao QJ QhT Qaa QN QkE Qa2 QG Qd8 QnE QcLO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4F {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(Yfyw x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yxa;lia.
- apply(YiL x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold YmJ in I;unfold Yj;apply Outside;unfold Yxa;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdSi.

Module QdSj.
 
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
Import QKx QzX QkQ Qqa QT QcLO Qkd Qau QaJ Qap Qbr Qaj QQ Qe8 Qab Q5v Qai QfW Qao QJ Q7G QhT QoA Qaa QmS QN QkE Qa2 QdB QG QnE QcRP. Import QdSi.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4G {ow} input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Yl4F input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia.
}
destruct(YiK3 a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[YlS List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(Yib a x z _ _ _ _ _ _ Pack _).
apply YhPp;[|intros b _ L;exact(Keep b L)].
intros X R;refine(YiS x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yx5 List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdSj.

Module QdSk.
 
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
Import QbJ QYG Qhh Qya QKx Qef Qb6 QeE QT QU Qke QcLE QL3 QEF QcLM QcMh QyR Qan QaJ Qap Qbr QgL Qkb Qsu Qsz QQ QbT Qe8 Qab Qai Qao QJ QcNR QcR8 Q7G QhT Qaa QN QkE QdF Qa2 QG Qad QcRN. Import Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yl4H {ow} input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YHF a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qef.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qkb.qbb o ev rec z).
{ refine(Yi43 input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Ypa o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))).
}
destruct(YeV x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi3k input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiK3 a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YVU input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiKB z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(Yib a x z _ _ _ _ _ _ Pack _).
refine(Yib x c z _ _ _ _ _ _(Yof x c _ _ _ _ _ _ eq_refl)_).
exact(YiKD input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QdSk.

Module QdSl.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjl QT Qap QbEX Qbr QVe QQ Qbm Q9Q Qc5 Qab Qai Qaf Qao QJ Qac QN QkE QG QaQ Qam QVg Qsz Qkb QaJ Qa2 QhT QcLL QcLa QcLb Qbbp Qe8 Qfd QbT Qgr Qaa Qnx Qan QaI QU Qsu QcLc. Import Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4I {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->
YSV(before_mark mark body)h(strlit "account_deployable")deploy_seed ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4e input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Ypa o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QdSl.

Module QdSm.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbbT QUv QT QcLp Qke QcLc QcLd QcLL QcLq QcLh QcLg QaJ Qbr QQ QbT Qab Qai QjV QJ Qjh Qaa QN Qa2 QG QcLr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yl4J {ow} input ctxt s0 k lower(a u s:S)ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YgH s ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->
mapped s ->Yi4s s ev ->
YSV(before_mark gc_m2 YgH)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi5O input ctxt s0 k lower w z b l ty val D U P
(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)
(Yi4u s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi4j.
exact(Yi4v x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)
Mx(Yi5P q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QdSm.

Module QdSn.
 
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
Import QbJ QbbT QUv Qhh QKx Qb6 QT QU Qke QcLc QcMg QcLr QcLq QcLh QcMY QcLf QcLg Qly QcA QaJ Qap Qbr QaF QaU Quo Qsz QQ QbT Qe8 Qab Qai Qbn QjV Qao QJ Qac QcRI QcRJ QcRL Q7G Qbz QhT Qjh Qaa QN QkE Qa2 QG QcRM. Import QdSl QdSm Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yl4K {ow} input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4s s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(Yl4I input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site R DRun Low M Fr Gap Here(Yl4J input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4n s w ev(Yaa(memory s)ev 168)ca M K0 Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)
as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YV4 en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKV input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKW q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiKY(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi8g input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiK3 a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(Yib a x z _ _ _ _ _ _ Pack _).
exact(Yib x en z _ _ _ _ _ _(Yof x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End QdSn.

Module QdSo.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QYG QbfV Qef Qb6 Qka QY QT Qke QcLx QcMW QcMX QcLg Qan QaJ QZ QbF Qap QaF QgL Quo QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai QJ Qac Qaa QN QG Qa6.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QSs Qjd QbdQ QcLv Qhh QcLh Qly QcMY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yl4L {ow} input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
mapped h ->Y5C h ev bs tx msg fence first ->reached YbB h YgH w ->
Yi4p w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->
YjK h msg 152 ->Y9b w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}

set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylm bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfo z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4q w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjK w msg 152).
{ apply(Y4k z w msg Frame);apply Linked;apply(Y4k x c msg eq_refl).
refine(Yi5j h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YsV c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine h w YgH(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelV(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb9 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb9 c z bs tx msg fence first ca Move
(Yb9 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YRA h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylm bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)).
}
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIF input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End QdSo.

Module QdSp.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ Qbg QT QxD Qr4 QU Qnk QaJ Qap QbEX QFs Qbr Qaj QbNG QVe Qkb Qsu Qsz QQ QbT Qbm Qab Qai Qao QJ Qaa QXy QaI QN Qb9L QkE QG Qam QVg QhT Qa2 QcLL QcLc Qan QbZW QaR QgL.
Import alignment.
Import QcLd. Import Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yl4M {ow} input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
YSV(before_mark mark body)h(strlit "is_account_alive")Y5T ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4g input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QdSp.

Module QdSq.
 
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
Import QbJ QUv Qhh QKx Qb6 QT QU QcLY Qke Q8J QcLd QcLh QcMY QcLf QcLg Qnk Qly QaJ Qap Qbr QaU Quo Qsz QQ Qab Qai QjV Qao QJ Qac QcRA Q7G QcRC QcRH QhT Qjh Qaa QN QkE Qa2 QG QcRI. Import QdSp Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yl4N {ow} input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4s s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(Yl4M input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site R DRun Low M Fr Gap Here(Yi4x s ev M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body).
}
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKF(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi4a input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiK3 a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(Yib a w z _ _ _ _ _ _ Pack _).
exact(Yib w en z _ _ _ _ _ _(Yof w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End QdSq.

Module QdSr.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjl QT QU Qnk Qap QbEX Qbr QVe Qsu QQ Qbm Q9Q Qc5 Qab Qai Qaf Qao QJ Qgr Qac Qaa QaI QN QkE QG Qam QcLK QVg Qsz Qkb QaJ Qa2 QhT QcLL. Import Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4O {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
YSV(before_mark mark body)h(strlit "get_account")Y5T ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3f input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QdSr.

Module QdSs.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QbVy QCx QYG QKx QbfV Qef QH6 QY QT Qke QcLL QcLx QcMW QcMa Qnk Qd3 Qan QaJ QZ QbF Qap Qbr QaF Q0y QgL QgF Qkb Qsz QQ Qa8 Qab QA1 QZs QVg Qai Qao QJ QcPN QhT Qaa QN QkE Qa2 QG Qam.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Q7G. Import QdSr Q61.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4P {ow} input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Yl4O input ctxt s0 k lower a u h o ev rec gc_m1 YbB site args
Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
}
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YHF a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Index))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res.
}
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yim x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ylm bs tx msg fence first h c addr
(Yuy h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YIF input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz).
}
destruct(YiK3 a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(Yib a x z _ _ _ _ _ _ Pack _).
refine(Yib x c z _ _ _ _ _ _(Yof x c _ _ _ _ _ _ eq_refl)_).
exact(YiFg(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(Ywd bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End QdSs.

Module QdSt.
 
Import Qdr QVt QaQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QbVy QYG QHK QbfV Qef Qar QT Qke Q8J QcMW Qnk Qan QaJ QbF Qap Qbr QaF Qaj QaC QgL Qbq Qsz QQ Qa8 QsN QnT Qab QA1 Qai Qao QJ Qcd QcOL QC1 Q7G QWg QcPN QhT Qnx Qaa QN Qa2 QG Qam QmR Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QcV4. Import Q61 QdSs.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4Q {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L&Seed&Snap)Enter Body Fl.
split;[exact(Yl4P input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YHF a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yim x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ylm bs tx msg fence first h c addr
(Yuy h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YR guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ YeS c bs addr \/
Ye2 c tx 8 20 addr/\Ye2 c bs 72 20 addr).
{ destruct(Ywd bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(YfZ c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YoN c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left].
}
destruct(YiTd input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items addr rv ws item kb
Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Yci a x z bs tx Snap(Yci x c z bs tx
(YdZ x x c bs tx eq_refl(Yjj x bs tx))
(Y7c input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))).
}
split.
+exact(proj1(YiFg sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(Ywd bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma Yl4R {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 YbB,h)=(r,t) ->YaW r ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r YYI
(proj1 YiCu)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(Yl4Q sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QdSt.

Module QdSu.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qef Qch Qsk QjP QyK Qke Q8J Qan QaJ Qap Qbr QaC QaU QCd Qbq QaN QQ Qa8 Qab Qai Qao QJ Qcd Qac Qag QcOL QC1 QcV4 QcOK QhT QN QG QRT Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QcV5. Import QdSt.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Live:=(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Local Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaW v ->Live y) ->
Yj3 YKc(YFe arm)yes=true ->
(forall u,reached YbB en yes u ->forall site f args,arm f=true ->YN site f args ->
Yhx yes u Live site f args) ->
reached YbB en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached YbB en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbB en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDo _ _ _ Cut _ _ _ _ _ _ Root Run).
}
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity.
}
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaW v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu.
}
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.




End TrackCache.
End QdSu.

Module QdSv.
 
Import QcV3 Qdr QQ2 QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbJ Qbg QUv Qhh Qb6 Qbbf Qar QT QU Qke Q8J QcLh QcMY QcLf QcLg Qnk Qly Qan QaJ Qap Qbr Qaj QaC QgL QaU Quo Qsz QQ QbT Qab Qai QjV Qao QJ Qcd Qac QcRI QcRA QC1 QcV5 QcV6 QoY QRU QhT Qjh Qaa QN QkE Qa2 QG QmR Qk6 Qas.
Import Parameters SourceSemantics.
Import extra.
Import QcV7. Import QdSo Q61 QdSq QdSu.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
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
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yk3 x bs tx msg fence first target
(Yb9 en x _ _ _ _ _ _(Ya1 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiTx input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgaR input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiTb input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Yci en x _ bs tx
(YdZ en en x bs tx eq_refl(Yjj en bs tx))_).
refine(Yci x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(YdZ y last st bs tx eq_refl _)end.
refine(Y5o y _ bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data).
}
apply(YiU4 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Lemma Yl4S {ow} sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(Yl4N input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body).
}
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKF(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Yci a w z bs tx Snap
(Yci w en z bs tx(YdZ w w en bs tx eq_refl(Yjj w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.


End TrackCache.
End QdSv.

Module QdSw.
 
Import QVt Qdr.
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbJ QbbT QbZW QUv Qhh Qbbp Qb6 Qar QT QU Qke QcLq QcLx QcLh QcMY QcLf QcLg Qly Qan QcA QaJ Qap QSs Qbr QaF Qaj QaC QgL QaU Quo Qsz QQ QbT Qa8 Qe8 Qab Qai Qbn QjV Qaf Qao QJ Qcd Qac QcV2 QcRJ QcRM QC1 QcV7 QWg QcPN Qbz QhT Qfd Qnx Qjh Qaa QN QkE Qa2 QG QdE QcB QRe QmR Qk6 Qas QcV8. Import Q61 QdSn QdSv.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof.
reflexivity.
Qed.
Local Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb9 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi61 input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfo mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb9 e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YT4 mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Yk3 e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(YiTc input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items target value ws item kb
D Origin Map Sys(Yn _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiFg sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiTo cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys(Yn _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y7c input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(YdZ en last z bs tx Frame(Yci en x last bs tx
(YdZ en mid x bs tx eq_refl(Yci en e mid bs tx
(YdZ en en e bs tx eq_refl(Yjj en bs tx))Read))Snap)).
}
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma Yl4T {ow} sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(Yl4K input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YHF a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4n s w ev(Yaa(memory s)ev 168)ca M K0 Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)
as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YV4 en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKV input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKW q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D(fun p u=>YhyO input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Yci a x z bs tx Snap
(Yci x en z bs tx(YdZ x x en bs tx eq_refl(Yjj x bs tx))Step))).
Qed.


End TrackCache.
End QdSw.

Module QdSx.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ QbJ QkP QbbT QME QUv Qhh Qya QN7 Qef Qb6 QeE QT QU QcLY Qke QcMg QcN7 QcN4 QcMc QcMl Qb3A Qan QaJ QZ Qap QaF Qu4 QgL Quo QQ QbT Qa8 Qbm Qab QA1 Q5v Qai QJ QcNR Qaa QN QdF QG Qad Qae.
Import extra.
Import QcOa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem Yl4U {ow} msg input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB en ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->
mapped en ->reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->
(forall w s,reached YbB en YgH w ->evaluate(YtF,w)=(None,s) ->YiDX msg a s) ->
exists child,YHE t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8b en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Yga4,Yga8 in E,Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye5v _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDZ msg input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&
_&_&_&_&_&_&Active&_).
destruct(Yi8p ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDY msg a q x ev Post Active Gas Names)as X.
unfold YFW in PathX,Reach.
destruct(Ye5v _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDa msg input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QdSx.

Module QdSy.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjl QbJ QYG QUv Qhh QXq QbdQ QbfV Qef Qb6 Qka QY QT QU Qke QcLx Q6A QL3 QcN9 QcLv QcMd QcMW QyR QcLf QcMX QcLg Qly Qjd Qan QcA QaJ QZ Qap QSs QFs QaF Qaj Qu4 QgL Qkb Quo Qsz QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai Qbn QJ Qac Qag QcNR QcOa Qbz Qaa QN QdF QG Qad Qbp QtX Qa6 QcOb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yl4V {ow} input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
mapped h ->YJm a h ev bs tx msg fence first ->reached YbB h YgH w ->
Yi4p w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->
YjK h msg 152 ->YiDc msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}

set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylm bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfo z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4q w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjK w msg 152).
{ apply(Y4k z w msg Frame);apply Linked;apply(Y4k x c msg eq_refl).
refine(Yi5j h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YsV c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine h w YgH(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelV(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb9 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb9 c z bs tx msg fence first ca Move
(Yb9 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YRA h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|].
split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylm bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia.
}
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yr0 h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yel z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3i input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YYJ input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))).
}
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIF input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End QdSy.

Module QdSz.
 
Import QcXb Qdr.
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
Import QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT QU Qke Q6A QEF QcMh QyR QcMY Qly QaJ Qap Qbr QaC QaU Qsz QQ QbT Qe8 Qab Qai Qao QJ Qcd Qac QcNR QcRN QC1 QcV8 QcOa QcOb QhT Qaa QN QdF Qa2 QG Qaz QmR Qk6 Qas QcXc. Import Q61 QdSk QdSw QdSx QdSy.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yl4W {ow} sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(Yl4H input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YHF a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qef.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created)).
destruct(YiZ4 cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv
D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Yci a x z bs tx Snap
(Yci x c z bs tx(YdZ x x c bs tx eq_refl(Yjj x bs tx))Step))).
Qed.


End TrackCache.
End QdSz.

Module QdT0.
 
Import Qdr Qux.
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
Import Qhh QNC Qch Qsk Qar QzX QjP Qka QkQ Qqa QT QU Qke Q8J Q6A QyR QcLQ Qkd Qau Qly QaJ Qap Qbr Qaj QaC QaU QCd Qbq QaN QQ Qe8 Qab Qai QfW Qao QJ Qcd Qac Qag QcRP QC1 QcXc QcOO Qni QhT Qaa QN QkE Qa2 QG Qaz QRT QnE Qk6 Qas QcXd. Import QdSj QdSz.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ysg YcR).
Lemma Yl4X {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(Yl4G input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
split;[|exact(Yci a x z bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiTM cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YBI x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.


End TrackCache.
End QdT0.

Module QdT1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics SourceAllocation.
Import lemmas.
Import extra.
Import Q2q Qup QkQ Qqa QnE Qaw Qbm Qbo QcNR Qa2 Qjh QjV Qao Qlk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma marker_reach(s x:S)k f g q c:
code s=Yi ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->
lreach(DecCall k One f[]q)s c x ->YN c(strlit "start_child")YfzJ ->
exists v,FLOOKUP(globals s)g=Some v/\lreach q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))))c x/\
reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s)))).
Proof.
intros C Fn L Here.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[_ E];discriminate E. }
assert(Step:reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)z)))by
exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];eexists;split;[exact E|split;[exact Tail|exact Step]].
Qed.
Lemma message_reach(x w:S)c ev sp fp ca sender:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->
Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->
lreach Y4T x c w ->YN c(strlit "start_child")YfzJ ->
exists m,reached Y4T x c w/\
Ya w(strlit "cm")m/\Ya w(strlit "contract_address")ca/\
Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\
memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals w=globals x|+ (strlit "scratch_ptr",ValWord m) /\
Yj w m 16=panSem.Word sender/\Yj w m 32=panSem.Word ca/\
Yj w m 152=Yj x ev 168/\Yj w m 160=Yj x ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory x a).
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark L Here.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(YgiA x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd58 en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)
as(m& -> &Valid&Low&High&A&B).
destruct(YgNL en t fp sp gas bank sender ca(ValWord m)
(proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YP7 en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YVK en t fp sp gas bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
assert(w=set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)).
{ destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- inversion In as[|p1 s1 q1 u1 Before Step];subst;[reflexivity|exfalso].
assert(Stop:forall p2 s2,lreach YhO(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t))p2 s2 ->p2=YhO).
{ clear;intros p2 s2 R;induction R as[|p s q u R IH Down];[reflexivity|rewrite IH in Down;inversion Down]. }
rewrite(Stop _ _ Before)in Step;inversion Step.
- exfalso;inversion In as[|p1 s1 q1 u1 Before Step];subst;[contradiction Here|].
assert(Stop:forall p2 s2,lreach(panLang.Return(panLang.Const(n2w 1)))z p2 s2 ->p2=panLang.Return(panLang.Const(n2w 1))).
{ clear;intros p2 s2 R;induction R as[|p s q u R IH Down];[reflexivity|rewrite IH in Down;inversion Down]. }
rewrite(Stop _ _ Before)in Step;inversion Step. }
subst w;exists m;split;[exact Visit|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B _)))))))).
intros a H;apply Outside;unfold Yxa;lia.
Qed.
Theorem site_contract_for msg input ctxt s0 k lower(d s w:S)ev rec c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d YcR s ->
late_run lower YA d ->
YHE s ev msg ->Yay s ev rec ->
lreach YcR s c w ->YN c(strlit "start_child")YfzJ ->Yvu w msg.
Proof.
intros D start U P Root Rd Late I Stack L Here.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
set(slot:=match YcR with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcR with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq YZw(nonce_tail false))))s c w)in L.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&Sh&L1)];[contradiction Here|].
set(x:=set_var(strlit "reservoir")v s)in L1.
assert(X:reached YcR s(Seq store(YMv false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact Sh]]. }
assert(G:Ygab ev store)by(apply Ygae;vm_compute;reflexivity).
pose proof(proj1(proj1 Stack))as A.
assert(Lx:YY8 s x).
{ intros k0 I0;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I0 as[->| ->];reflexivity. }
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Write&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(G x y None M A(or_introl eq_refl)Write)as(Gas0&Loc0).
pose proof(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))as Path.
assert(Names:YY8 s y)by(intros k0 I0;exact(eq_trans(Loc0 eq_refl k0 I0)(Lx k0 I0))).
assert(Gas:gas_step s y ev)by exact Gas0.
destruct(YiAY s y ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&
Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YeD _ _ _ _ _ L2)as[(-> &_)|[Bad|(after&Call&L3)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(Yc1 y after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Nonce&Out&Loc).
assert(Enter:QJ.entry_call y(strlit "increment_nonce")QYG.sender_args pc l sh)by(exists vs;auto).
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Nonce with evaluate(_,?z)=_=>set(en:=z)in*end.
assert(Site:reached(YMv false)y(Yh guestFn_increment_nonce)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter]. }
assert(Next:reached(YMv false)y(nonce_tail false)after).
{ eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]. }
assert(Init:Yl en=Yl y)by reflexivity.
assert(Arg:Ya en(strlit "addr")sender)by reflexivity.
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(late_reached _ _ _ _ _ Late Visit _ _ Nonce)as Time.
destruct(Ynz y en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb9 y en _ _ _ _ _ _(Ya1 y en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals y);exact J).
destruct(Yi9I input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce Time)as(Tf&Keep).
destruct(Ynz fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb9 en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
pose proof(path_mapped _ _ _ _ M Pa)as Ma.
pose proof Stack as((_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in A.
assert(Keys:forall name,List.In name[strlit "ev";strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals after)name=FLOOKUP(globals s)name).
{ pose proof(proj1 Gas)as Gs.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals y),Gs;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi3y en fin sp rv Me Spe Nonce name ltac:(cbn in H|- *;tauto)),(f_equal globals Init:globals en=globals y),Gs;reflexivity. }
assert(Ea:FLOOKUP(globals after)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact A).
assert(Sa:FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
assert(Cla:Ya after(strlit "contract_address")ca)by(unfold Ya;rewrite Loc;exact Ca).
assert(Sna:Ya after(strlit "sender_address")sender)by(unfold Ya;rewrite Loc;exact Addr).
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je. }
assert(Ra:Ycv bs tx msg fence first after sender).
{ destruct Read as[Sep|R];[now left|right].
exact(Yb9 fin after _ _ _ _ _ _(Ya1 fin after _ _ _ _ _ Out)
(Yb9 en fin _ _ _ _ _ _ Keep R)). }
rewrite creation_tail_shape in L3.
destruct(marker_reach after w(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c(proj1 Ma)ltac:(vm_compute;reflexivity)L3 Here)as(v1&Read1&L4&R4).
rewrite Sa in Read1;injection Read1 as<-.
lazymatch type of L4 with lreach _ ?z _ _=>set(a1:=z)in*end.
assert(M1:mapped a1)by exact Ma.
destruct(marker_reach a1 w(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c(proj1 M1)ltac:(vm_compute;reflexivity)L4 Here)as(v2&Read2&L5&R5).
change(FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some v2)in Read2;rewrite Fa in Read2;injection Read2 as<-.
lazymatch type of L5 with lreach _ ?z _ _=>set(a2:=z)in*end.
assert(M2:mapped a2)by exact Ma.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(message_reach a2 w c ev sp fp ca sender M2 Ea Sa Fa Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(unfold a2,a1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cla)
ltac:(unfold a2,a1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Sna)
ltac:(unfold a2,a1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)L5 Here)
as(m&Visit2&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&B1&B2&Outside).
assert(NextW:reached(nonce_tail false)after c w)by exact(Yn _ _ _ _ _ _ R4(Yn _ _ _ _ _ _ R5 Visit2)).
change(globals w=globals after|+ (strlit "scratch_ptr",ValWord m))in Gl.
change(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory after a)in Outside.
assert(KeepW:Yb6 after w bs tx msg fence first).
{ intros owns R.
refine(YiS after w bs tx msg fence first owns R(YbD _ _ _ _ NextW)
(reached_byte_order _ _ _ _ NextW)_ _).
- intros k0 In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YgiF after w _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp NextW Ta Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yb9 after w _ _ _ _ _ _ KeepW Ka)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact Ja. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Ra as[Sep|R];[now left|right;exact(Yb9 after w _ _ _ _ _ _ KeepW R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
End QdT1.

Module QdT2.
Import QcXb Qdr Qux.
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
Import HostMemory.
Import extra.
Import QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT QU Qke Q6A QEF QcMh QyR QcMY Qly QaJ Qap Qbr QaC QaU Qsz QQ QbT Qe8 Qab Qai Qao QJ Qcd Qac QcNR QcUx QcRN QC1 QcV8 QcOa Qni QcOb QhT Qaa QN QdF Qa2 QG Qaz QmR Qk6 Qas.
Import SourceSemantics.
Import QcXc Q61 QdQ9 QXb Q21 QjF Qlk QdPX.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma one_local f name(vs:list(panSem.v 64))pc ls sh expected rt:
FLOOKUP Yi f=Some([(name,One)],(expected,rt)) ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->
forall k,k<>name ->FLOOKUP ls k=None.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:A;[|discriminate].
intros[= <- <- <-]k Other;apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct vs as[|v[|v' vs]];try discriminate A.
- inversion Shape.
- change(FLOOKUP(FEMPTY|+ (name,v))k=None);rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
- inversion Shape as[|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
 
Theorem sender_nonce_destroys {ow} sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
forall x p ls rt,lreach root h site x ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x ->
QJ.entry_call x(strlit "increment_nonce")args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt Route(Live&Bundle&Snap)Enter.
destruct(evaluate(p,set_locals ls(dec_clock x)))as[r z]eqn:Body.
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YHF a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Kc:Qef.Ycv bs tx msg fence first c sender).
{ destruct Key as[Sep|Created];[now left|right].
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created). }
assert(Shaped:amount_shaped c).
{ split;[|split];intros v V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ c D(Yn _ _ _ _ _ _ Site Visit)v V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k a c sender lower bs pl rows n bo arr tx log buf msg fence first
D Work High Site Visit U P Mx Shaped Tc Addr Kc J Floor Late
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle)).
Qed.
End TrackCache.
End QdT2.

Module QdT3.
Import Qdr Qux.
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
Import Qhh QNC Qch Qsk Qar QzX QjP Qka QkQ Qqa QT QU Qke Q8J Q6A QyR QcLQ Qkd Qau Qly QaJ Qap Qbr Qaj QaC QaU QCd Qbq QaN QQ Qe8 Qab Qai QfW Qao QJ Qcd Qac Qag QcRP QC1 QcXc QcOO Qni QhT Qaa QN QkE Qa2 QG Qaz QRT QnE Qk6 Qas QcXd QcV3 Qdr QQ2 QaA.
Import Ast HostMemory.
Import Qbg QUv Qbbf QcLh QcLf QcLg Qnk Qan Qaj QgL Quo QcRI QcRA QcV5 QcV6 QoY QRU QkE.

Import QcXb Qdr QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT Qke QEF QcMh QaJ Qap QaC QaU Qsz QbT Qe8 Qab Qai Qao QJ Qcd Qac QcRN QcV8 QcOa QhT Qaa QN QdF QG Qaz QmR Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ QyR Qk6 QU QQ Qly Qbr QC1 QcV7 QcOL QcOO QcOb QcNR QcMY Q6A QBY Qjh QjV Qa2 Qax QyW QdT1 QdT2 QXb Q21 QjF Qlk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Fixpoint always_ends(p:prog 64):bool:=match p with
|panLang.Return _|Raise _ _=>true|Seq _ b=>always_ends b|Dec _ _ _ b|DecCall _ _ _ _ b=>always_ends b|If _ a b=>always_ends a&&always_ends b|_=>false end.
Lemma always_ends_sound p:always_ends p=true ->forall(s t:S),evaluate(p,s)<>(None,t).
Proof.
induction p;intros K st t Run;cbn[always_ends]in K;try discriminate K;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- destruct(eval st _)in Run;[|discriminate Run];destruct(bool_decide _)in Run;[|discriminate Run].
match type of Run with context[evaluate(p,?z)]=>destruct(evaluate(p,z))as[r z1]eqn:B end;injection Run as ->_;exact(IHp K _ _ B).
- destruct(evaluate(p1,st))as[[r|]z];[discriminate Run|exact(IHp2 K _ _ Run)].
- apply andb_true_iff in K as[K1 K2];destruct(eval st _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(IHp1 K1 _ _ Run)|exact(IHp2 K2 _ _ Run)].
- destruct(OPT_MMAP _ _)in Run;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[lx qx]]|]in Run;[|discriminate Run].
destruct(clock st=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[[| | | |v| |]|]z]in Run;try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
match type of Run with context[evaluate(p,?z)]=>destruct(evaluate(p,z))as[r z1]eqn:B end;injection Run as ->_;exact(IHp K _ _ B).
- repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- destruct(eval st _)in Run;[|discriminate Run];repeat(match type of Run with context[if ?c then _ else _]=>destruct c|context[match ?c with _=>_ end]=>destruct c end;try discriminate Run).
Qed.
Lemma passed_skip c a(s t:S):always_ends a=true ->evaluate(If c a panLang.Skip,s)=(None,t) ->t=s.
Proof.
intros K Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s c)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exfalso;exact(always_ends_sound a K _ _ Run)|rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity].
Qed.
Local Abbreviation creation_calls:=(YnZ[strlit "increment_nonce";strlit "start_child"]).
Local Abbreviation nonce_only:=(YnZ[strlit "increment_nonce"]).
Local Abbreviation child_only:=(YnZ[strlit "start_child"]).
Local Abbreviation free m:=(excludes_site m(fun _=>true)).
Definition nonce_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
Example generic_shape:free creation_calls(before_mark gc_m1 YbB)=true/\free creation_calls YfZo=true/\
free creation_calls(before_mark gc_m2 YgH)=true/\free child_only gc_col=true/\free nonce_only(nonce_tail true)=true/\free nonce_only(nonce_tail false)=true/\
free child_only(before_mark Ysg YcR)=true/\free nonce_only(before_mark nonce_cut YcR)=true/\
always_ends YfZo=true/\always_ends gc_col=true/\
prefix_target nonce_cut[]YcR=Some(YMv false) /\gc_col=YMv true/\
Yj3 YKc(YFe(fun _=>false))(before_mark nonce_cut YcR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma free_site(m:prog 64->bool)p(s:S)q x:free m p=true ->lreach p s q x ->m q=true ->False.
Proof. intros O L Q;pose proof(Y9q m m q(Y9r m m p s q x O L));congruence. Qed.
Lemma lone_call o f a(s:S)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a/\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma nonce_first hit(s:S)c x args:lreach(YMv hit)s c x ->YN c(strlit "increment_nonce")args ->c=YZw/\x=s.
Proof.
intros L Here;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ In);exact Logic.I.
- exfalso;refine(free_site nonce_only _ _ _ _ _ In(Yw4[strlit "increment_nonce"]_ _ _ Here eq_refl)).
destruct generic_shape as(_&_&_&_&A&B&_);destruct hit;[exact A|exact B].
Qed.
End QdT3.

Module QdT4.
Import Qdr Qux.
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
Import Basic.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qhh QNC Qch Qsk Qar QzX QjP Qka QkQ Qqa QT QU Qke Q8J Q6A QyR QcLQ Qkd Qau Qly QaJ Qap Qbr Qaj QaC QaU QCd Qbq QaN QQ Qe8 Qab Qai QfW Qao QJ Qcd Qac Qag QcRP QC1 QcXc QcOO Qni QhT Qaa QN QkE Qa2 QG Qaz QRT QnE Qk6 Qas QcXd QcV3 Qdr QQ2 QaA.
Import Ast HostMemory.
Import Qbg QUv Qbbf QcLh QcLf QcLg Qnk Qan Qaj QgL Quo QcRI QcRA QcV5 QcV6 QoY QRU QkE.

Import QcXb Qdr QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT Qke QEF QcMh QaJ Qap QaC QaU Qsz QbT Qe8 Qab Qai Qao QJ Qcd Qac QcRN QcV8 QcOa QhT Qaa QN QdF QG Qaz QmR Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ QyR Qk6 QU QQ Qly Qbr QC1 QcV7 QcOL QcOO QaF QC7 QcOb QcNR QcMY Q6A QBY Qjh QjV Qa2 Qax QyW QdT1 QdT2 QXb Q21 QjF Qlk QdT3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Local Abbreviation nonce_only:=(YnZ[strlit "increment_nonce"]).
Local Abbreviation child_only:=(YnZ[strlit "start_child"]).
Local Abbreviation creation_calls:=(YnZ[strlit "increment_nonce";strlit "start_child"]).
Section Round.
Context(sel:word 64->N->Prop)(ws kb:word 64)(ow:option(result 64)) (input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N) (a u en o e:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ca:word 64).
Local Abbreviation start:=(set_clock k s0).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis Work:Ya9 start ws.
Hypothesis High:w2n(YE bs)+64<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Site:reached QG.entry_call start YA a.
Hypothesis R:reached YA a YbB en.
Hypothesis DRun:evaluate(YA,a)=(ow,u).
Hypothesis Low:lower<=clock u.
Hypothesis M:mapped en.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Seed:YJm a en ev bs tx msg fence first.
Hypothesis Arg:Ya en(strlit "contract_address")ca.
Hypothesis Key:Ycb en bs tx msg fence first ca.
Hypothesis Link:YjK en msg 152.
Hypothesis Journal:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Local Abbreviation Q:=(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Hypothesis Init:Q en.
Lemma round_frame:YH ev.
Proof. destruct Seed as(? & ? & ? & ? & ? & ? & ? & ? &Fr&_);exact Fr. Qed.
Lemma round_sender:Y5C en ev bs tx msg fence first.
Proof.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa.
Qed.
Lemma round_move(x z:S):Yy z=Yy x ->reached YbB en YbB z \/mapped z ->mapped x ->be x=be en ->be z=be en ->Q x ->Q z.
Proof.
intros G Mz Mx Bx Bz Qx.
assert(Mz':mapped z)by(destruct Mz as[Rz|Mz];[exact(path_mapped _ _ _ _ M Rz)|exact Mz]).
refine(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x z round_frame Gap G _ _ Qx).
- rewrite(proj2 Mz'),(proj2 Mx);reflexivity.
- rewrite Bx,Bz;reflexivity.
Qed.
Lemma prefix_move p s(pre z:S)target:reached YbB en p s ->evaluate(target,s)=(None,pre) ->Yy pre=Yy z ->reached YbB en p s ->
(exists q,reached p s q z) ->Q pre ->Q z.
Proof.
intros Rs Run Same _(q&Rz)Qp.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(round_move pre z(eq_sym Same)(or_intror(path_mapped _ _ _ _ Ms Rz))(YQ _ _ _ _ Run Ms)_ _ Qp).
- rewrite Byte;exact(reached_byte_order _ _ _ _ Rs).
- rewrite(reached_byte_order _ _ _ _ Rz);exact(reached_byte_order _ _ _ _ Rs).
Qed.
Lemma round_first c(x:S):lreach YbB en c x ->creation_calls c=true ->
exists m,lreach YgH m c x/\reached YbB en YgH m/\Q m.
Proof.
intros L Want.
destruct generic_shape as(F1&Rej&_&_&_&_&_&_&End1&_).
destruct gc_cut1 as(C1&S1).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbB gc_t1 en c x C1 F1 Want L)
as(v&pre&In&Path&Rv&Run&Same).
pose proof round_sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
assert(Qp:Q pre)by exact(Yl4R cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first pre None
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Init Run Logic.I).
assert(Qv:Q v)by exact(prefix_move YbB en pre v _(reached_root _ _)Run Same(reached_root _ _)(ex_intro _ _ Rv)Qp).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
- discriminate Want.
- exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- pose proof(passed_skip _ _ _ _ End1 Test)as ->.
exists v;exact(conj Tail(conj(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))Qv)).
Qed.
Lemma round_reads(m:S):reached YbB en YgH m ->
forall site f args,YNh f=true ->YN site f args ->Yhx(before_mark gc_m2 YgH)m Q site f args.
Proof.
intros At site f args Name Here.
pose proof round_frame as Fr.
pose proof(proj2(Yl4L input ctxt s0 k lower a u en m ev bs tx msg fence first
D U P Site R DRun Low M round_sender At)ca Arg Key Link)as Named.
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(Yn _ _ _ _ _ _ R At)as Rm.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Named as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Lk&T&Ag&C&_).
exact(YiU3 cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Lk T Ag C Here).
- apply bool_decide_spec in A;subst f.
exact(Yl4S cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
- apply bool_decide_spec in B;subst f.
exact(Yl4T cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
Qed.
Lemma round_second c(x:S):lreach YbB en c x ->creation_calls c=true ->
exists m,Q m/\((lreach gc_col m c x/\reached YbB en gc_col m) \/(lreach YcR m c x/\reached YbB en YcR m)).
Proof.
intros L Want;destruct(round_first c x L Want)as(m&Lm&Rm&Qm).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct generic_shape as(_&_&F2&_&_&_&_&_&_&End2&_).
destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgH gc_t2 m c x C2 F2 Want Lm)
as(v&pre&In&Path&Rv&Run&Same).
assert(Qp:Q pre).
{ refine(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None YNh
(proj1(proj2(proj2 YiCu)))Mm round_frame Gap Qm _ Run Logic.I);exact(round_reads m Rm). }
assert(Qv:Q v)by exact(prefix_move YgH m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
rewrite S2 in In,Rv.
pose proof(Yn _ _ _ _ _ _ Rm Rv)as Rb.
exists v;split;[exact Qv|].
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Arm|(z&Test&Tail)]].
- discriminate Want.
- left;destruct(YXi _ _ _ _ Arm)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Rb(seq_left_run _ _ _))(Yvb _ _ _ _ Down))as Rw.
inversion Down;subst;destruct(negb _)in Later,Rw;[exact(conj Later Rw)|].
exfalso;exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- right;pose proof(passed_skip _ _ _ _ End2 Test)as ->.
exact(conj Tail(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ Test))).
Qed.
Lemma round_contract branch(h:S):reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->exists child,YHE h child msg.
Proof.
intros At Kind;refine(Yl4U msg input ctxt s0 k lower a u en h branch D U P Site R DRun Low M At Kind _).
intros w s Hit Warm.
refine(YiDd msg a w s ev(path_mapped _ _ _ _ M Hit)_ Warm).
exact(proj2(Yl4V input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R DRun Low M Seed Hit)ca Arg Key Link).
Qed.
Lemma nonce_path(m x:S):lreach YcR m YZw x ->Q m ->reached YbB en YcR m ->
lreach(before_mark Ysg YcR)m YZw x/\Q x.
Proof.
intros L Qm Rm.
destruct generic_shape as(_&_&_&_&_&_&_&F3&_&_&Cut&_&Plain).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcR _ m YZw x Cut F3 eq_refl L)
as(v&pre&In&Path&Rv&Run&Same).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(nonce_first false v YZw x _ In(conj eq_refl eq_refl))as(_& ->).
split.
- set(slot:=match YcR with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcR with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(caller_path nonce_cut(YMv false)v(Dec(strlit "reservoir")One slot(Seq store(YMv false)))m)in Path.
inversion Path as[|k1 sh1 e1 b1 s1 v1 Off1 V1 Sh1 P1| |];subst.
inversion P1 as[Bad| |a2 b2 s2 z2 Off2 Run2 P2|];subst;try discriminate Bad.
inversion P2 as[| |a3 b3 s3 z3 Off3 Run3 P3|];subst;try discriminate Off3.
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq YZw(before_mark Ysg(nonce_tail false)))))m YZw z2).
eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|apply l_dec;[exact V1|exact Sh1]]|apply l_seqr;exact Run2]|apply l_seql].
- refine(prefix_move YcR m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)_).
refine(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None(fun _=>false)
Plain Mm round_frame Gap Qm _ Run Logic.I).
intros site f args Bad;discriminate Bad.
Qed.
Theorem creation_nonce_site c(x:S)args p ls rt:lreach YbB en c x ->YN c(strlit "increment_nonce")args ->
QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros L Here Enter.
pose proof round_frame as Fr.
pose proof(sender_nonce_destroys cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap)as Nonce.
destruct(round_second c x L(Yw4[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl))as(m&Qm& [(In&Rm)|(In&Rm)]).
- destruct generic_shape as(_&_&_&_&_&_&_&_&_&_&_&Col&_).
pose proof In as In2;rewrite Col in In2.
destruct(nonce_first true m c x args In2 Here)as(-> & ->).
exact(Nonce gc_col m gc_col(or_introl(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_introl eq_refl))YZw args Here m p ls rt In Qm Enter).
- assert(c=YZw)as ->.
{ destruct generic_shape as(_&_&_&_&_&_&_&F3&_&_&Cut&_).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcR _ m c x Cut F3(Yw4[strlit "increment_nonce"]_ _ _ Here eq_refl)In)
as(v&pre&Arm&_).
exact(proj1(nonce_first false v c x args Arm Here)). }
destruct(nonce_path m x In Qm Rm)as(Route&Qx).
exact(Nonce YcR m _(or_intror(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_intror eq_refl))YZw args Here x p ls rt Route Qx Enter).
Qed.
Theorem creation_child_site c(x:S)args:lreach YbB en c x ->YN c(strlit "start_child")args ->
c=YhO/\Q x/\Yvu x msg/\reached YbB en YhO x.
Proof.
intros L Here.
pose proof round_frame as Fr.
pose proof(Yw4[strlit "start_child"]_ _ _ Here eq_refl)as Want.
destruct(round_second c x L(Yw4[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl))as(m&Qm& [(In&Rm)|(In&Rm)]).
{ exfalso;destruct generic_shape as(_&_&_&Fc&_);exact(free_site child_only _ _ _ _ Fc In Want). }
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(round_contract _ _ Rm(or_intror eq_refl))as(child&Packet).
assert(Facts:exists child,YHE m child msg)by(exists child;exact Packet).
pose proof(Yl4W cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap YcR m _(or_intror(conj eq_refl eq_refl))Rm Journal Facts)as Inc.
destruct generic_shape as(_&_&_&_&_&_&F4&_).
destruct(cut_state child_only Ysg ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcR _ m c x sc_cut F4 Want In)
as(v&pre&Arm&Path&Rv&Run&Same).
assert(Qp:Q pre).
{ refine(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None YSu
YiD4 Mm Fr Gap Qm _ Run Logic.I).
intros site f ar Name Hc;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site ar Hc).
- exact(Yl4X cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first Ysg YcR site ar
D Before After U P Site(Yn _ _ _ _ _ _ R Rm)DRun Low Fr Gap Hc). }
assert(Qv:Q v)by exact(prefix_move YcR m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
assert(Eq:c=YhO/\x=v).
{ destruct(YeD _ _ _ _ _ Arm)as[(-> &_)|[Go|(z&_&Bad)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ Go);exact Logic.I.
- exfalso;exact(free_site child_only(panLang.Return(panLang.Const(n2w 1)))_ _ _ eq_refl Bad Want). }
destruct Eq as(-> & ->).
assert(args=YfzJ)as ->by exact(eq_sym(proj2 Here)).
split;[reflexivity|split;[exact Qv|split]].
- pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1(proj1(proj1 Qm))))as St.
pose proof(proj1(proj1 St))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
assert(Late:late_run lower YA a)by(intros r0 t0 E;rewrite DRun in E;injection E as _<-;exact Low).
exact(site_contract_for msg input ctxt s0 k lower a m v ev rec YhO D U P Site(Yn _ _ _ _ _ _ R Rm)Late Packet St In(conj eq_refl eq_refl)).
- exact(Yn _ _ _ _ _ _ Rm(Yac _ _ _ _ In)).
Qed.
End Round.
End TrackCache.
End QdT4.

Module QRW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeT Qak QaZ Qbeg QkY Qgu QT QU QIG QcLW QyR Qb3 QcOS QFn QxI QAe QJ Qac Qag Qbo Qaa QN QM6 QcN1 Qef Qhh Qb6.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbet Qbeu QY QT QU QcZ QQ QAe Qac Qag QN QaG QaK Qak Qgp Qbo Qa2 Qjh Qax QjV Qao QdG QkY QFn Qmi Qgu Qa3 Qmp QJ Qa5x Qa6 QyW QdT3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation root:=(Yh guestFn_start_child).
Definition start_calls:=YnZ(List.map strlit["destroy_storage";"increment_nonce";"frame_start"]).
Example start_shape:root=Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq Yge(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip YfE))) /\
excludes_site start_calls(fun _=>true)(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)=true/\
YfE=Seq(panLang.Call(Some(None,None))(strlit "frame_open")Y3j)YmC.
Proof. split;[|split];[reflexivity|vm_compute;reflexivity|reflexivity]. Qed.
Lemma guard_passed {F}(s t:state 64 F):evaluate(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end,s)=(None,t) ->t=s.
Proof.
intros Run;cbn[Yh guestFn_start_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?c]=>destruct(eval s c)as[[[w]| |]|]in Run;try discriminate Run end.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity.
Qed.
Lemma skipped {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity. Qed.
Theorem start_walk {F}(e x:state 64 F)c:lreach root e c x ->start_calls c=true ->
(lreach Yge(Yju e)c x/\reached root e Yge(Yju e)) \/
exists z,evaluate(Yge,Yju e)=(None,z) /\reached root e Yge(Yju e) /\reached root e YfE z/\lreach YfE z c x.
Proof.
intros L Want;destruct start_shape as(Shape&Guard&_).
assert(P:reached root e Yge(Yju e)).
{ rewrite Shape at 1;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(B:reached root e(Seq Yge(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip YfE)))(Yju e)).
{ rewrite Shape at 1;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
rewrite Shape in L at 1.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&_&L1)];[discriminate Want|].
injection V as<-;change(set_var(strlit "csnap")(ValWord(n2w 0))e)with(Yju e)in L1.
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[In|(z&Run&L2)]];[discriminate Want|left;exact(conj In P)|right].
pose proof(reached_child _ _ _ _ _ _ B(seq_right_run _ _ _ _ Run))as R2.
exists z;split;[exact Run|split;[exact P|]].
destruct(YeD _ _ _ _ _ L2)as[(-> &_)|[Bad|(z1&Run1&L3)]];[discriminate Want| |].
{ exfalso;pose proof(Y9q start_calls start_calls c(Y9r start_calls start_calls _ _ c x Guard Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run1))as R3.
pose proof(guard_passed _ _ Run1)as ->.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(z2&Run2&L4)]];[discriminate Want| |].
{ exfalso;pose proof(Y9q start_calls start_calls c(Y9r start_calls start_calls panLang.Skip _ c x eq_refl Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ _ _ Run2))as R4.
pose proof(skipped _ _ Run2)as ->.
exact(conj R4 L4).
Qed.
Lemma plain_call {F} o f a(s:state 64 F)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a/\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma fill_walk {F} fields:forall(s x:state 64 F)c args rec,mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104/\exists w,Ya s key w) ->
lreach(fill_resume fields)s c x ->YN c(strlit "frame_start")args ->
mapped x/\globals x=globals s/\args=[] /\(forall a,~YIK rec a ->memory x a=memory s a) /\
Yaww fields s x rec.
Proof.
induction fields as[|[off key]rest IH];intros s x c args rec M Rec Keys L Here.
- change(lreach(Seq(Call(Some(None,None))(strlit "frame_start")[])(panLang.Return(panLang.Const(n2w 0))))s c x)in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl)].
assert(E:c=Call(Some(None,None))(strlit "frame_start")[] /\x=s)by(refine(plain_call _ _ _ _ _ _ _ In);exact Logic.I).
destruct E as(-> & ->);destruct Here as[_ Ar];split;[exact M|split;[reflexivity|split;[exact(eq_sym Ar)|split;[reflexivity|intros slot H;reflexivity]]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
change(lreach(Seq(Store(Yfn(strlit "cur_cont")off)(Var Local key))(fill_resume rest))s c x)in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[Bad|(u&Put&Tail)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(YbH s u _(Var Local key)_ w(Ydx _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
destruct(IH u x c args rec(YQ _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(Mx&Gx&Ar&Upper&Fields).
+intros i k H;destruct(Keys i k(or_intror H))as(Rb&y&X);split;[exact Rb|exists y;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exact Here.
+split;[exact Mx|split;[exact(eq_trans Gx Gu)|split;[exact Ar|split]]].
*intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
*intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
-- intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
-- destruct(N.eqb_spec off slot)as[->|Diff].
++intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
++rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Ydn rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
 
Theorem resume_walk {F}(s x:state 64 F)c args rec:mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->lreach YmC s c x ->YN c(strlit "frame_start")args ->
mapped x/\globals x=globals s/\args=[] /\(forall a,~YIK rec a ->memory x a=memory s a) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj x rec k=Yj s rec k).
Proof.
intros Map Rec Keys L Here;pose proof(proj1 Map)as C.
change(lreach(Seq panLang.Skip(Seq panLang.Skip Yawv))s c x)in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[Bad|(s1&Run1&L1)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run1)as ->.
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(s2&Run2&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run2)as ->.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](fill_resume YIJ))s c x)in L2.
destruct(YgU _ _ _ _ _ _ _ _ L2)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E _];discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:J in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
destruct v0 as[[w]|fs|ty fs];try discriminate Ty.
lazymatch type of Tail with lreach _ ?y _ _=>set(u:=y)in*end.
assert(Ks:forall off key,List.In(off,key)YIJ ->off<104/\exists y,Ya u key y).
{ intros off key In;cbn[YIJ List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfD List.map List.In];clear;repeat(first[left;reflexivity|right])))as(y&X);exists y end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_walk YIJ u x c args rec Map Rec Ks Tail Here)as(Mx&Gx&Ar&Upper&Fields).
refine(conj Mx(conj Gx(conj Ar(conj Upper _)))).
intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
 
Theorem open_walk {F}(z x:state 64 F)m kd ev rec c args:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->
YiP z(strlit "csnap"::YfD) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
lreach YfE z c x ->YN c(strlit "frame_start")args ->
exists en opened child cr,reached YfE z(Yh guestFn_frame_open)en/\Yl en=Yl z/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")kd/\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
mapped x/\globals x=globals opened/\args=[] /\
FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child/\YiQ x cr ev rec kd m/\(forall a,~YIK cr a ->memory x a=memory opened a).
Proof.
intros M Cm Kind Sc Ev Cur L Here.
rewrite(proj2(proj2 start_shape))in L|-*.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[Bad|(ready&Run&Rest)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(Yc1 z ready None _ _ Run)as(p&ls&sh&frame&opened&Enter&Open&B&Lr).
change(locals ready=locals z)in Lr.
assert(Path:reached(Seq(panLang.Call(Some(None,None))(strlit "frame_open")Y3j)YmC)z p(set_locals ls(dec_clock z)))by
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)).
destruct Enter as(vs&Args&Look&_).
cbn[Y3j extra.OPT_MMAP eval]in Args;rewrite Cm,Kind in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yadf in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Open with evaluate(_,?y)=_=>set(en:=y)in*end.
assert(Me:mapped en)by exact M.
assert(Msg:Ya en(strlit "msg")m)by reflexivity.
assert(Tag:Ya en(strlit "kind")kd)by reflexivity.
destruct(Y2U en opened ev rec kd m frame(proj1 Me)Ev Cur Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPf en opened ev kd m _ Me Ev(ex_intro _ rec Cur)Tag Msg Open)as(c1&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YQ _ _ _ _ Open Me)).
assert(Sr:YiP ready(strlit "csnap"::YfD))by(unfold YiP,Ya;rewrite Lr;exact Sc).
destruct(resume_walk ready x c args cr Mr ltac:(rewrite G;exact C)Sr Rest Here)as(Mx&Gx&Ar&Upper&Links).
rewrite G in Gx.
exists en,opened,child,cr.
refine(conj Path(conj eq_refl(conj Msg(conj Tag(conj Open(conj Mx(conj Gx(conj Ar _)))))))).
rewrite Gx;refine(conj Act(conj C(conj Gap(conj _ _)))).
- unfold YiQ.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj x cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto.
- intros a H;rewrite(Upper a H);now rewrite W.
Qed.
Lemma prologue_walk {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YN c(strlit "frame_prologue")args ->
Yl x=Yl s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(v&_&_&L1)];[contradiction Here|].
destruct(YlP _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&_&_&L2)];[contradiction Here|].
destruct(YeD _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YXi _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(YgA _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
End QRW.

Module QdT5.
Import QcXb Qdr Qux.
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
Import HostMemory.
Import extra.
Import QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT QU Qke Q6A QEF QcMh QyR QcMY Qly QaJ Qap Qbr QaC QaU Qsz QQ QbT Qe8 Qab Qai Qao QJ Qcd Qac QcNR QcUx QcRN QC1 QcV8 QcOa Qni QcOb QhT Qaa QN QdF Qa2 QG Qaz QmR Qk6 Qas.
Import SourceSemantics.
Import QcXc Q61 QdQ9 QXb Q21 QjF Qlk QdPX QcXb QcXj Qdr.
Import Parameters SourceSemantics.
Import Qhh Qya Qbep QeE Qar QkY QY QcLF QIG QcLN Qan QaJ QQ QbT Qab Qai QJ Qcd Qaa QN QdF QG Qaz QmR Qk6 QcXk QbeS Qbem Qef Qb6 QEF Qa2 Qjh QjV Qao QyW QdT3 QdT2 QdQ9 QXb Q21 QjF Qlk QdPX Qsz Qaf QAH Qac QU QcLE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Example init_shape:Yge=If(match Yge with If g _ _=>g|_=>panLang.Const(n2w 0)end)Yghm panLang.Skip/\
Yghm=Seq YgiS(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YgiU).
Proof. split;reflexivity. Qed.
 
Theorem new_nonce_path(s x:S)c m ca args:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
Yj s m 32=panSem.Word ca ->lreach Yge s c x ->YN c(strlit "increment_nonce")args ->
exists a b c0 v,Yl a=Yl s/\Yi45 s ca(Yh guestFn_destroy_storage)a b/\
Yl c0=Yl b/\Yi45 s ca(Yh guestFn_mark_account_created)c0 v/\
Yl x=Yl v/\Ya x(strlit "target")ca/\args=[Var Local(strlit "target")].
Proof.
intros C Cm Kind Cell L Here.
assert(Site:reached Yge s Yghm s).
{ eapply reached_child;[apply reached_root|].
unfold Yge;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>
exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite Kind;reflexivity))end. }
rewrite(proj1 init_shape)in L.
destruct(YFo _ _ _ _ _ _ L)as[(-> &_)|(g&_&L1)];[contradiction Here|].
destruct(negb _)in L1;[|exfalso;exact(YgA _ _ _ _ _ _ L1 Here ltac:(vm_compute;reflexivity))].
rewrite(proj2 init_shape)in L1.
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(u&Snap&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(YgiV _ _ _ C Cm Snap)as(Eq&M).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(v0&Arg&Sh&L3)];[contradiction Here|].
assert(v0=ValWord ca)as ->.
{ destruct(YXB _ _ _ _(Ybd _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem;unfold Yj in Cell;congruence. }
set(y0:=set_var(strlit "target")(ValWord ca)u)in L3.
assert(Target:Ya y0(strlit "target")ca)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:reached Yge s YgiU y0).
{ refine(Yn _ _ _ _ _ _ Site _);rewrite(proj2 init_shape).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Snap))(dec_run _ _ _ _ _ _ Arg Sh)). }
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(y&Delete&L4)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
destruct(YeD _ _ _ _ _ L4)as[(-> &_)|[Bad|(w&Mark&L5)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(YgiX y0 y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca
(YP _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(YgiX y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca
(YP _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c0&d&v' &Q&E&Adr&Mk&F&Tw).
assert(Last:c=YgiT(strlit "increment_nonce") /\x=w)by(refine(lone_call _ _ _ _ _ _ _ L5);exact Logic.I).
destruct Last as(-> & ->).
exists a,b,c0,d;split;[exact(eq_trans A Eq)|split;[|split;[exact(eq_trans E B)|split;[|split;[exact F|split;[exact Tw|]]]]]].
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- cbn in Here;destruct Here as[_ H];congruence.
Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Theorem new_account_nonce {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s:S)c x args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(ow,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
lreach Yge s c x ->YN c(strlit "increment_nonce")args ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here Enter.
destruct(YVU input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_&_&Before&After&_).
destruct(new_nonce_path s x c m ca args(proj1 M)Cm Kind Cell L Here)as
(a&b&c0&v&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E&Target& ->).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Visit:reached YA d p(set_locals ls(dec_clock x))).
{ exact(Yn _ _ _ _ _ _ Rd(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(YNe x c _ _ p ls rt Here Enter))). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c0 bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c0 v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c0 v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YiZQ cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&_).
destruct(YiZP cacheTag c0 v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&_).
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Target in Args;injection Args as<-.
set(e:=set_locals ls(dec_clock x))in*.
assert(Ev:Yl e=Yl v)by exact E.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca Ev Tv Kv)as(Te&Ke).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Visit(proj1 journal_globals_fixed))Jd).
assert(Shaped:amount_shaped e).
{ split;[|split];intros v1 V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v1)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v1)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ e D(Yn _ _ _ _ _ _ Root Visit)v1 V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k d e ca lower bs pl rows n bo arr tx log buf msg fence first
D Work HighLog Root Visit U P Mx Shaped Te Arg(or_intror Ke)Je Floor Late
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ev Pv)).
Qed.
End TrackCache.
End QdT5.

Module QdT6.
 
Import QcXb QcXj Qdr.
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
Import SourceSemantics.
Import Qhh Qya Qbep QeE Qar QkY QY QU QcLF QcLE QIG QcLN Qan QaJ QbT Qab Qai QJ Qcd Qaa QN QdF QG Qaz QcXk QbeS Qbem Qa2 Qjh QjV QAA QmR Qk6 QQ.

Import Qao Qac QjF.
Open Scope N_scope.
 
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4Y(s:S)m c x args:code s=Yi ->Ya s(strlit "cm")m ->
lreach Yge s c x ->YN c(strlit "destroy_storage")args ->Yl x=Yl s.
Proof.
intros C Cm L Here.
assert(In:lreach Yghm s c x).
{ change Yge with(If(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))Yghm panLang.Skip)in L.
destruct(YfS3 _ _ _ _ L)as[(-> &_)|(q&y&Dn&More)];[contradiction Here|].
inversion Dn;subst.
match type of More with lreach(if ?t then _ else _)_ _ _=>destruct t end;[exact More|exfalso;exact(YgA _ _ _ _ _ _ More Here ltac:(vm_compute;reflexivity))]. }
change(Yghm)with(Seq YgiS(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YgiU))in In.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(u&Snap&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(YgiV _ _ _ C Cm Snap)as(Eq&_).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(v&_&_&L3)];[contradiction Here|].
change(lreach(Seq(YgiT(strlit "destroy_storage"))(Seq(YgiT(strlit "mark_account_created"))(YgiT(strlit "increment_nonce"))))(set_var(strlit "target")v u)c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Now|(z&_&L4)]];[contradiction Here| |exfalso;exact(YgA _ _ _ _ _ _ L4 Here ltac:(vm_compute;reflexivity))].
destruct(YfS3 _ _ _ _ Now)as[(_& ->)|(q&y&Dn&_)];[exact Eq|exfalso;inversion Dn].
Qed.
Theorem Yl4Z {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s:S)c x args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(ow,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
lreach Yge s c x ->YN c(strlit "destroy_storage")args ->QJ.entry_call x(strlit "destroy_storage")args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here En e In.
destruct(YVU input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_&_&Before&After&_).
pose proof(Yl4Y s m c x args(proj1 M)Cm L Here)as Fr.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yklf x args p ls rt(proj1 Mx)En)as(-> &a&A).
destruct(Quf.YjVF(set_locals ls(dec_clock x))_ e(proj1 Mx)In ltac:(vm_compute;reflexivity))as(_& ->).
destruct(QmR.pinned_frame cacheTag s(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fr Seed)as(_&item&address&inner&_&_&_&_&Rows&_).
assert(My:mapped(set_locals ls(dec_clock x)))by exact Mx.
exact(Ykli(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a My Rows A).
Qed.
End TrackCache.
End QdT6.

Module QSm.
Import lemmas.
Import asm.
Import HostMemory.
Import QjA QB2 QOL QOk Qef Qiz QU Qan Qag QoY QMb Qa2 Qac QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEh QeC Qhh QDX QPG Qb6 QKq QgZ QeE Qar QY QT Qah Qau QcR QaJ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qcd QhH Qvu QN8 Qaa QaR QN Qaq QdF QG Qaz Qby QmR Qk6 Qas Qux QmE QJk Qj3 QOE Quf QNa QOo QjF QGf QPw Qlk QNc QMc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
 
 
Definition prologue_users:list funname:=[strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "clear_account_preserving_balance";strlit "create_ether";strlit "create_finish";strlit "depth0_prepare";strlit "destroy_account";strlit "destroy_storage";strlit "execute_block";strlit "frame_start";strlit "generic_call";strlit "generic_create";strlit "increment_nonce";strlit "main";strlit "modify_state_commit";strlit "process_checked_system_transaction";strlit "process_create_message";strlit "process_general_purpose_requests";strlit "process_message";strlit "process_message_call";strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals";strlit "run_attempt";strlit "set_account_balance";strlit "set_code";strlit "set_delegation";strlit "start_child";strlit "verify_stateless_new_payload"].
Definition prologue_family:=Eval vm_compute in Yud prologue.
Definition prologue_reach f:=in_list prologue_family f&&negb(in_list prologue_users f).
Example prologue_destroy_table:forallb(Ywg[strlit "move_ether"]YkO prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_destroy_root:Qax.excludes_site YkO prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_destroys {F}(en:state 64 F)ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 136)%w ->Yiw en msg ->cheap_destroys prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(cheap_through[strlit "move_ether"]prologue_reach prologue en prologue_destroy_table prologue_destroy_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Yhsu en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:Ygu).
 
Theorem prologue_destroys buf ws X kb input ctxt s0 k lower en ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydp cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Ya9 start ws ->Step en ->
late_run lower prologue en ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiF en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiF en bs tx anchor fence first recipient) ->
cheap_destroys prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(cheap_through[strlit "move_ether"]prologue_reach prologue en prologue_destroy_table prologue_destroy_root(YP _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb6 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/YiF en block tx anchor fence first key ->
YcL block key \/YiF m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yqh en m _ _ _ _ _ _ Preserve K)]. }

assert(Input:Ydp cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yyp cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YtM j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(transfer_destroys_any input ctxt s0 k ws item inner m lower buf address(Yse tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient
(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End QSm.

Module QdT7.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qhh Qya QQQ Qb6 Qbep QeE QkY QY QU QcLF QcLM QcLN Qan QaJ Qap QbNG Qkb Qsu QQ QbT Qab Qai QJ Qac Qag Qaa QN QkE QdF QG Qae QcLU QcLT QIG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yl4a {ow} input ctxt s0 k lower(d u s z o:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi4Q s ->qbb o ev rec s ->
evaluate(Yge,s)=(None,z) ->qbb o ev rec z/\Yj z ev 112=Yj s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M
(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&_&High&_).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&_).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi42 e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re
(proj1 journal_globals_fixed))Jd)Floor)))).
}
destruct(YeV s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yz)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),
High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia].
}
assert(Ie:qbb o ev rec e).
{ refine(YBZ o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Yghr c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Yghr a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(YgV o f z ev rec F(Yi43 input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yj state ev 112)F:Yj z ev 112=Yj f ev 112).
refine(Yi4N(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi4L(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QdT7.

Module QdT8.
 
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
Import Qhh Qya Qc1e QKx QCe Qbep QeE QkY QY QU QcLF QIG QcLN Qan QaJ QQ QbT Qab Qai QJ QcR8 Qaa QN QdF QG QcR9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yl4b {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(ow,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
YkX s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhQe c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiKD input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(Yib s e z _ _ _ _ _ _ _
(Yib e f z _ _ _ _ _ _ Nonce(Yof f z _ _ _ _ _ _ F))).
assert(Move:YrJ s e bs tx msg fence first).
{ refine(Yp2 s a e _ _ _ _ _(YvF s a _ _ _ _ _ A)_).
refine(Yp2 a b e _ _ _ _ _(proj2 Step)_).
refine(Yp2 b c e _ _ _ _ _(YvF b c _ _ _ _ _ B)_).
exact(Yp2 c v e _ _ _ _ _ Marked(YvF v e _ _ _ _ _ E)).
}
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QdT8.

Module QdT9.
 
Import QcXb QcXj Qdr.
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
Import Qhh Qya Qbep QeE Qar QkY QY QU QcLF QcLE QIG QcLN Qan QaJ QQ QbT Qab Qai QJ Qcd Qaa QN QdF QG Qaz QmR Qk6 QcXk.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yl4c {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(ow,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YVU input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_&_&Before&After&_).
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(YiZQ cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&Ab).
destruct(YiZP cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&Av).
destruct(YiZ4 cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r
D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf&Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Yci s a b bs tx(YdZ s s a bs tx A(Yjj s bs tx))Ab)as Sb.
pose proof(Yci s c v bs tx(YdZ s b c bs tx B Sb)Av)as Sv.
exact(YdZ s f z bs tx F(Yci s e f bs tx(YdZ s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End QdT9.

Module QdTA.
 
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
Import Qhh Qya QQQ Qef Qb6 Qbep QeE QkY QY Qgu QU QcLF QL3 QIG QEF QcLN QQA Qan QaJ QZ Qap Qkb QQ QbT QcN1 Qab Qai QcLS QAe QJ QcNQ Qy3 Qaa QN QkE QdF QG Qae Qaq QC7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yl4d {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(ow,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
(forall a,YB msg 176 a ->memory z a=memory s a) /\
Ybu z bs pl rows n bo arr tx log builder msg fence first/\
Ycb z bs tx msg fence first ca/\Yb6 s z bs tx msg fence first/\
YYK s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:YYK s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Yghr c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Yghr a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi9H input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi3k input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(Ynz f z bs pl rows n bo arr tx log builder msg fence first ca F Tf
(Yb9 e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Yb6 s z bs tx msg fence first).
{ intros owns R.
apply(Ya1 f z _ _ _ _ _ F),N,(Ya1 v e _ _ _ _ _ E),Keep,
(Ya1 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya1 s a _ _ _ _ _ A owns R))).
}
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(Yi3y e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yz)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End QdTA.

Module QdTB.
 
Import Qdr Qux.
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
Import Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU QC7 Qaa QN QkE QG QM6 Qaz Qav QmR Qk6 Qas QcXl. Import QdT7 QdT8 QdT9 QdTA.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


End TrackCache.
End QdTB.

Module QdTC.
 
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
Import Qak QaZ Qbeg QkY Qb3 QcOS QFn QxI Qag Qbo QcN1.

Import QFa QOM QPq QON QQ0 QI0 Qef Qb6 Qtz QT Qah Qda Qci Qjt Qan QbF Qbh QaF QbI QbT QAU Qaf QRz Qni QRA QRB QRw QRC QhH Qvu QdF Qad Qbi QaW.

Import Qdr Qux Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU QC7 Qaa QN QkE QG QM6 Qaz Qav QmR Qk6 Qas QcXl QbeS QbeT Qa2 Qjh QjV Qax Qao QdG Qsz QyW QdT3 QRW QdT5 QdT6 QSm QdT7 QdT8 QdT9 QdTA QdTB QXb Q21 QjF Qlk Quf QJk QcR QB2 Qqy QRj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
 
Local Abbreviation root:=(Yh guestFn_start_child).
Definition body_names:=List.map strlit["destroy_storage";"increment_nonce";"frame_start"].
Definition body_reach:=Eval vm_compute in List.map strlit["state_snapshot";"mark_account_created";"frame_open"]++Yud(Yh guestFn_mark_account_created)++Yud(Yh guestFn_frame_open).
Definition frame_reach:=Eval vm_compute in strlit "frame_exception"::Yud(Yh guestFn_frame_exception).
Example body_closed:forallb(YaG YkO(in_list body_reach))(functions guestAst)=true/\
excludes_site YkO(fun f=>in_list body_names f||in_list body_reach f)root=true.
Proof. vm_compute;split;reflexivity. Qed.
Example frame_closed:forallb(YaG YkO(in_list frame_reach))(functions guestAst)=true/\
excludes_site YkO(fun f=>in_list[strlit "frame_prologue"]f||in_list frame_reach f)(Yh guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma named_one names f:in_list names f=true ->List.In f names.
Proof. unfold in_list;intros H;apply existsb_exists in H as(g&I&E);apply bool_decide_spec in E;now subst f. Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem frame_start_destroys(entry:S):code entry=Yi ->
(forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->cheap_destroys prologue en) ->
cheap_destroys(Yh guestFn_frame_start)entry.
Proof.
intros C Step d At.
destruct(Yop YkO(in_list[strlit "frame_prologue"])(in_list frame_reach)(proj1 frame_closed)(Yh guestFn_frame_start)entry _ d
C(proj2 frame_closed)At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
destruct(named_one _ _ N)as[<-|[]].
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(b=prologue)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity. }
exact(Step _ Ry E d In).
Qed.
Theorem start_child_destroys {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->QJ.entry_call w(strlit "start_child")YfzJ p ls rt ->
cheap_destroys p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhO w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbeg.create_args=Some vs)in A.
cbn[Qbeg.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yju en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9K s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ynz w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb9 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
intros d To.
destruct(Yop YkO(in_list body_names)(in_list body_reach)(proj1 body_closed)root en0 _ d
(proj1 Men)(proj2 body_closed)To ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls1&rt1&N&Lx&Here&En&In).
assert(Want:start_calls c=true).
{ apply(Yw4 _ c f args Here);destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
-  
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Yge s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]].
+exact(Yl4Z cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+exact(new_account_nonce cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+exfalso;exact(YgA _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
assert(f=strlit "frame_start")as ->.
{ destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];[| |reflexivity];exfalso;exact(YgA _ _ _ _ _ _ Lz Here ltac:(vm_compute;reflexivity)). }
clear N Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Yge s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y6Q en0 z).
{ apply Ygho;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yge,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yge Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiP z(strlit "csnap"::YfD)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfD ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl4a input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl4b bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl4d bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl4c cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydp cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKo cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(frame_start_destroys entry(proj1 Mx)_ d In).
intros en1 Pro Eq1.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Visit AtB)Pro)as Vp.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
destruct(Ynz entry en1 bs pl rows n bo arr tx log builder msg fence first ca Eq1 Te Ke)as(T1&K1).
refine(prologue_destroys cacheTag buf ws sel kb input ctxt s0 k lower en1 child m bs pl rows n bo arr tx log msg fence first sender ca
D U P(Yn _ _ _ _ _ _ Root Vp)Work(pinned_frame cacheTag entry en1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq1 Placed)
_ _ Fc(eq_trans(Cells1 _ _)Link)T1 ltac:(rewrite G1;exact JournalE)(eq_trans(Cells1 _ _)Sent)(eq_trans(Cells1 _ _)To2)
(YKX _ _ _ _ _ _ _(YgK entry en1 _ _ _ _ _ sender(Ya1 entry en1 _ _ _ _ _ Eq1)SenderEntry))
(YKX _ _ _ _ _ _ _(or_intror K1))).
+intros r8 t8 Run;pose proof(Ya6 _ _ _ _ _ _ _ _ Vp Body Run)as Low1;lia.
+change(FLOOKUP(globals en1)(strlit "ev")=Some(ValWord child));rewrite G1;exact Act.
Qed.
End TrackCache.
End QdTC.

Module QyO.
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
Import Qux QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx Qk6 Qas QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI QdF QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QmR QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QyW QdT4 QdTC Qo6 QXb Q21 QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Definition handler_names:=[strlit "generic_create"].
Definition creation_names:=[strlit "increment_nonce";strlit "start_child"].
Definition skipped_names:=[strlit "generic_create";strlit "increment_nonce";strlit "start_child"].
Fixpoint clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with[]=>seen|f::rest=>
if in_list seen f||in_list skipped_names f then clean n seen rest else
clean n(f::seen)(ep_callees(match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest)end end.
Definition handler_reach:=Eval vm_compute in clean 4000[](ep_callees(Yff true)++ep_callees(Yff false)++ep_callees YbB).
Example handler_closed:forallb(YaG YkO(in_list handler_reach))(functions guestAst)=true/\
excludes_site YkO(fun f=>in_list handler_names f||in_list handler_reach f)(Yff true)=true/\
excludes_site YkO(fun f=>in_list handler_names f||in_list handler_reach f)(Yff false)=true/\
excludes_site YkO(fun f=>in_list creation_names f||in_list handler_reach f)YbB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_destroys {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->Yl e=Yl a ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys(Yff d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle t To.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ok:excludes_site YkO(fun f=>in_list handler_names f||in_list handler_reach f)(Yff d)=true)
by(destruct d;[exact(proj1(proj2 handler_closed))|exact(proj1(proj2(proj2 handler_closed)))]).
destruct(Yop YkO(in_list handler_names)(in_list handler_reach)(proj1 handler_closed)(Yff d)e _ t
(proj1 Me)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&N&L&Here&Enter&In).
destruct(named_one _ _ N)as[<-|[]].
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbB)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbK _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl43 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl4C input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3z cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdZ a pre en bs tx Eq Spre))].
refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(Yop YkO(in_list creation_names)(in_list handler_reach)(proj1 handler_closed)YbB en _ t
(proj1 Men)(proj2(proj2(proj2 handler_closed)))In ltac:(vm_compute;reflexivity))as(f&c1&x&args1&b&ls1&rt1&N1&L1&Here1&Enter1&In1).
destruct(named_one _ _ N1)as[<-|[<-|[]]].
- exact(creation_nonce_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 b ls1 rt1 L1 Here1 Enter1 t In1).
- destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzJ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_destroys cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 t In1).
Qed.
End TrackCache.
End QyO.

Module QdTD.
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
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(Yff d)h ->Yl h=Yl s ->cheap_destroys(Yff d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjK s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxN s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_destroys(item,(0,address))(YnQ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma creation_covered(d:bool)f k:bodyof f=Yff d ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds Ysd)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(creation_round d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem create_covered:opcode_cheap(strlit "op_create")240.
Proof. apply(creation_covered false);vm_compute;reflexivity. Qed.
Theorem create2_covered:opcode_cheap(strlit "op_create2")245.
Proof. apply(creation_covered true);vm_compute;reflexivity. Qed.
End QdTD.

Module QEu.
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
Import SourceSemantics.
Import extra.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QjA QbVy QbMR QbN6 QGb Qjg QD6 QbVA QbV5 QbXj QDI QbHN Qan QrP QO4 QOs Qa8.

Import QVB Q9v QaB QbY8 QDr QaH Qr2 Qyr QgD Qbn Qbz Qbo QaQ Qc0 QhR QlF Qajw QWc QaA QtM Qlc Qfv QQq Qee QaW Qmw.

Import Q51 QwP Q6e QNC QU QEs Qet QbY QVe Qsu Q7t QRP Q9h QpW QG8 QbP Qcu QeI Qgr Q8u Qni QcRg QcVr QhH Qaz.


Import Qir QbVd Qo2 Qah Qh2 Qx6 Qi7 QwZ Qqy Qad QQ2 QcVn QkP QCx Qw3 Q4o Qfn QTC QbmF QIQ QEl QY QcA Qk3 QDv Qmc Qa6 QVt Qdr Qjl Qhh QHK Qef QPx QaF QbM Qaj QgL QsN QnT Q0U Q7X QZs QoY QWg Q9W Qnx QaI QcXs Q3s Qxg Qb6 Qar QxQ Qb8 QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QAX Qf5 QaC QaU Quo Qrk Qsz QQ QbT Qab Q7W Qai Qaf Qao QJ Qcd Qac Qag QcXJ QcX1 Qaa QN QG Qam QPu QiE Qav Qae QmR Qk6 Qas QcXr QL3 QXq Q9z Qtz QQ6 Q7U QbXm QbXn QbXl QbY9 Qu4 QdF QdB.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YDS {F}(x:state 64 F)tx:=YbY x tx/\Yga x tx.
Lemma Yl4e {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam x bs pl rows n bo arr tx log builder msg fence first ->YDS x tx ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
memaddrs t=memaddrs x ->be t=be x ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->YDS t tx.
Proof.
intros R(Order&St&Cr)Keys Dom Byte Keep.
pose proof R as(hp&_&_&_&H&_&Hi&BT&_).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(YTo x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a ltac:(lia)))as(Cells&Transfer).
split.
- apply(YhD x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.
Lemma Yl4f {F}(x t:state 64 F)tx:YDS x tx ->Yy t=Yy x ->memaddrs t=memaddrs x ->be t=be x ->YDS t tx.
Proof. intros(O&L)A B C;exact(proj2(YgSC x x t tx(n2w 0)(conj eq_refl(conj O L))A B C)). Qed.
Lemma Yl4g {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Ybu x bs pl rows n bo arr tx log builder msg fence first ->YDS x tx.
Proof. intros(_&_&O&L);split;[exact O|split;apply L;cbn[tx_rows List.In];auto 10]. Qed.
Theorem Yl4h input ctxt s0 k(ex ef:S)v lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YDS ex tx ->YDS ef tx.
Proof.
intros D start At U P Time Sponge Gap After RM C Idx Order Addr Mode Run(Fields&Links).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
assert(Finish:Yl ef=Yl z2)by(rewrite Ft1,Ft2,Final;reflexivity).

destruct(YgSL input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen)
as(_&Paid).
destruct(YgSC ex ex en tx msg(conj eq_refl(conj Fields Links))eq_refl eq_refl eq_refl)as(_&Oe&Le).
destruct(YgSC en z en2 tx msg(Paid Oe Le)eq_refl eq_refl eq_refl)as(W&O2&L2').
destruct(YgSD en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2
(proj1 Order)Gap After Me2 Sk Body2 O2 L2')as(V&Rest).
refine(proj2(YgSC ex z2 ef tx msg(conj(eq_trans V W)Rest)
(f_equal(@Yy HostMemory.HostMemory)Finish)(f_equal(@memaddrs 64 _)Finish)(f_equal(@be 64 _)Finish))).
Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Lemma YUT {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof. intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_);exact RM. Qed.
Lemma Yl4i {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YdR x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YDS x tx ->
Ybu x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_&item&address&inner&_&_&_&_&Rows&_)Ix(O&L).
exact(proj1(Y3R x bs pl rows n bo arr tx log buf address msg fence first _ inner Rows Ix O L)).
Qed.
Lemma Yl4j input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys YiM ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
YNp ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(YiM,ex)=(Some(panSem.Return v),ef) ->
Ydp cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YDS ex tx ->YDS ef tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed Lk.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Layout:=fun x:state 64 HostMemory.HostMemory=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(proj2(proj2(Y1A ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\(account_snapshot ex y bs tx/\YDS y tx))Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)))).
{ intros x y E Dom B(Bx&Fx&Snap&Tx);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|split;[exact(Yci ex x y bs tx Snap(Y6d x y bs tx(f_equal fst E)Dom B))|exact(Yl4f x y tx Tx E Dom B)]].
refine(YiTM cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap&Tx);split;[exact(Yi3K x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
assert(Fy:Layout y).
{ refine(YKo cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
split;[exact Fy|split].
2:{ exact(proj2(proj2(YgSF bs pl rows n bo arr tx log builder msg fence first x y hp
(YUT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx)(YUT y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fy)H Dom B
(fun q _=>Keep q)) (proj1 Tx) (proj2 Tx))). }
{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Yci ex x y bs tx Snap
(YiTT x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
}
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiM ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3G input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypa ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdM ex en _ _ eq_refl Idx)Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiW7 cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X
D Sys(Yn _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work
(ex_intro _ target(conj Sponge(conj Order(conj
(conj(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(Yi3 ex en _ _ eq_refl Cache)(YdM ex en _ _ eq_refl Idx)))
(conj eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
refine(conj Lz(conj(Yci ex en z bs tx
(YdZ ex ex en bs tx eq_refl(Yjj ex bs tx))Wz)_)).
exact(Yl4h input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge KeyGap After
(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yi3 ex en _ _ eq_refl Cache)(YdM ex en _ _ eq_refl Idx)
Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body(Yl4f ex en tx Lk eq_refl eq_refl eq_refl)). }
exact(conj W(conj Buf(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End TrackCache.
End QEu.

Module QXR.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qar QT QU QEs Qax Qap QgL QQ Qao QJ QN QcLl Qab Qaa Qac Qag Qam Qpa QAh QbEz QbcL Qae Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QZ QAX Qkd QcLA QaJ QPu Qb3 Qav Qb8 QiE QbT Qrk QPy Qsz QbcO Qxg QxQ Qf5 Q0U.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4k {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No.
}
destruct Shape as(Mark& ->).
destruct(YgcN op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity.
}
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi52 input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnL en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QXR.

Module QdTE.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK Qar QT QU QYd QEs Qbf Qap Qbl QQ QFc Q2H Q8j Qao QJ QN QbcM Qab Qaa Qac Qag QcL6 Qam Qpa QAh QbEz Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QaI QbRK QAX QaJ QPu Qb3 Qav Qb8 QiE Qrk QPy QbRJ QbRI QbRH Qsz QbcO Qxg Qf5 QbcN QcM7 QcM8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4l {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
exact(Yi6k a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QdTE.

Module QdTF.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qar QT QU Qap QG8 QQ Qao QJ QN Qab Qaa Qac Qag Qam Qpa QAh Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QaI QRo QAX Qkd QaJ QPu Qb3 Qav Qb8 QiE QbT Qrk QPy Qsz Qxg QxQ Qf5 QcM9 QVp QPx Qjl QXy QeI QcMA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4m {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
YN site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(YeA op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi6m site=true).
{ unfold Yi6m;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity.
}
destruct(Yi6x _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi6y _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdTF.

Module QdTG.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ Qkh Qbg QT QxD Qr4 QU Qnk QaJ Qap QbEX QFs QrR Qbr Qaj QbNG QVe Qkb Qsu QpW Qsz QQ QbT Qbm Qab Qai Qao QJ Qbw Qaa QXy QaI QN Qb9L QkE QG Qam QcLK. Import Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yl4n {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YHF a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(Yi3v input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgBS input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)Yi3t Yi3u Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdTG.

Module QdTH.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QHR Qar QT QU Qax Qap QgL Qbx QQ Qao QJ QN QbcM Qaa Qaf Qac Qag Qam Qpa QAh QbEz Qae Quo Qai Qa8 QG.
Import SourceSemantics Parameters.
Import extra.
Import QaI QZ QEw QbRK QAX Qkd QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT Qrk QPy QbRJ QbRI QbRH Qsz ReachKey QXn Qxg QxQ Qf5 Qbr QcM9 QPx Qjl QeI QcLK Q7W Q3s QVe QcMC. Import QdTG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4o {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
YcE(before_mark YbX(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yl4n input ctxt s0 k lower a u e e ev rec YbX _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QdTH.

Module QdTI.
 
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
Import QT QN QQ Qap QaI Qr4 QVe Qa3 Qkw QkE QxD.
Import SourceSemantics.
Import Qsz QG Qai Qan QeI Qa8 QU QgL Qaj Qab Qaa QJ QjA Qac Qgr Qjl Qam QbHN QG8 Q7t QpW Qbp QEs Qnk QaU Q9h Qbw QaJ Qbr Qao QY QRo. Import Q61.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yl4p {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
Yi3M(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL o ev rec z/\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3F input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3L input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3J en z ex C Body).
Qed.
Lemma Yl4q {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
Yi3M(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yl4p input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QdTI.

Module QdTJ.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QHR Qar QT QU QYd QEs Qbf Qax Qap QgL Qbl Qbx QG8 QQ Q2H Q8j Q8Z Qao QJ QN QbcM Qab Qaa Qaf QjE Qac Qag Qam Qpa QAh QbEz Qae Qai Qan Qa8 QG.
Import SourceSemantics Parameters.
Import extra.
Import QaI QRo QcL8 QRP QZ QaM QEw QbRK QAX Qkd QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT Qrk QPy QbRJ QbRI QbRH Qsz ReachKey QXn QbcO Qxg QxQ Qf5 Qbr Q0U QbcN QVp. Import QdTI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4r {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
YcE(before_mark YbX(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(Yl4q input ctxt s0 k lower a u e e ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdTJ.

Module QdTK.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLJ Qbg QkP Q3s Qxg QbVz QbtD Qch Qar QxQ QT Qah Qpa Qkd Qax QEN Qce Qan QaJ QZ Qap Qf5 QgL QQb Quo Qsz QQ Qa8 Qab QcMN QcMK Q7W QbdM QA1 QcME QcMD Q5v Q7g Qai Qaf Qao QJ Qac Qag Qaa QN QG Qam Qae.
Import SourceSemantics Parameters.
Import extra.
Import QcMO. Import Q61.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
End Transit.
Theorem Yl4s {ow} input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
reached(YeA op)e(Yi70 op)z ->
YdR z bs pl rows n bo arr tx log builder msg fence first ->
scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi70 op)z(Yi76 op)m ->
Yi7d z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))).
}
destruct(Yi78 op Op)as(_&Spine&_&Check&_).
destruct(YfH _ _ _ _ _(QbtD.sequence_spine_path YqW YhC0 expansion_closed _
Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi7d z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]].
}
assert(T:Yi7d z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi7i z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgI YqW _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi77 in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(YbQ 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi7g z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi7j z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi7j z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YV1 op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(YHF a u e x y YbX _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yl x=Yl z).
{ destruct Op as[->| ->].
- destruct(YgI YqW _ _ _ _ _ _ _ _(reached_root(Yi70 241)z)R Here)as(w&Q&H).
apply(Yi73 _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaT _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp.
}
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi7c input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr
(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi7e z ev bs pl rows n bo arr tx log builder msg fence first en y
(Yi7h z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y5r en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy].
}
apply(Yi7g z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QQb.reached_byte_order _ _ _ _ Rm).
Qed.
End QdTK.

Module QdTL.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QbVy Q3s Qxg QbcN QbVz QbcK QPx QxQ Qb8 QT Qpa Qkd QPy Qax Qb3 QQ4 Qan QaJ Qap QAX Qf5 QbM QaM QgL Q8D Qbl QVe Quo Qrk QRP QpW Qsz QQ QbT Qa8 QR1 Qab QcMC QcMK Q7W QcMF QbdM QcML QVp QcM8 QA1 QcMM QcMG QcMD Q7g QcMO Qai Qaf Qao QJ Qac Qag Qaa QN QG Qd8 Qam QPu QiE Qav.
Import SourceSemantics Parameters.
Import extra.
Import QcMP. Import QdSe QdTH QdTJ QdTE QdTK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4t {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Yad a ev ->reached(YeA op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
exists z,reached(YeA op)e(paid_tail op)z/\lower<=clock z/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yln z x ev msg/\YeP z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgTQ
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk
ltac:(rewrite(Yi71 op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(Ygc2 YqW sender_site YgTQ sender_closed _ _(proj1(Yi78 op Op))
z x site(YP _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yl4s input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(Yn _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi7E op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yy _)En:Yy e=Yy a)as E.
split;[exact(conj(Yer a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yen a e ev E Pb)|exact(proj1(proj1 J))].
}
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yl48 input ctxt s0 k lower a u e e ev rec YbX _ q av D U Saved Site Rd DRun Low Fe Gap Call
(fun y b ls rt R Enter=>Yl4l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)).
}
apply orb_true_iff in W as[W|Al].
- exact(Yl4r input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yl4o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av
D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaT _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi7F op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7Z op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YBE m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(Yp8 prior z x ev msg Cp(Yp8 z m x ev msg C1 C2))
(Yp1 prior z x bs tx msg fence first Reg(Yp1 z m x bs tx msg fence first R1 R2))).
Qed.
End QdTL.

Module QdTM.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QbcO Qxg QbcN QbVz QbcK QbcM QPx QxQ Qb8 QT Qpa QU Qkd QYd QEs Qbf QPy Qax Qb3 Qan QaJ QZ Qap QAX Qf5 QbM QaM QgL Qbl Qrk QRP QcL8 Qsz QG8 QQ QbT Qa8 Qab QcMP QcMK Q7W QcLo QcML QcMI QcMQ Qai Q2H Q8j QbEz Qao QJ Qac Qag Qaa QN QG QAh Qam QPu QiE Qav Qae.
Import SourceSemantics Parameters.
Import extra.
Import QcMR. Import QdTL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4u {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Yad a ev ->reached(YeA op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
exists z,reached(YeA op)e(YgcG op)z/\lower<=clock z/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yln z x ev msg/\YeP z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

destruct(Yl4t input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi71 op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi71 op Op);reflexivity).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(YgcN op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(YaE _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YHi s mid x ev bs tx msg fence first _ Pass).
refine(Yi7r input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _
D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgI YbX _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgJ op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(Yn _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YNe s q _ _ _ l ty H Enter))).
Qed.
End QdTM.

Module QdTN.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhY QbcO Qxg QbcL QPx QbRK Qb8 QT Qpa QU QPy Qax Qb3 QaJ Qap QAX QaF Qf5 QbM QgL Qbl Qrk QQ QQZ Qfv QbRJ QcMI QcMJ QA1 QcMR Qai QbEz Qqn Qao QJ Qac Qag Qaa QN QG QeV QAh Qam QPu QiE Qav.
Import SourceSemantics Parameters.
Import Q7X. Import QdTM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
End PriceReach.
Lemma Yl4v {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Yad a ev ->reached(YeA op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->
YdR x bs pl rows n bo arr tx log builder msg fence first/\
YYk a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

destruct(Yl4u input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YHi a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YHi e mid x ev bs tx msg fence first
(Yi7v op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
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
Import Parameters.
Import extra.
Import alist.
Import QcLJ Qbg QT QU Qnk QaJ Qap QbEX Qbr Qaj QaU QcLK Qkb Qsu QpW Qsz QQ QbT Qab QVg Qai Qao QJ Qaa QXy QaI QN Qb9L QkE QG Qam.
Import SourceSemantics.
Import QcXT. Import QdTG Q61 QdSU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yl4w {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
Y6w(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yl4n input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiYb input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(Ypa o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma Yl4x {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x))) ->
Y6w(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yl3w input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YIF input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdTO.

Module QdTP.
 
Import QaU.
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
Import QT QEs Qnk QcLR QaJ Qap Qbr Qaj Q9h QRo QpW Qsz QQ Qab Qai QcLS Qao QJ Qaa QN QG Qam.
Import SourceSemantics.
Import QcRb. Import QdTI Q61.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yl4y {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
Yi3M(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL o ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yl4q input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4F input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4I input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3J en z ex C Body).
Qed.
End QdTP.

Module QdTQ.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qxg Qef QPx QxQ Qb8 QT Qpa Qkd QPy Qb3 QaJ QZ Qap QbU QAX Qbr QaF Qf5 QbM QVe Quo Qrk Qsz QQ QbT QjE Q7W Q0U QVp QcM8 QcMA Q7X QZs Qai Qaf Qao QJ Qac Qag QcXT QcRb QcRc Qaa QaI QN QG QPu QiE Qav Qae.
Import SourceSemantics Parameters.
Import extra.
Import Q5w. Import QdSe QXR QdTE QdTF QdTN QdTO QdTP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl4z {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
Y6w(before_mark YbX(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yl4w input ctxt s0 k lower a u e o ev rec YbX _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma Yl50 {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
Y6w(before_mark YbX(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(Yl4y input ctxt s0 k lower a u e o ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Yl51 {ow} (o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
Y6w(YeA op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(Yl4k input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeA op)e site x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yl4l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter).
}
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(Yl48 input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here Seeds
x p ls rt r z At Ix Enter Run Fl).
- exact(YiKy _ e o ev rec site args Me Fr Gap Here Seeds
x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yl4x input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yl4v input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);
exact(YKf op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5W _(Yl4m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)).
}

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(Yl50 o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(Yl4z o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QdTQ.

Module QdTR.
 
Import Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Q3s Qxg Qef Qb6 QPx Qar QxQ Qb8 QY QT Qkd Qax Qet Qan QaJ QZ QbU QAX QbY Qbr Qf5 QbM QaC QaU Qrk QRP QpW QQ QbT QjE QbP Qab Q0U QVp Q7g Qai Qao QJ Qac Qag Q8h Q7H Q9C Q5w QDv Qaa QaI QN QG Qad QPu QiE Qav Qae Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QcXn. Import QXR QdTQ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.


End TrackCache.
End QdTR.

Module QdTS.
 
Import Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Q5h Q7r Qef Qb6 QPx Qar QxQ Qb8 QT Qb3 Qet QaJ QbY Qbr QaF Qf5 QbM QaC QaU Qrk QpW QaN QQ QbT QbP Qai Qcu Qao QJ Qcd Qac Qag Q69 QcXn QcXp QDv QaI QN QG Qaz Qkl Qad QiE Qav Qae Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QcXq. Import QdTR.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.


End TrackCache.
End QdTS.

Module QdTT.
 
Import Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qxg Qb6 Qar QxQ Qb8 QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QAX Qf5 QaC QaU Quo Qrk Qsz QQ QbT Qab Q7W Qai Qaf Qao QJ Qcd Qac Qag QcXJ QcX1 Qaa QN QG Qam QPu QiE Qav Qae QmR Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcXr. Import Q61.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl52 {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(YeA 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb6 x fin bs tx msg fence first/\
Ydp cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(YHF a u e x fin YbX _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
assert(Keep:Yb6 inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YiYN X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)).
}
destruct(YiXv input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)_ ws item items
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next&Post) &Snap).
split;[exact(YeL x inner fin _ _ _ _ _(Ya1 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Yci x inner fin bs tx
(YdZ x x inner bs tx eq_refl(Yjj x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QdTT.

Module QdTU.
 
Import QVt Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qhh Qxg QHK Qef Qb6 QPx Qar QxQ Qb8 QT Qnk Qb3 QaJ Qap QaF Qf5 QbM Qaj QaC QgL QaU Qrk Qsz QQ QsN QnT Qab Q0U Q7X QZs Qai Qao QJ Qcd Qac QoY QWg Q9W Qnx Qaa QaI QN QG Qam QiE Qav Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcXs. Import Q61 QXR QdTN.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl53 {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
sender_site site=true ->YN site(strlit "get_account")args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb6 x z bs tx msg fence first/\
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(Yl4k input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yl4v input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YHF a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5X op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
assert(Res:Yb6 x z bs tx msg fence first).
{ intros own R;exact(proj1(YiYO X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix
(or_introl(Ywd bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)).
}
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YLp bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key/\ YeS en bs key \/
Ye2 en tx 8 20 key/\Ye2 en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:Yd5 en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left].
}
left;exact(YfZ en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(Yk3 en bs tx msg fence first key
(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))).
}
destruct(YiTd input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items key rv ws item kb
D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post&Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Yci x en z bs tx(YdZ x x en bs tx eq_refl(Yjj x bs tx))
(Y7c input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)).
}
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QdTU.

Module QdTV.
 
Import Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q5h Q7r Qef Qar QxQ Qb8 QT Qb3 Qet QaJ QbY Qbr QaF Qf5 QbM QaC QaU Qrk QpW QaN QQ QbP Qab Q0U Qai Qcu QJ Qcd Qac Qag QcXq QcXr QcXs QDv QaI QN QG Qaz Qkl Qad QiE Qav Qae Qk6 Qas.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QPN. Import QXR QdTS QdTT QdTU.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.


End TrackCache.
End QdTV.

Module QdTW.
 
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ Qbg QT QU Qnk QaJ Qap QbEX Qbr Qaj QcLK Qkb Qsu Qsz QQ QbT Qbm Qab Qai QcLS Qao QJ Qbw Qy3 Qaa QXy QaI QN Qb9L QkE QG Qam QcNv QcNw. Import QdTG Q61.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yl54 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
YiBp(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yl4n input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YHF a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiBs input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(Ypa o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdTW.

Module QdTX.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcNw Q3s Qxg QxQ Qb8 QT Qpa Qkd QPy Qb3 QaJ QZ Qap QbU QAX Qbr Qf5 Quo Qrk QQ QbT QjE Q7W QVp Qai QcLS Qaf Qao QJ Qbw Qac Qag QcNs Qaa QN QG QPu QiE Qav Qae QRo QpW QY QcNv.
Import SourceSemantics Parameters.
Import extra.
Import QcNx. Import QdTW QdTI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl55 {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
YiBp(before_mark YbX(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yl54 input ctxt s0 k lower a u e o ev rec YbX _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma Yl56 {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
YcE(before_mark YbX(Yh f0))e(Yi3N o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yj z0 ev 112=Yj x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)).
}
refine(Yl4p input ctxt s0 k lower a u e o ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdTX.

Module QdTY.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef QPx QxQ Qb8 QY QT Qb3 QaJ Qap QbU QaF Qf5 QbM Qbq Qrk QRo QpW QQ QjE Q0U QcNx QcM8 QcMA Q7X QcNy QZs Qai Qao QJ Qbw Qac Qag QcNv QcOv Qaa QaI QN QG Qd8 QiE Qav.
Import SourceSemantics Parameters.
Import extra.
Import QcOF QcOw. Import QXR QdTJ QdTX QdTE QdTF QdTN QdSf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl57 {ow} (o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
((base=ev/\off=112) \/(o=e/\YiEF e op ev rec base off site f args)) ->
YcE(YeA op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(Yl4k input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiEG;[exact Fr|exact Mode|].
exact(Yl49 input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yl4l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiEG;[exact Fr|exact Mode|].
exact(Yl4A input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yl4v input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);
exact(YKf op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5W _(Yl4m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)).
}

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(Yl56 o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Yl4r input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiEG;[exact Fr|exact Mode|].
exact(Yl55 o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma Yl58 {ow} base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
evaluate(YeA op,e)=(r,pre) ->YaW r ->
YQD ev base off ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
(base=ev/\off=112) \/YiEF e op ev rec base off site f args) ->
rjbL e ev rec pre/\Yj pre base off=Yj a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Fe).
pose proof(Yer a e ev rec Data Ex)as Se.
pose proof(Yen a e ev Data Pb)as Be.
assert(Ae:Y8 e)by(unfold Y8,YaL in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yj e base off=Yj a base off)by(unfold Yj;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiEE base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(Yn _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(Yl57 e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma Yl59 {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
evaluate(YeA op,e)=(r,pre) ->YaW r ->
rjbL e ev rec pre/\Yj pre ev 112=Yj a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(Yl58 ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow
(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QdTY.

Module QdTZ.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef QxQ Qb8 QT Qau Qb3 QaJ Qap QaF Qf5 QbM Qaj QgL Quo Qrk Qsz QQ Qab Q0U QcMI QcOs Q7X QcMJ QZs QcOt QcOu Qai QJ Qac QcOw Qaa QaI QN QG QiE Qav.
Import SourceSemantics Parameters.
Import extra.
Import QcOx. Import Q61 QXR QdTN QdTY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl5A {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
evaluate(YeA op,e)=(None,pre) ->
YYk a pre ev bs tx msg fence first/\
YdR pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiEB op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(Yl4k input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yl4v input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YHF a u e x z YbX _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(Yn _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5X op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix
(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)))
as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YiE7 start c lower M(Yae _ _ _ D)U P Hit
(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(Yl59 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiE9 c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ylm bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiEC input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YHi a x pre ev bs tx msg fence first(conj Keep Reg)
(YHi x c pre ev bs tx msg fence first Enter
(YHi c z pre ev bs tx msg fence first Pass(Yi7N z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(Yim z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiE8 op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QdTZ.

Module QdTa.
 
Import QdF QgL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef Qb8 QT Qb3 QaJ Qap Qf5 QbM Qaj Qrk QQ Qab QZs QcOx Qai QJ Qac QbfC Qaa QaI QN QG QiE Qav.
Import SourceSemantics Parameters.
Import extra.
Import QOO. Import QdTZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl5B {ow} input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgjH h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yl5A input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))).
}
destruct(YKf 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a pre addr Reg Key))
as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QdTa.

Module QU4.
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
Import QVt Qjl Qhh QHK QaF QgL QsN QnT Q7X QZs QoY QWg Q9W Qnx QcXs QdTN.

Import Qpa QPy Quo Qsz Q7W Qaf QcXJ QcX1 QcXr Q61 Q3s Qxg Qef Qkd Qax Qan QAX Q0U QVp Q7g Q8h Q7H Q9C Q5w QPu QcXn QdTQ QVB Q9v QaB QQ6 Qtz QDr QcA QaH Qr2 Qk3 Qyr QgD Qbn Qag Qbz Qbo QaQ Qc0 QhR Qee QlF Qajw QWc QH6 Qux Qmw QCx Q0T QPx QSF QxQ Qb3 QbU Qbr Qbq QjE Qbw Qvu Qa6 QmR Qk6 Qas Q51 QwP Q6e QNC Qb6 Qb8 QT QU QEs Qnk Qet QaJ QbY Qf5 QbM Qaj QVe Qsu Q7t Qrk QRP Q9h QpW QG8 QbT QbP Qab Qai Qcu Qcd QeI Qgr Qac Q8u Qni QcRg QcVr QhH Qaa QaI Qaz QiE Qav Qar QQ2 QcVn Qdr QkP Qir QbVd Q4o Qo2 QY Qah Qh2 QZ Qap Qx6 QaC QaU QQ Qi7 QwZ Qao QJ QDv Qqy QN QG Qad Qam Qae QL3 QXq Q9z QdF QdB Q7U QbY8 Q69 Q4c QXR QdTU QdTT QdTR QEu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yl5C {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->YDS s tx ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YDS t tx.
Proof.
intros M Ev(D&Slot)Field0 Rs(Floor&Links)Addr Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yam en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycl s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yj en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YgTA en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv
Tables Floor(remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32&High&FloorF&LinksF).
refine(Yl4f fin t tx(conj FloorF LinksF)_ _ _);[exact(f_equal(@Yy _)FrT)|exact(f_equal(@memaddrs 64 F)FrT)|exact(f_equal(@be 64 F)FrT)].
Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Lemma Yl5D {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
sender_site site=true ->YN site(strlit "get_account")args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YDS x tx ->YDS z tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed Lk.
pose proof(Yl4k input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yl4v input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YHF a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5X op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run). }
pose proof(Yl4i cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed Ix Lk)as Tx0.
pose proof(Yel x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tx0)as Ten.
destruct Key as[SeparateKey|New].
- exact(Yl4g z _ _ _ _ _ _ _ _ _ _ _ _(Yi3i input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv
D(Yn _ _ _ _ _ _ Site Rp)U P Ten Arg SeparateKey(proj1 Lay)Run Lz)).
- exact(Yl4g z _ _ _ _ _ _ _ _ _ _ _ _(proj1(YYJ input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv
D(Yn _ _ _ _ _ _ Site Rp)U P Ten Arg
(Yb9 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ eq_refl)New) (proj1 Lay)Run Lz))).
Qed.
Lemma Yl5E {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(YeA 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YDS x tx ->YDS fin tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Lk.
destruct(YHF a u e x fin YbX _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Sen.
pose proof(Yl4i cacheTag inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sen Ien(Yl4f x inner tx Lk eq_refl eq_refl eq_refl))as Ten.
exact(Yl4g fin _ _ _ _ _ _ _ _ _ _ _ _(YgU0 input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _(or_intror Range)Arg Ten)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma prefix_call {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->QPx.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark YbX(Yh f0))h site x ->Q x ->YDS x tx ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
Yaf rv ->Q z/\account_snapshot x z bs tx/\YDS z tx.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(Yl4k input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Lk Enter Eval Good.
destruct(YgI YbX _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter.
}
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
pose proof(YiYt cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix)as(Qz&Sn).
refine(conj Qz(conj Sn _)).
assert(Fnm:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
set(u0:=set_locals ls(dec_clock x))in*.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u0 z _(proj1 Mx)Eval). }
destruct(YrP start u0(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Root Visit))as(amount&Arg&Small).
destruct Ix as((((_&St&_&_) &Lx&_) &Bf&Ga) &_).
destruct(Ypm u0 z ev rec amount rv Mx Fr Gap Ga Bf St Arg Small Eval)as(_&_&_&Keys&_&Lowm).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Be&_).
refine(Yl4e x z _ _ _ _ _ _ _ _ _ _ _ _(YUT cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lx)Lk _ Dom Be _).
- intros g I;apply Keys;cbn in I|-*;tauto.
- intros q End;exact(Lowm q End).
}
assert(Wm:Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
}
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZW s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
pose proof(YiYr cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix)as(Qz&Sn).
refine(conj Qz(conj Sn _)).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fnm:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Look)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))z ex(proj1 Mx)Eval). }
destruct Key as(addr&Arg&_).
destruct R as(aa&ak&RMx&_&E&_).
destruct Ix as((((_&St&_&_) &_) &_) &_).
refine(Yl5C(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 168)addr rv bs pl rows n bo arr tx log builder msg fence first
Mx(proj1(proj1 St))_ _(Ycl x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMx) (Yl4f x(set_locals ls(dec_clock x))tx Lk eq_refl eq_refl eq_refl)Arg Eval).
- split;[apply(Ycf x ev 168 Mx Fr);[lia|reflexivity]|exact(Ybp x ev 168)].
- rewrite E;exact(Ybp x msg 152).
}
pose proof Ix as Qx.
pose proof(Yn _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(Yl51 x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Yb6 x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx/\YDS z tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia].
}
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)].
}
split.
- refine(Yp1 h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell.
}
assert(Seedp:(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ intro Kind.
refine(Y2S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia. }
assert(Names:f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost").
{ destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YQq f W Ne Nw). }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct Names as[->|[[-> ->]|Kind]].
- destruct(Yl53 cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Old)as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
exact(Yl5D input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(Yl52 cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old)as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
exact(Yl5E input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(YiYz cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Seedp Kind))as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
pose proof(Seedp Kind)as Sd.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yl4f x en tx Lk eq_refl eq_refl eq_refl)as Len.
pose proof Enter as(vs&_&Found&_).
destruct Kind as[->| ->].
+assert(Fnm:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Eval). }
destruct Sd as(target&Sponge&So& (Rm&Ca&Id) &Addr&Tg).
exact(Yl4h input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target
D(Yn _ _ _ _ _ _ Site Reach)U P Lz Sponge KeyGap After Rm Ca Id So Addr Tg Eval Len).
+assert(Fnm:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yi3J en z ex(proj1 Mx)Eval). }
exact(Yl4j cacheTag input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Sd Eval
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Old)Len).
Qed.
End TrackCache.
End QU4.

Module QId.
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

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu Qbw QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QOr QaD QlW Qch Qsk QzX QjP Qka QkQ Qqa Qkd Qau QCd QaN QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ Qk6 Qbr QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 QjV Qjh Qel Qbg Qwn QyW QyO QEu QU4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition paid_names:=[strlit "generic_call"].
Definition paid_skipped:=[strlit "generic_call"].
Fixpoint paid_clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with[]=>seen|f::rest=>
if in_list seen f||in_list paid_skipped f then paid_clean n seen rest else
paid_clean n(f::seen)(ep_callees(match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest)end end.
Definition paid_reach:=Eval vm_compute in paid_clean 4000[](ep_callees(Yh guestFn_op_call)++ep_callees(Yh guestFn_op_callcode)).
Example paid_closed:forallb(YaG YkO(in_list paid_reach))(functions guestAst)=true/\
excludes_site YkO(fun f=>in_list paid_names f||in_list paid_reach f)(Yh guestFn_op_call)=true/\
excludes_site YkO(fun f=>in_list paid_names f||in_list paid_reach f)(Yh guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(YnZ[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Definition arm(p:prog 64):=match p with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition rest(p:prog 64):=match p with Seq _ b=>b|_=>panLang.Skip end.
Definition cond(p:prog 64):=match p with Seq(If g _ _)_=>g|_=>Var Local(strlit "x")end.
Example paid_cut:prefix_target YbX[](Yh guestFn_op_call)=Some YRq/\prefix_target YbX[](Yh guestFn_op_callcode)=Some YRr/\
free(before_mark YbX(Yh guestFn_op_call))=true/\free(before_mark YbX(Yh guestFn_op_callcode))=true/\
YRq=Seq(If(cond YRq)(arm YRq)YuT)(rest YRq) /\YRr=Seq(If(cond YRr)(arm YRr)cc_pay)(rest YRr) /\
free(arm YRq)=true/\free(arm YRr)=true/\free(rest YRq)=true/\free(rest YRr)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sat_reader:arithmetic_reader 5(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma free_out(p:prog 64)(s:S)q x:free p=true ->lreach p s q x ->generic_only q=true ->False.
Proof. intros O L Q;pose proof(Y9q generic_only generic_only q(Y9r generic_only generic_only p s q x O L));congruence. Qed.
Lemma sat_walk k sh a b(e:S)q x:code e=Yi ->lreach(DecCall k sh(strlit "sat_word")a b)e q x ->generic_only q=true ->
exists u,lreach b u q x/\Yy u=Yy e/\code u=Yi/\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Ce L Q;destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&_&Next)].
- vm_compute in Q;discriminate Q.
- destruct(YBi _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz&Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
eexists;split;[exact Next|].
split;[unfold Yy;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Lemma pay_walk pay(v:S)c x args b ls rt:(pay=cc_pay \/pay=YuT) ->code v=Yi ->lreach pay v c x ->YN c(strlit "generic_call")args ->
QJ.entry_call x(strlit "generic_call")args b ls rt ->
b=Yh guestFn_generic_call/\Yy x=Yy v/\YEh v(set_locals ls(dec_clock x)).
Proof.
intros Pay C L Here Entry.
pose proof(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Sh:Yg0J pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1&L1&M1&C1&Slots1).
rewrite E2 in L1;destruct(sat_walk _ _ _ _ _ _ _ C1 L1 Q)as(e2&L2&M2&C2&Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3&L3&M3&C3&Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4&L4&M4&C4&Slots4).
rewrite E5 in L4;pose proof(fun H=>lone_call _ _ _ _ _ _ H L4)as Lone;destruct(Lone Logic.I)as(-> & ->);clear Lone.
cbn[YN]in Here;destruct Here as(_& <-).
pose proof Entry as(vs&Eval&Look&_);rewrite C4 in Look.
split;[exact(Yaod _ _ _ _ Look)|].
split;[rewrite M4,M3,M2,M1;reflexivity|].
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YS4 \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yg0G _ _ _ _ _ _ A3 A4 Eval Look)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite<-(f_equal fst M4:memory e4=memory v).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm.
Qed.
Lemma paid_site op(h:S)c x args b ls rt:(op=241 \/op=242) ->mapped h ->lreach(Yh(Yaz op))h c x ->YN c(strlit "generic_call")args ->
QJ.entry_call x(strlit "generic_call")args b ls rt ->
b=Yh guestFn_generic_call/\exists tgt v pre,caller_path YbX tgt v(Yh(Yaz op))h/\
evaluate(before_mark YbX(Yh(Yaz op)),h)=(None,pre) /\Yy pre=Yy v/\Yy x=Yy v/\
YEh v(set_locals ls(dec_clock x)).
Proof.
intros Op M L Here Entry.
pose proof(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
destruct paid_cut as(T1&T2&F1&F2&S1&S2&A1&A2&R1&R2).
assert(Sh:exists tgt pay,prefix_target YbX[](Yh(Yaz op))=Some tgt/\free(before_mark YbX(Yh(Yaz op)))=true/\
tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true/\free(rest tgt)=true/\(pay=cc_pay \/pay=YuT)).
{ destruct Op as[->| ->];[exists YRq,YuT|exists YRr,cc_pay];repeat split;auto. }
destruct Sh as(tgt&pay&T&F&E&A&R&Pay).
destruct(cut_state generic_only YbX(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)
as(v&pre&Lv&Path&Rv&Run&Same).
pose proof(YP _ _(proj1 M)_ _ Rv)as Cv.
assert(Lp:lreach pay v c x).
{ rewrite E in Lv;destruct(YeD _ _ _ _ _ Lv)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
- exfalso;exact(free_out _ _ _ _ R In Q). }
destruct(pay_walk pay v c x args b ls rt Pay Cv Lp Here Entry)as(B&Mx&Ad).
split;[exact B|exists tgt,v,pre;repeat split;assumption].
Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Lemma paid_links_prefix(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)f0 pre r:
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay h ev rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad h ev ->Y8 h ->Layout h ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->QPx.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark YbX(Yh f0))h site x ->YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YDS x tx ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qdr.account_snapshot x z bs tx/\YDS z tx) ->YDS h tx ->
evaluate(before_mark YbX(Yh f0),h)=(r,pre) ->YaW r ->
rjbL h ev rec pre/\Layout pre/\Qdr.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88/\YDS pre tx.
Proof.
intros Layout Kind M Fr Gap St Before After Buf Arena Seed Wr Lk0 Run Flow.
destruct(YiYn h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>(Layout x/\Ypg h x ev) /\(Qdr.account_snapshot h x bs tx/\YDS x tx)).
assert(Move:forall x y,Yo2 x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap&Lk);split.
- split;[exact(Yyp cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(Gl&Dom&Byte&Low).
split.
2:{ refine(Yl4e x y _ _ _ _ _ _ _ _ _ _ _ _(YUT cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L)Lk _ Dom Byte Low).
intros g _;now rewrite Gl. }
exact(Yci h x y bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ykx h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y8 pre) /\
record_words h pre rec).
{ refine(YgZT h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap&Lk) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Lk Enter Body Good)
as((((Wz&ExtZ) &BGz) &RecZ) &Next&LkZ).
exact(conj(conj(conj Wz(conj ExtZ(conj(Yci h x z bs tx Snap Next)LkZ)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(conj(Yjj h bs tx)Lk0)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap&Lk) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap(conj Word Lk)))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
Theorem paid_destroys {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh(Yaz op))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let builder:=BuilderKeyBuffer buf in
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YDS s tx ->
(forall g sp sender recipient,
reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
cheap_destroys Ybn g) ->
cheap_destroys(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YUT cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site YkO(fun f=>in_list paid_names f||in_list paid_reach f)(Yh f0)=true)
by(destruct Kind as[->| ->];[exact(proj1(proj2 paid_closed))|exact(proj2(proj2 paid_closed))]).
destruct(Yop YkO(in_list paid_names)(in_list paid_reach)(proj1 paid_closed)(Yh f0)h _ t
(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|[]].
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbX(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yer s h1 ev rec MG1 Ex)Before After
(Yen s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yl4f s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl5A input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl4i cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl5B input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.

assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YXM h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yer pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyp cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QId.

Module QHM.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Definition more_users(l:list funname):list funname:=List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)).
 
Definition storage_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "destroy_storage"].
Definition safe f:=negb(in_list storage_users f).
Example safe_closed:forallb(YaG YkO safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cheap_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site YkO(fun f=>named names f||safe f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys root s.
Proof.
intros C O All e At.
destruct(Yop YkO(named names)safe safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma open_geometry(s opened entry:S)m K ev rec child cr:
mapped s ->Y8 s ->Ybh s ->YH ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Ya s(strlit "msg")m ->Ya s(strlit "kind")K ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YIK cr a ->memory entry a=memory opened a) ->
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\
Yj entry child 112=panSem.Word m/\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,Yo s hp ->Yo entry hp) /\
Yd7(w2n cr)(globals entry) /\YgM entry child(cr+n2w 103)%w.
Proof.
intros M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Em Fr Ev Prev Ptr Room Before Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaL s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yqb s)by(exists rec;exact Prev).
pose proof(YGi s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)Open)as CodeRoom.
destruct(Y5c s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c& [= <-] &Child&_).
pose proof(YGM s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YTp s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open Post)
as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
destruct(YS1 s opened ev K m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom(Ybp s m 40)(Ybp s m 48)Open)
as(ch&Preserve& [= <-] &_&Cut&Cell&_).
destruct(YUN s opened ev K m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho&Heap&_).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj High(conj _ _))))))).
- unfold Yj;rewrite Above;[exact Cell|rewrite Yq by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i&I& ->);rewrite Yq in A by lia;lia].
- split.
2:{ split.
- destruct(YbV2 s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open)
as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite G;exists fp0,sp0;auto.
- destruct(YfTK s opened ev K m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_&_&_&_&Ceiling&_);exact Ceiling)Open)
as(ch&cr0& [= <-] &_&C0&_&_&Fresh).
rewrite Cur in C0;injection C0 as<-.
apply(Ytv opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i&I& ->);rewrite !Yq in Later by lia;lia. }
intros q H;unfold Yo in*;rewrite Hp in H;injection H as<-;rewrite G;exact Ho.
Qed.
Lemma entry_tables(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first:
mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
evaluate(Yh guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first ->
Ym1 pre entry bs tx msg fence first/\
Ybu entry bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R&Ix&Fld&Links).
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(Yap key _ C(Yh guestFn_frame_open,pre) (proj1 M)Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Yr0 pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(YiS pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[QaW.tx_rows List.In];tauto.
- split;[exact Tables|].
+assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite G,(YbG _ _(Ybx _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.

Lemma frame_start_cheap(entry:S):code entry=Yi ->
(forall p,reached YjW entry prologue p ->Yl p=Yl entry ->cheap_destroys prologue p) ->cheap_destroys YjW entry.
Proof.
intros C All.
refine(cheap_lexical[strlit "frame_prologue"]YjW entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
 
Definition open_facts(z x:S)m child:=
mapped x/\YF x child/\YH child/\Yj x child 112=panSem.Word m/\
(forall a,w2n m<=w2n a ->memory x a=memory z a) /\(forall a,w2n a<scratchStart ->memory x a=memory z a) /\
(forall hp,Yo z hp ->Yo x hp) /\
exists op opened,Yl op=Yl z/\mapped op/\evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) /\globals x=globals opened.
Theorem open_cheap(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfE z prologue p ->open_facts z p m child ->cheap_destroys prologue p) ->cheap_destroys YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(cheap_lexical[strlit "frame_start"]YfE z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YjW)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_cheap;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Lemma quad_same(D:word 64->Prop)(f g:word 64->word_lab 64)a st1 st2:(forall j,j<4 ->g(a+n2w(8*j))%w=f(a+n2w(8*j))%w) ->
mem_load(Comb[One;One;One;One])a D g st1=mem_load(Comb[One;One;One;One])a D f st2.
Proof.
intros H.
assert(E0:g a=f a)by(pose proof(H 0 ltac:(lia))as Z;change(8*0)with 0 in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact Z).
pose proof(H 1 ltac:(lia))as E1;pose proof(H 2 ltac:(lia))as E2;pose proof(H 3 ltac:(lia))as E3.
change(8*1)with 8 in E1;change(8*2)with 16 in E2;change(8*3)with 24 in E3.
assert(A2:(a+n2w 8+n2w 8)%w=(a+n2w 16)%w)by(rewrite<-WORD_ADD_ASSOC;reflexivity).
assert(A3:(a+n2w 16+n2w 8)%w=(a+n2w 24)%w)by(rewrite<-WORD_ADD_ASSOC;reflexivity).
assert(Quad:forall st h,mem_load(Comb[One;One;One;One])a D h st=
if classical_dec(pred_set.IN a D)then if classical_dec(pred_set.IN(a+n2w 8)%w D)then if classical_dec(pred_set.IN(a+n2w 16)%w D)then if classical_dec(pred_set.IN(a+n2w 24)%w D)then
Some(RStruct[Val(h a);Val(h(a+n2w 8)%w);Val(h(a+n2w 16)%w);Val(h(a+n2w 24)%w)])else None else None else None else None).
{ intros st h;unfold mem_load.
assert(B:(bytes_in_word*n2w 1)%w=(n2w 8:word 64))by reflexivity.
destruct(List.length st);cbn[mem_load_f size_of_sh_with_ctxt];rewrite ?B,?A2,?A3;repeat destruct(classical_dec _);reflexivity. }
now rewrite !Quad,E0,E1,E2,E3.
Qed.
 
Theorem open_quiet_cheap(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->Yiw z m ->cheap_destroys YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
refine(quiet_prologue_destroys p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yg1P p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yj in*;rewrite Upper;[exact Flag|rewrite Yq by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
 
Section Pins.
Context(cacheTag:Ygu).
Theorem open_site_cheap ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YfE z ->late_run lower YfE z ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
cheap_destroys YfE z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb6 z p bs tx msg fence first).
{ exact(YeL z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydp cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKo cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
exact(prologue_destroys cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient
D U P(Yn _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te
ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To)
(YKX _ _ _ _ _ _ _(YgK z p _ _ _ _ _ sender Pass Sender))
(YKX _ _ _ _ _ _ _(YgK z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End QHM.

Module Q37.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qs3.child_msg_site.
 
Lemma lexical_marker(s x:S)k f g q c a h:
code s=Yi ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->f<>h ->
lreach(DecCall k One f[]q)s c x ->YN c h a ->
exists v z,FLOOKUP(globals s)g=Some v/\z=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\lreach q z c x/\reached(DecCall k One f[]q)s q z.
Proof.
intros C Fn Ne L Here.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E _];congruence. }
assert(Step:reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)z)))by
exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
eexists _,_;split;[exact E|split;[reflexivity|split;[exact Tail|exact Step]]].
Qed.
Definition message_tail:prog 64:=match snd YxF with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition data_exp:exp 64:=match snd YxF with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example message_shape:snd YxF=Dec(strlit "call_data")One data_exp message_tail/\
message_tail=DecCall(strlit "child_mark")One(strlit "scratch_mark")[](DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]message_site) /\
hasc(strlit "start_child")YUt=false/\hasc(strlit "start_child")YEG=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem generic_walk(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybn s c x ->YN c(strlit "start_child")a ->
exists v,reached Ybn s message_site v/\lreach message_site v c x/\YAS YgNN s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YUt(snd YxF))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoz _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxF)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlP _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEG=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybk key YEG Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Lemma message_slot(m:word 64)i:ordinaryDomain m ->w2n m+176<=2965299200 ->i<176 ->i mod 8=0 ->ordinaryDomain(m+n2w i)%w.
Proof.
intros Dm Hi Fit Mod;pose proof(YLF m Dm)as Al;apply aligned_iff in Al;change(w2n m mod 8=0)in Al.
assert(Low:2701131776<=w2n m).
{ apply pan_globalsProof.in_addresses in Dm as(j&E&B);change(j<3888119741)in B;change(m=(n2w sourceBase+n2w j*n2w 8)%w)in E.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(2701131776<=(2701131776+j*8)mod 18446744073709551616);rewrite N.mod_small by lia;lia. }
pose proof(Yq m i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
apply pan_globalsProof.in_addresses;exists((w2n m+i-sourceBase)/8);split.
- change((m+n2w i)%w=(n2w sourceBase+n2w((w2n m+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(m+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n m+i-2701131776)/8<3888119741);lia.
Qed.
Theorem message_walk(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->
lreach message_site v c x ->YN c(strlit "start_child")a ->
exists m,reached message_site v c x/\c=panLang.Call(Some(None,None))(strlit "start_child")a/\
a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] /\
Ya x(strlit "cm")m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals x=globals v|+ (strlit "scratch_ptr",ValWord m) /\
transfer_arguments v x m/\(Yl7 v ->Yiw x m) /\(memaddrs x m/\memaddrs x(m+n2w 136)%w) /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory x q=memory v q).
Proof.
intros M E Sp Fp Ord Side Fr L Here.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qs3.child_msg_site,Ybn in L;rewrite Yaox in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YP7 en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
destruct(YVK en t fp sp gas bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
destruct(Yd58 en t ev fp sp gas bank(ValWord m) (proj1 M)E Sp Fp Ord Side ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)
as(m1& [= <-] &Valid&_).
pose proof(YgNM v t vs ls rt fp sp gas bank m(proj1 M)Args Fn Sp Fp Ord Typed Body)as Addr.
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
destruct Here as[_<-].
exists m;split;[exact Visit|split;[reflexivity|split;[reflexivity|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
refine(conj Low(conj High(conj Globals(conj Addr(conj _(conj _ _)))))).
- intro Q;exact(YdF1 v t vs ls rt fp sp gas bank m(proj1 M)Q Args Fn Sp Fp Ord Typed Body).
- assert(Dt:memaddrs t=ordinaryDomain).
{ destruct(evaluate_invariants _ _ _ _ Body)as(Dx&_);rewrite Dx;exact(proj2 M). }
split;[change(memaddrs t m);rewrite Dt,<-(proj2 M);exact Valid|].
change(memaddrs t(m+n2w 136)%w);rewrite Dt;apply message_slot;[rewrite<-(proj2 M);exact Valid|lia|lia|reflexivity].
- intros q H;apply Outside;unfold Yxa;lia.
Qed.
End Q37.

Module QD7.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM Q37.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qs3.child_msg_site.
 
Lemma low_frame cacheTag(x z:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
memaddrs z=memaddrs x ->be z=be x ->(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals x)key) ->
(forall a,w2n a<scratchStart ->memory z a=memory x a) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybu x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yb6 x z bs tx msg fence first.
Proof.
intros D B G Low Before After(R&Ix&Fld&Links)Bundle.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yx5 ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I. }
assert(L:forall a,w2n a+8<=scratchStart ->memory z a=memory x a)by(intros;apply Low;lia).
assert(Hz:Yo z hp)by(unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr).
assert(Frame:table_heap_frame x z hp hp).
{ constructor.
- exact Ptr.
- exact Hz.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
split;[exact(Yr0 x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|split].
- refine(YKo cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Hz Al
(conj(N.le_refl _)Lim)D B _ Before After _ Bundle).
+intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I.
+intros q _ Bound0;apply Low;lia.
- intros owns Rt;exact(YiS x z _ _ _ _ _ _ Rt D B K L).
Qed.
 
Lemma child_binding_call(x:S)a b ls rt m:mapped x ->Ya x(strlit "cm")m ->
a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] ->
QJ.entry_call x(strlit "start_child")a b ls rt ->
b=child_body/\Ya(set_locals ls(dec_clock x))(strlit "cm")m/\Ya(set_locals ls(dec_clock x))(strlit "kind")(n2w 1) /\YiP(set_locals ls(dec_clock x))YfD.
Proof.
intros M Cm ->Enter.
pose proof Enter as(vs&Args&Look&_).
split;[rewrite(Qci.entry_body x _ _ _ _ _(proj1 M)Enter);reflexivity|].
pose proof(Yb6H x vs b ls rt(proj1 M)Look)as Sc.
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Cm in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yb6G in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Sc]].
Qed.
Lemma prelude_no_call(e x:S)c f a:Ya e(strlit "kind")(n2w 1) ->lreach Yge(Yju e)c x ->YN c f a ->False.
Proof.
intros K L Here.
assert(V:eval(Yju e)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))).
{ unfold Yju;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Q:forall q u,lreach Yge(Yju e)q u ->(q=Yge \/q=panLang.Skip) /\u=Yju e).
{ intros q u R;induction R as[|p v q u R IH Down];[auto|].
destruct IH as[[->| ->] ->];[|inversion Down].
inversion Down;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |-_=>
assert(w=n2w 0)as ->by(cbn[eval]in H,V;rewrite V in H;cbn in H;injection H as<-;reflexivity)end.
right;reflexivity. }
destruct(Q c x L)as([-> | ->] &_);contradiction Here.
Qed.
Lemma start_one(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfE(Yju e) ->cheap_destroys YfE(Yju e)) ->cheap_destroys child_body e.
Proof.
intros C K All.
refine(cheap_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yw4 _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap2 e K))in Run;injection Run as<-.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
 
Definition generic_open(g z:S)m ev rec:=
mapped z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 1) /\YiP z(strlit "csnap"::YfD) /\
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Y8 z/\Ybh z/\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\w2n m+176<=dimword 64/\w2n m<=w2n ev/\
memaddrs z(m+n2w 136)%w/\(Yl7 g ->Yiw z m) /\transfer_arguments g z m/\
(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals g)key) /\
(forall q,w2n q<scratchStart ->memory z q=memory g q).
Theorem generic_cheap(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
(forall z m,reached Ybn g YfE z ->generic_open g z m ev rec ->cheap_destroys YfE z) ->
cheap_destroys Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(cheap_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbK _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yju e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yju e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yju e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YLF;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbI;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF0 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNN;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
 
Theorem generic_quiet_cheap(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Yl7 g ->cheap_destroys Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_cheap z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
 
Section Pins.
Context(cacheTag:Ygu).
Theorem generic_paid_cheap ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn g ->late_run lower Ybn g ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ydp cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
cheap_destroys Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_cheap cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgK g z _ _ _ _ _ sender Pass Sender)(YgK g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End QD7.

Module QZx.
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
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->(op=241 \/op=242) ->
reached YA s(Yh(Yaz op))h ->Yl h=Yl s ->cheap_destroys(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_destroys(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(Yl4g s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_cheap(item,(0,address))ws kb(YnQ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma paid_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_cheap f k.
Proof.
intros Op B;unfold opcode_cheap,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds Ysd)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem call_covered:opcode_cheap(strlit "op_call")241.
Proof. apply(paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem callcode_covered:opcode_cheap(strlit "op_callcode")242.
Proof. apply(paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End QZx.

Module Q2k.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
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
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr Qk5 QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition quiet_op(b:bool):N:=if b then 244 else 250.
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
Definition quiet_tail b:prog 64:=match prefix_target Yg6[](quiet_body b)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example Yl5F b:
prefix_target Yg6[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yot(quiet_op b))))(quiet_tail b)) /\
hasc(strlit "generic_call")(quiet_tail b)=false/\
excludes_site(YnZ[strlit "generic_call"])(fun _=>true)(YdK(quiet_body b))=true/\
excludes_site YkO(fun f=>named[strlit "generic_call"]f||safe f)(quiet_body b)=true/\
keeps_key(strlit "cur_cont")YmA(YdK(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_site b(h x:S)c a:lreach(quiet_body b)h c x ->YN c(strlit "generic_call")a ->
a=fst(Ykw(Yot(quiet_op b))) /\exists pre,evaluate(YdK(quiet_body b),h)=(None,pre) /\Yy pre=Yy x.
Proof.
intros L Here.
destruct(Yl5F b)as(Cut&N1&Fr&_).
destruct(cut_state(YnZ[strlit "generic_call"])Yg6 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr
(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(YgU _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(YgA _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem quiet_round b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(quiet_body b)h ->Yl h=Yl s ->cheap_destroys(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yer x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeV h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl5F b)as(_&_&_&Ok&Kc).
refine(cheap_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Yv4 input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(YdK(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Yl7 g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFS(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_cheap g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(YeE input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma quiet_covered b f k:bodyof f=quiet_body b ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds Ysd)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem delegatecall_covered:opcode_cheap(strlit "op_delegatecall")244.
Proof. apply(quiet_covered true);vm_compute;reflexivity. Qed.
Theorem staticcall_covered:opcode_cheap(strlit "op_staticcall")250.
Proof. apply(quiet_covered false);vm_compute;reflexivity. Qed.
End Q2k.

Module QdTb.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat.
Open Scope N_scope.

 
Theorem Yl5G {F} charge g body(inv:state 64 F ->N ->Prop)price
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall j,source_work charge body(dec_clock s)=Some j ->
match r with
|None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ charge(While g body)+j+m<=n
|_=>j<=n+price end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=charge(While g body) +price+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as next.
destruct(YaN charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;lia].
all:destruct next as(m&smaller&next&Paid);
destruct(YaN charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;lia.
Qed.
End QdTb.

Module QdTc.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qnj Qhm Qe5 QaK QaDg QaJz QaDe QaO Qjr.
Import extra.

Import QaKC QaKD QLk QaDf Qc9 Qat QLr QdLc QdLT QG QGz QhL QFK Qlo QaJF Qi0 Qc7 QaE Qa4 QdTb.
Definition spare {F}(s:state 64 F):N:=
match FLOOKUP(globals s)(strlit "heap_ptr")with Some(Val(Word w))=>2952790016-w2n w|_=>0 end.
Definition Yl5H:N:=10000.
Definition Yl5I {F}(s:state 64 F)frames:=(4+Yl5H)*possible_pops frames+20*spare s.
Definition Yl5J:=4+YkVv+(4+Yl5H)*YcBx+20*2952790016.
Section Up.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Price:Yb2 root start YpY YkVv.
Hypothesis Paid:forall(st u:state 64 F)hp fp sp next j,
mapped st ->YaL st hp fp sp ->YbI hp fp sp ->
evaluate(YpY,st)=(None,u) ->source_work YI YpY st=Some j ->
YaL u next fp sp ->j+20*w2n hp<=Yl5H+20*w2n next.
Theorem Yl5K(s t:state 64 F)fs limit r k:reached root start(While Ykk YpY)s ->
mapped s ->YcD9 s fs limit ->evaluate(While Ykk YpY,s)=(r,t) ->
r<>Some TimeOut ->source_work YI(While Ykk YpY)s=Some k ->k<=Yl5J.
Proof.
intros At M Start E NT W.
assert(Cap:possible_pops fs<=YcBx).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(YbiE _ _ _ Stack)as Count;change(possible_pops fs<=1+(33806089704+39-low)/40)in Count.
change(possible_pops fs<=1+(33806089704+39-YcBv)/40).
destruct O as(_&_&B&_).
assert(YcBv<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(33806089704+39-low)/40<=(33806089704+39-YcBv)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>reached root start(While Ykk YpY)st/\mapped st/\exists frames,YcD9 st frames limit/\n=Yl5I st frames).
set(price:=YkVv).
assert(B:k<=YI(While Ykk YpY)+price+Yl5I s fs).
{ eapply(Yl5G YI Ykk YpY inv price);
[|exact(conj At(conj M(ex_intro _ fs(conj Start eq_refl))))|exact E|exact NT|exact W].
intros st n v out u(As&Ms&frames&Ready& ->)G Nz Clock Run Good j J.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold Ykk,Yx8 in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- pose proof(Price(dec_clock st)out u j(reached_child _ _ _ _ _ _ As(while_body_run Ykk YpY st v G Nz ltac:(lia)))Ms Run Good J)as Last.
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try solve[unfold price;lia];try solve[exfalso;exact(Yb1F YpY eq_refl F _ _ Run)].
pose proof(Ybi9(dec_clock st)u Ms Run)as Dom.
change(Ya st YbJ q)in Top;change(YMq st "top"<33806089704)in Dom;
unfold YMq in Dom;fold YbJ in Dom;rewrite(Yv9 w2n _ _ _ Top)in Dom.
destruct(YcD8(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)
as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
pose proof(Paid(dec_clock st)u hp fp sp next j Ms P O Run J Ptr)as A.
assert(Pay:4+j+Yl5I u tail<=Yl5I st(q::tail)).
{ unfold Yl5I,spare;rewrite(proj1 P),(proj1 Ptr).
cbn[possible_pops];apply N.ltb_lt in Dom;match goal with|-context[N.ltb ?a ?b]=>change(N.ltb a b)with(N.ltb a 33806089704)end;rewrite Dom.
pose proof(proj1(proj2 O))as Hi;pose proof(proj1(proj2 Ord))as Hi'.
change(w2n hp<=2952790016)in Hi;change(w2n next<=2952790016)in Hi'.
unfold Yl5H in*;clear -Hi Hi' A. cbn[ValWord];lia. }
exists(Yl5I u tail);split;[lia|split;[|exact Pay]].
split;[exact(reached_child _ _ _ _ _ _ As(while_next_run Ykk YpY st v None u G Nz ltac:(lia)Run(or_introl eq_refl)))|].
split;[exact(YQ _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YI(While Ykk YpY))with 4 in B;unfold price,Yl5I in B;unfold Yl5J.
assert(U:spare s<=2952790016)by(unfold spare;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x end;lia).
unfold Yl5H in*;lia.
Qed.
End Up.
End QdTc.

Module QdTd.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QdNz QxB QkJ Qul.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import Qk7 QaO.
Definition Yl5L(vs:list(panSem.v 64)):=match vs with
| [_;panSem.Val(Word a);_;panSem.Val(Word b)]=>800+20*(w2n a+w2n b)
|_=>0 end.
Theorem Yl5M F:spec_ok F(strlit "nibbles_concat") (priced Yl5L(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_nibbles_concat));[tables;[exact(Y0w F)|exact(Y9Q F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|p[|[[a]|?|? ?] [|q[|[[b]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
cbn[Yl5L]in Hx,Hr.
unfold guestFn_nibbles_concat;walk.
all:unfold after,YiE in*;first[apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Import QaDN Qav Qae.
Open Scope fmap_scope.
Definition Yl5N:= [strlit "a";strlit "al";strlit "b";strlit "bl"].
Lemma Yl5O:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Yl5P {F} (s t:state 64 F)hp fp sp(p a q b:word 64)v k:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
locals s=FEMPTY|++ZIP(Yl5N,[ValWord p;ValWord a;ValWord q;ValWord b]) ->
evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
source_work YI(Yh guestFn_nibbles_concat)s=Some k ->
exists next,YaL t next fp sp/\YbI next fp sp/\w2n hp<=w2n next/\
k+20*w2n hp<=800+20*w2n next.
Proof.
intros M P O L E W.
assert(A:Ya s(strlit "al")a)by(unfold Ya;rewrite L;reflexivity).
assert(B:Ya s(strlit "bl")b)by(unfold Ya;rewrite L;reflexivity).
destruct(YbhL _ _ _ _ _ M A B E)as[U V].
change(w2n a<=33806089704+31)in U;change(w2n b<=33806089704+31)in V.
destruct(Yb8d s t hp fp sp(w2n a) (w2n b)v(proj1 M)P O
ltac:(rewrite n2w_w2n;exact A)ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n a+w2n b+32<18446744073709551616);lia)E)as(_&T&Ot&Grow&_).
set(n:=800+20*(w2n a+w2n b)).
pose proof(Yl5M F _ _ _ Yl5O s
{|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}
[ValWord p;ValWord a;ValWord q;ValWord b] (fun j=>j<=n) (fun _ _ j=>j<=n)
M ltac:(split;[reflexivity|intros;reflexivity])L eq_refl
ltac:(split;[intros j H;exact H|intros x y j H _;exact H])_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(w&_&K). unfold n in K. eexists;split;[exact T|split;[exact Ot|lia]].
Qed.
End QdTd.

Module QdTe.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QdNz QxB QkJ Qul.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import Qk7 QaO QdTd Qav Qae Qhq.
Open Scope fmap_scope.
Definition Yl5Q(w:world)hp fp sp:=
wg w(strlit "heap_ptr")=Some(ValWord hp) /\
wg w(strlit "frame_mem_ptr")=Some(ValWord fp) /\
wg w(strlit "scratch_ptr")=Some(ValWord sp) /\YbI hp fp sp.
Definition Yl5R(base:N):spec:=fun _ w kx kr=>
(forall k,kx k) /\exists hp fp sp,Yl5Q w hp fp sp/\
forall v w' k next,Yl5Q w' next fp sp ->
k+20*w2n hp<=base+20*w2n next ->kr v w' k.
Definition view {F}(s:state 64 F):world:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}.
Lemma Yl5S {F}(s:state 64 F):YM1 s(view s).
Proof. split;[reflexivity|intros;reflexivity]. Qed.
Lemma Yl5T {F}(s:state 64 F)w hp fp sp:YM1 s w ->
(Yl5Q w hp fp sp<->YaL s hp fp sp/\YbI hp fp sp).
Proof. intros[_ G];unfold Yl5Q,YaL;rewrite !G;tauto. Qed.

Theorem Yl5U F:spec_ok F(strlit "nibbles_concat") (Yl5R 800).
Proof.
intros ps p sh D s w vs kx kr M H L Sh[X[hp[fp[sp[A R]]]]]r t k E Nt W.
destruct r as[r|];[destruct r|];try apply X.
rewrite Yl5O in D;injection D as<- <- <-.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
apply(Yl5T s _ _ _ _ H)in A as[P O].
destruct(Yl5P s t hp fp sp a b c d _ k M P O L E W)as[next[T[Ot[_ Pay]]]].
exists(view t);split;[apply Yl5S|].
eapply R;[apply(Yl5T t _ _ _ _(Yl5S t));split;[exact T|exact Ot]|exact Pay].
Qed.

Lemma Yl5V:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. found. Qed.
Theorem alloc_paid F:spec_ok F(strlit "alloc") (Yl5R 100).
Proof.
intros ps p sh D s w vs kx kr M H L Sh[X[hp[fp[sp[A R]]]]]r t k E Nt W.
destruct r as[r|];[destruct r|];try apply X.
pose proof(Y0w F _ _ _ D s w vs(fun n=>n<=100) (fun _ _ n=>n<=100)
M H L Sh ltac:(split;[auto|intros;assumption])_ _ _ E Nt W)as[_w[_ K]].
rewrite Yl5V in D;injection D as<- <- <-.
destruct vs as[|[[a]|?|? ?] [|? ?]];try discriminate Sh.
apply(Yl5T s _ _ _ _ H)in A as[P O].
assert(Look:lookup_code Yi(strlit "alloc") [ValWord a]=Some(Yh guestFn_alloc,(locals s,One))).
{ unfold lookup_code;rewrite Yl5V,L. destruct(bool_decide _)eqn:T;[reflexivity|]. exfalso;match type of T with bool_decide ?B=false=>assert(B)as Y by(constructor;[reflexivity|constructor]);apply(proj2(bool_decide_spec _))in Y;congruence end. }
assert(Same:set_locals(locals s)s=s)by(destruct s;reflexivity). rewrite<-Same in E.
destruct(YAw a _ _ _ s t hp fp sp _(proj1 M)P O Look E)as[_[Grow[T[Ot _]]]].
exists(view t);split;[apply Yl5S|].
eapply R;[apply(Yl5T t _ _ _ _(Yl5S t));split;[exact T|exact Ot]|lia].
Qed.
Ltac pay_step X R kr:=first[apply X|match goal with
|L:Yl5Q ?w ?h ?f ?s|- Yl5R _ _ ?w _ _=>
split;[intro;apply X|exists h,f,s;split;[exact L|intros ? ? ? ? ? ?;cbv beta]]
|L:Yl5Q ?w ?h ?f ?s|- kr _ _ _=>eapply R;[exact L|unfold after in*;lia]
end|progress walk].
Theorem leaf_paid F:spec_ok F(strlit "node_new_leaf") (Yl5R 200).
Proof.
eapply(body_ok F[(strlit "alloc",_)]24 _ _ _(Yh guestFn_node_new_leaf));[tables;exact(alloc_paid F)|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_node_new_leaf;repeat(pay_step X R kr).
Qed.
Theorem Yl5W F:spec_ok F(strlit "node_new_ext") (Yl5R 200).
Proof.
eapply(body_ok F[(strlit "alloc",_)]24 _ _ _(Yh guestFn_node_new_ext));[tables;exact(alloc_paid F)|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_node_new_ext;repeat(pay_step X R kr).
Qed.
Definition fails:spec:=fun _ _ kx _=>forall k,kx k.
Theorem Yl5X F:spec_ok F(strlit "mpt_fail")fails.
Proof.
eapply(body_ok F[]5 _ _ _(Yh guestFn_mpt_fail));[apply specs_nil|found|reflexivity|].
intros vs w kx kr Sh X. destruct vs as[|[[a]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_mpt_fail;walk;apply X.
Qed.
Definition YkqK:specs:=[(strlit "mpt_fail",fails);(strlit "node_new_leaf",Yl5R 200);
(strlit "node_new_ext",Yl5R 200);(strlit "alloc",Yl5R 100);(strlit "nibbles_concat",Yl5R 800)].
Lemma Yl5Y F:@QhI.specs_ok F YkqK.
Proof. unfold YkqK;tables;[apply Yl5X|apply leaf_paid|apply Yl5W|apply alloc_paid|apply Yl5U]. Qed.
End QdTe.

Module QdTf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QdNz QxB QkJ Qul.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import Qk7 QaO QdTd Qav Qae Qhq.
Open Scope fmap_scope.
Import QdTe QdLc.
Theorem finish_paid F:spec_ok F(strlit "_delete_ext_finish") (Yl5R 2000).
Proof.
eapply(body_ok F YkqK 24 _ _ _(Yh guestFn__delete_ext_finish));[apply Yl5Y|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn__delete_ext_finish,YkqK;repeat first[pay_step X R kr|match goal with L:Yl5Q ?w ?h ?f ?s|- Yl5R _ _ _ _ _=>split;[intro;apply X|exists h,f,s;split;[exact L|intros ? ? ? ? ? ?;cbv beta]]end|match goal with|- fails _ _ _ _=>intro;apply X end].
Qed.
Import QdNk QdO3.
Ltac paid_walk X R kr:=repeat first[pay_step X R kr|match goal with L:Yl5Q ?w ?h ?f ?s|- Yl5R _ _ _ _ _=>split;[intro;apply X|exists h,f,s;split;[exact L|intros ? ? ? ? ? ?;cbv beta]]end|match goal with|- fails _ _ _ _=>intro;apply X end].
Theorem Yl5Z F:spec_ok F(strlit "_collapse_branch") (Yl5R 6000).
Proof.
eapply(body_ok F YkqK 40 _ _ _(Yh guestFn__collapse_branch));[apply Yl5Y|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn__collapse_branch,YkqK;paid_walk X R kr.
apply(Yfk(fun l w' n=>exists i idx cnt:word 64,
l=[(strlit "i",ValWord i);(strlit "idx",ValWord idx);(strlit "count",ValWord cnt);(strlit "node",ValWord a)] /\
w'=w/\ w2n i<=16/\ n<=20+50*w2n i)).
- do 3 eexists;split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia]].
- intros l w' n(i&idx&cnt&->&->&B&C). reduce;split;[apply X|split;intro G;paid_walk X R kr].
all:do 3 eexists;split;[reflexivity|split;[reflexivity|]].
all:assert(D:w2n i<16)by(rewrite<-(n2w_w2n i)in G;rewrite small_less in G by(change(2^63)with 9223372036854775808;lia);destruct(N.ltb_spec(w2n i)16);[assumption|contradiction]).
all:rewrite small_add by(unfold YcP;lia);unfold after;lia.
Qed.
End QdTf.

Module QdTg.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QdNz QxB QkJ Qul.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import Qk7 QaO QdTd Qav Qae Qhq.
Open Scope fmap_scope.
Import QdTe QdLc Qk9 Qa7R QdTc QdTf.
Definition arms:specs:=[(strlit "_delete_ext_finish",Yl5R 2000);(strlit "_collapse_branch",Yl5R 6000)].
Lemma Yl5a F:@QhI.specs_ok F arms.
Proof. unfold arms;tables;[apply finish_paid|apply Yl5Z]. Qed.
Definition done(hp:word 64)fp sp(_:env) (w:world)k:Prop:=
exists next,Yl5Q w next fp sp/\ k+20*w2n hp<=Yl5H+20*w2n next.
Definition literal_row:prog 64:=(Dec(strlit "fnode")One(panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 8))]))
(Seq
(If(Cmp Equal(panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 16))])) (panLang.Const(n2w 2)))
(panLang.Call(Some((Some(Local, ( (strlit "res")))), (None))) (strlit "_delete_ext_finish") [(Var Local(strlit "fnode")); (panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 24))])); (panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 32))])); (Var Local(strlit "res"))])
(Seq
(Store(Op asm.Add[(Var Local(strlit "fnode")); (panLang.Const(n2w 32)); (Panop Mul[(panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 32))])); (panLang.Const(n2w 8))])]) (Var Local(strlit "res")))
(panLang.Call(Some((Some(Local, ( (strlit "res")))), (None))) (strlit "_collapse_branch") [(Var Local(strlit "fnode"))])))
(panLang.Assign Local(strlit "top") (panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 0))]))))).
Lemma Yl5b w hp fp sp:Yl5Q w hp fp sp ->
goes arms 16 YpY[]w 0(fun _=>True) (fun _ _ _=>True) (done hp fp sp) (fun _ _ _=>True).
Proof.
intro A. change YpY with literal_row. unfold arms,literal_row.
repeat first[exact I|match goal with
| |- Yl5R _ _ _ _ _=>split;[intro;exact I|exists hp,fp,sp;split;[exact A|intros ? ? ? ? ? ?;cbv beta]]
|L:Yl5Q _ ?h _ _|- done _ _ _ _ _ _=>exists h;split;[exact L|unfold after,Yl5H in*;lia]
end|progress walk].
Qed.
Theorem normal_paid {F} (st u:state 64 F)hp fp sp next j:
mapped st ->YaL st hp fp sp ->YbI hp fp sp ->
evaluate(YpY,st)=(None,u) ->source_work YI YpY st=Some j ->
YaL u next fp sp ->j+20*w2n hp<=Yl5H+20*w2n next.
Proof.
intros M A O E W B.
pose proof(@goes_sound F arms 16(Yl5a F)YpY st[] (view st)0(fun _=>True) (fun _ _ _=>True)
(done hp fp sp) (fun _ _ _=>True)M ltac:(intros ? ? ? H;discriminate) (Yl5S st)
(Yl5b _ hp fp sp ltac:(apply(Yl5T st _ _ _ _(Yl5S st));tauto))_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&w&_&V&h&H&Pay). apply(Yl5T u _ _ _ _ V)in H as[[G _]_].
rewrite(proj1 B)in G;injection G as<-;exact Pay.
Qed.
End QdTg.

Module QdTh.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qnj Qhm Qe5 QaK QaDg QaJz QaDe QaO Qjr.
Import extra.

Import QaKC QaKD QLk QaDf Qc9 Qat QLr QdLc QdLT QG QGz QhL QFK Qlo QaJF Qi0 Qc7 QaE Qa4 QdTc QdTg.
Definition small_deletion:=2+(2+(2+(1+(YkW4+(1+(Yl5J+2)))))).
Theorem Yl5c {F}(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YcDB QG.entry_call start ->
Yb2 QG.entry_call start(Yh guestFn__mpt_delete_node_body)small_deletion.
Proof.
intros M0 B0 Descent s r t k At M;set(root:=QG.entry_call)in*.
assert(B:Qc9.YbL s(Yh guestFn__mpt_delete_node_body)small_deletion).
{ pose proof At as Enter;enter_delete_prefix Enter.
unfold small_deletion;do 3(apply YaPd;intros ? [= <-]_).
change(Qc9.YbL(delete_start s) (Seq(While YeY Yi2)
(Seq(While Ykk YpY)(panLang.Return(named "res")))) (1+(YkW4+(1+(Yl5J+2))))).
change(reached root start(Seq(While YeY Yi2)(Seq(While Ykk YpY)(panLang.Return(named "res"))))(delete_start s))in Enter.
apply Yzh.
- exact(YkW5 start M0 B0(delete_start s) (reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))M).
- intros mid Down.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Down))as After.
apply Yzh.
+intros o u h;destruct(Yao Ykk mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(Yl5K root start(YkW3 start M0 B0)normal_paid mid u fs _ o h(reached_child _ _ _ _ _ _ After(seq_left_run _ _ _)) (YQ _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite Ybb in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
change(4<=Yl5J);unfold Yl5J;lia.
+intros u _ o z h _ _ W;rewrite Ybb in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Definition deletion_literal:=Eval vm_compute in small_deletion.
End QdTh.

Module QMl.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Open Scope N_scope.
Import QFB QdTh.
Theorem deletion_covered:YjF(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YkVe)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Yl5c start M B Descent).
Qed.
Local Transparent over walk_row YbFg.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",fill_price)].
Definition set_price:N:=780582178710818.
Definition root_price:N:=123867887013455658261.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",123867887013455658261);(strlit "mpt_set",780582178710818);(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y2C trie_layers.
Proof.
refine(YNg _ _ _ _ _ _ _ Yb1Y insert_covered).
refine(YNg _ _ _ _ _ _ _ Yb1Z deletion_covered).
exact(YNg _ _ _ _ _ _ YkXp Yb1a fill_covered).
Qed.
Theorem trie_env_covered:Y2C(trie_tops++trie_layers).
Proof. exact(YkXu _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:YjF YkSj set_price.
Proof. refine(YbZ _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1b(proj1 tops_named)). Qed.
Theorem sharp_root:YjF YkSk root_price.
Proof. refine(YbZ _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1c(proj2 tops_named)). Qed.
End QMl.

Module QdTi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QMl QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Definition trie_price:N:=Eval vm_compute in Yc9Z set_price root_price.
Lemma trie_price_checked:Yc9Z set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;exact(YkSp _ _ sharp_set sharp_root). Qed.

Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=5000844651997473115768242.
Lemma payload_checked:Ymv(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(YkXq _ _ _ _ payload_checked).
refine(YNg _ _ _ _ _ _ _ requests_known(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(YkXn _ _ _ _(YkXt _)requests_checked). }
refine(YNg _ _ _ _ _ _ _ Ykrb(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Ykra _). }
exact(YNg _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End QdTi.

Module QL5.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
 
Definition witness_params:=match FLOOKUP Yi(strlit "mpt_from_witness")with Some(ps,_)=>ps|None=>[]end.
Lemma witness_decl:FLOOKUP Yi(strlit "mpt_from_witness")=Some(witness_params,(Yh guestFn_mpt_from_witness,One)).
Proof. vm_compute;reflexivity. Qed.
Definition root_layers:list(mlstring*N):=(strlit "mpt_from_witness",YUh)::trie_tops++trie_layers.
Lemma root_layers_covered:Y2C root_layers.
Proof. exact(YNg _ _ _ _ _ _ trie_env_covered witness_decl(YkeO)). Qed.
Definition paid_root_price:N:=Eval vm_compute in match heap_root_calc table_limit set_price(over root_layers)YUh with Some n=>n|None=>0 end.
Lemma paid_root_checked:heap_root_calc table_limit set_price(over root_layers)YUh=Some paid_root_price/\dead_cost replay<=paid_root_price.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque heap_root_calc set_price over YUh paid_root_price root_layers.
Theorem paid_root_phase:phase_ok StateRoot paid_root_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Ykp5(YaA _ _ root_layers_covered(YkeO)))).
intros input ctxt s0 k(Counts&Env&Bw)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)(proj2 paid_root_checked)).
- refine(heap_root_paid replay en table_limit set_price YUh(over root_layers)_(Counts en At _)_ _ _(proj1 paid_root_checked)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
Qed.
End QL5.

Module QdTj.
Import Qb8t Q4b QHB Q2o Qac QCn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QdRT QdNa Qrm.
Definition site_mark(p:prog 64):=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "process_general_purpose_requests")|_=>false end.
Definition scan_mark(p:prog 64):=match p with While _(Dec k _ _(Dec l _ _ _))=>bool_decide(k=strlit "logs")&&bool_decide(l=strlit "nl")|_=>false end.
Lemma Yl5d:YeZ site_mark QG.entry_call=[Qrm.request_site].
Proof. vm_compute;reflexivity. Qed.
Definition Yl5e f:=negb(bool_decide(f=strlit "process_general_purpose_requests")).
Example first_tail:forallb(cut_entry tail_mark scan_mark Yl5e)(functions guestAst)=true/\
Ye7 tail_mark scan_mark Yl5e QG.entry_call=true/\Ye7 tail_mark scan_mark Yl5e YQW=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example YeWl:forallb(cut_entry site_mark scan_mark Yl5e)(functions guestAst)=true/\
Ye7 site_mark scan_mark Yl5e Yfp=true/\Ye7 site_mark scan_mark Yl5e YQW=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example excluded_site:forallb(YaG site_mark tail_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yl5f(start s:S):mapped start ->reached QG.entry_call start YQW s ->
exists b last e,reached QG.entry_call start YaV b/\reached YaV b Yfp last/\
lreach Yfp last Qrm.request_site e/\reached Qrm.request_site e YQW s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct first_tail as(T1&I1&O1).
destruct(Yfm _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc5 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfm _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc5 YIh _ _ _ _ C R2 Mark2)as Z2;rewrite Yl0m in Z2;destruct Z2 as[<-|[]].
pose proof(YP _ _ C _ _ R1)as Cl.
destruct YeWl as(T3&I3&O3).
destruct(Yfm _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc5 site_mark _ _ _ _ C(Yn _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl5d in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&_).
exists b,last,e;split;[exact R2|split;[exact S2|split;[|exact S3]]].
exact(YMG site_mark tail_member _ _ _ _ excluded_site Closed Root Cl R3 Mark3).
Qed.
End QdTj.

Module QdTk.
Import Qb8t Q4b QHB Q2o Qac QCn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Strategy opaque[Yrp sys_allowed].
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
 
Lemma tail_shape:Yfp=Seq YM4(Seq panLang.Skip(Seq YiU(Seq panLang.Skip(Seq YAo YyC)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
 
Import Qk8.
Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->a<>YAo ->lreach(Seq a b)s Qrm.request_site e ->
exists w,evaluate(a,s)=(None,w) /\lreach b w Qrm.request_site e.
Proof.
intros Leaf Ne R;destruct(Qel.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[unfold Qrm.request_site in E;injection E as Ea _;congruence| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yl0A start(high+1) ->
Yl09 start bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start YaV b ->reached YaV b Yfp last ->
Ya last(strlit "pl")pl ->
FLOOKUP(globals last)YaH=Some(ValWord nib) ->FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->
Yk97 start last bo arr pl rows n bs cell ->
YA8 start bo arr pl rows n bs cell raw stable rcs last ->Y8V last bo arr ->
(exists num,Yj last stable 8=panSem.Word(n2w num) /\ num<=11439) ->
lreach Yfp last Qrm.request_site e ->high+1<=clock e ->
exists bo0 st count,FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo0) /\ Yj e bo0 72=panSem.Word st/\ Yj e st 8=panSem.Word(n2w count) /\ count<=11439.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart(num&LastNum&LimitNum)Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(U:YD QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YC QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YM4 _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)W1)as(s2&E2&W2).
destruct(past_leaf YiU _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)W3)as(s4&E4&W4).
assert(Id:e=s4)by exact(Yfu3 Qrm.request_site s4 e ltac:(intros;discriminate)W4);subst e.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaV b(Seq panLang.Skip(Seq YiU(Seq panLang.Skip(Seq YAo YyC))))s1)
by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaV b(Seq YiU(Seq panLang.Skip(Seq YAo YyC)))s1)
by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaV b(Seq panLang.Skip(Seq YAo YyC))s3)
by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaV b(Seq YAo YyC)s3)
by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(M1:mapped s1)by exact(YQ _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YQ _ _ _ _ E3 M1).
 
pose proof(Yk9C start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeG(strlit "pl")(YM4,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YM4 with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaH::strlit "heap_ptr"::strlit "ws"::Yag true::Yhv) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaH::strlit "heap_ptr"::strlit "ws"::Yag true::Yhv))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(Yjns _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:Y0n start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk99 start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl0L start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yo in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
 
assert(At3:reached QG.entry_call start YiU s1)
by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj4f start s1 bo arr pl rows n bs cell ArrLo(Yjns _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjp6 input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low
Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Yk97 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
destruct(proj1(proj1 Step3))as(rd&rn&rc&sd&sn&sc&_&_&_&hp&_&V&_).
destruct V as(_&Prior&_& (_&Slot) &_& ((_&Cnt&_) &_&Fits&_&Upper&Limit) &_&_& (Loc&_) &_).
destruct Prior as(_& (idx&h&key&log&bs1&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
exists bo,stable,num;split;[exact Bo|split;[exact Slot|split;[|exact LimitNum]]].
change(Yj s3 stable 8=panSem.Word(n2w num)).
pose proof(proj1(proj1 Step1))as(rd0&rn0&rc0&sd0&sn0&sc0&_&_&Ready0).
pose proof(YjJd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready0)as Vec0.
assert(Own:Yt9 s1 bo stable 24).
{ exists raw,rd0,rn0,rc0,stable,sd0,sn0,sc0;split;[exact Vec0|right;right;left;split;reflexivity]. }
unfold Yj;rewrite(proj2 Step3 stable 24 _ Own).
- rewrite G1;exact LastNum.
- destruct Vec0 as(h0&_&_&_&_& (_&_&_&Hd0&Up0&_)).
pose proof(w2n_lt h0);unfold YB;rewrite Yq by lia;lia.

Qed.
End QdTk.

Module QdTl.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD.

Import QYP.
 
Import QcuH.
Definition Yl5g {F}(s t:state 64 F)l:=
exists n,Yj s l 8=panSem.Word(n2w n) /\Yj t l 8=panSem.Word(n2w(n+1)) /\n+1<dimword 64.
Theorem Yl5h {F}(s z t:state 64 F)(floor l d0:word 64)c0 key e rv value:
mapped s ->YJL floor l d0 c0 s ->
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
Yl5g s t l.
Proof.
intros M(hp&data&n&cap&Heap& (FloorHp&Limit) &Words&Pos&Size&Cap0&Header&End&Place)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
destruct(YeB0(YLy s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdWF s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
intros writer Val Write.
destruct(YbH writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
set(stop:=if n<?cap then hp else Yab hp(n2w(8*cap*2)))in*.
assert(Shape:0<capacity/\n+1<=capacity/\c0<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n stop/\
((base=data/\capacity=cap) \/w2n floor<=w2n base)).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;try lia;solve[left;auto|right;lia]. }
destruct Shape as(Pos' &Size' &Cap' &Head' &End' &Place').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).

exists n;split;[exact Len|split;[|lia]].
destruct New as(_&N' &_);unfold Yj in*.
rewrite Keep;[exact N'|intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia].
Qed.
End QdTl.

Module QdTm.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qao QrX QaO Qbl Qdh Qp4 QaH Qft QfO Qcs QbN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Qdx QaG Qac QaK Qax QzU QW5 QM2 QOT QQD QLm QcGr QXr QVf QW3 Qel Qcb Qak QZG QBL QaN Qka QcY QYP QKD QQf Qsx Qf0 QaD Qa0 QcmU QcG QZS QXe.
 
Import Qcpq Qcpp QcqO.

Import Q9l QcuH.
 
Import QdTl.
Lemma push_step_moved(c x t:S)bo l P(floor d0:word 64)c0:mapped c ->reached Yb0 c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->
Yan x bo 72 l ->YBP x l P ->YJL floor l d0 c0 x ->evaluate(stable_push,x)=(None,t) ->
exists w u,Yl5g x w l/\YJL floor l d0 c0 w/\evaluate(Yyg,w)=(None,u) /\(forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\
(forall a,P a ->memory w a=memory x a) /\mapped w/\memaddrs w=memaddrs x/\be w=be x/\
(forall lo,YjA(YM3 lo)x ->YjA(YM3 lo)w) /\
Yy t=Yy u/\memaddrs t=memaddrs u/\be t=be u/\
(FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,Ypw a ->memory w a=memory x a) /\
reached stable_push x Yyg w/\
forall q z,reached stable_push x q z ->YOU q=true ->reached Yyg w q z.
Proof.
intros Mc From M Bo(Dom&Ptr)Live Moved Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold YhrV in Run.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(YHU _ _ _ _ _ _ _ Run))):QJ.entry_call x(strlit "lst_push")(YZO true)pc ls rt)as Enter.
assert(Types:shape_of rv=One/\shape_of rv=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock x=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
destruct(Ya4 _ _ _ _ Tail)as(w&Store&Rest).
destruct(YdVd true x pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YKW x _ _ _(Ydx x _ _ _ Bo)Dom Ptr)as Read.
change(eval x(Yba(strlit "bo")(YQE true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(YHR true)rv(set_locals(locals x)z))(Y5O true)=Some(ValWord v)).
{ destruct(YtD _ _ _ _ Store)as(v&Ev).
refine((fun H=>_)(YdVR c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[YdVP List.In];auto)Ev));
[destruct H as(w0& ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(YdVV true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold YhrV.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v&Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(YfAD x z w l P(YHR true)(Y5O true)rv v M Live Call Val Store)as(_&Keep).
pose proof(YjIB x z w floor l d0 c0(YHR true)(Y5O true)rv v M Moved Call Val Store)as MovedW.
destruct(Ybj _ _ _ _ Store)as(Loc&Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ Store)as(D2&_&B2&_).
exists w,u;split;[exact(Yl5h x z w floor l d0 c0(YHR true)(Y5O true)rv v M Moved Call Val Store)|].
split;[exact MovedW|];split;[exact Rest|split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]]].
- intros k Ne;rewrite Loc;exact(Yat _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(YQ _ _ _ _ Store(YQ _ _ _ _ Call0 M)).
- intros lo Top;unfold YjA;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
exact(Yj8g _(set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
{ split;[rewrite Glob;exact(YjBL x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(Yj9V x z w l P(YHR true)(Y5O true)rv v a M Live Call Val Store Hi). }
assert(Edge:reached stable_push x Yyg w).
{ rewrite Shape;unfold YhrV;eapply reached_child;[eapply reached_child;[apply reached_root|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call0 S1 S2)]|exact(seq_right_run _ _ _ _ Store)]. }
split;[exact Edge|intros q y At Mark].
pose proof(proj1 before_checks)as Closed;rewrite Shape in At;unfold YhrV in At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(p&v0&E1&N1)];[discriminate Mark|].
inversion E1;subst.
+match goal with E:QJ.entry_call x _ _ _ _ _,N:reached _ _ q y|- _=>
pose proof(Yeq YOU late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet;
pose proof(YaT _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock x))=Yi)Quiet N);congruence end.
+match goal with E:QJ.entry_call x _ _ ?b0 _ _|- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ Enter E)as(? & ? & ?);subst end.
match goal with X:evaluate(?b0,?e0)=(Some(panSem.Return ?w0),?z0) |- _=>rewrite Call0 in X;injection X as<- <- end.
destruct(Ya2 _ _ _ _ N1)as[(<- &_)|(p1&v1&E2&N2)];[discriminate Mark|].
inversion E2;subst.
*destruct(Ya2 _ _ _ _ N2)as[(<- &_)|(p2&v2&E3&_)];[discriminate Mark|inversion E3].
*match goal with X:evaluate(_,_)=(None,?v),N:reached _ ?v q y|- _=>pose proof(eq_trans(eq_sym Store)X)as Z;injection Z as Z;rewrite Z;exact N end.
Qed.
Import Qbh Q0V.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyX bo rcs j).
Local Abbreviation Inv0:=(YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhl:=(Q9l.Yhl bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log Yhl).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhl caller).
Hypothesis Free:YKA O item bs arr tx msg Yhl.
Hypothesis Facts:Q9l.YjBQ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YU raw 24 sd(8*sc).

 
Definition vectors_after(z w:S):=exists hz,Yo z hz/\
(YJL hz raw rd rc w/\YJL hz stb sd sc w) /\YjA(YM3(w2n hz))w/\
(forall k,List.In k(strlit "bs"::strlit "ts"::YTk) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside Yhl a ->memory w a=memory z a.
Theorem rows_exit_moved z t:Inv0 z ->reached Yb0 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->
exists w u,Yl5g z w stb/\vectors_after z w/\reached Yb0 caller Yyg w/\Carry w/\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(Yyg,w)=(None,u) /\
Yy t=Yy u/\memaddrs t=memaddrs u/\be t=be u/\
(forall q y,reached receipt_rows z q y ->YOU q=true ->reached Yyg w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(Yj8n O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb0 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj8v Yb0 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
destruct(Yj8o[strlit "out"]store_leaf Yqo(fun f _=>YjBK f)receipt_rows z
(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))
ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])
ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybj _ _ _ _ Ev));exact E|rewrite(proj2(Ybj _ _ _ _ Ev));exact G])
ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjBL u0 t0 f args b ls rt v(YP _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])
receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(Ysw,z)=(None,?m),B:caller_path _ _ _ Yz7 ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YQ _ _ _ _ Loop Mz)as M1.
 
set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhl a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\(outside Yhl a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhl b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc0 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhl raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhl rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhl stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhl sd(8*sc))by(right;right;right;split;reflexivity).
destruct(Q9l.YXA O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8l O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9l.YMO O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YfFF z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,Yfa z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->Yhl d(8*cap) ->off=0 ->YJL hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,Yfa caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->Yfa z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold Yfa,Yj in*;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(YjID z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(Yj8h Ysw z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfFX u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(Yhrc Yqo stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached Yz7 u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(Yj8f Yz7 u1(w2n hp)(proj1 M1)NoInit Yqo rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(Q9l.YXA O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YU in Hdr,Headers;cbn in Io;intuition lia. }
pose proof(Yc0 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yan x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yj in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8l O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9l.YMO O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
assert(Live2:YBP x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yfa,Yj in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
assert(MovedStb:YJL hp stb sd sc x).
{ refine(YjIA hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite<-(Yc0 z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
destruct(push_step_moved caller x t1 bo stb P2 hp sd sc Mc Atx Mx Bx Slot72x Live2 MovedStb Push)as(w&u&Added&MovedW&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
assert(MovedRaw:YJL hp raw rd rc w).
{ pose proof(Yj8f Yz7 u1(w2n hp1)(proj1 M1)NoInit Yqo rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &_).
refine(YjIA hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite<-(Yc0 u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);cbn in Io;intuition lia).
rewrite Kw by(split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YTk) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside Yhl a ->memory w a=memory z a).
{ split;[|split;[|split]].
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
exists w,u;split.
{ destruct Added as(n0&AddOld&AddNew&AddFit);exists n0;split;[|exact(conj AddNew AddFit)].
assert(Hkeep:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yj in AddOld|-*;rewrite<-Hkeep by(cbn;auto);exact AddOld. }
split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(Q9l.YMO O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(Yj8m O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhl Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y2O Yqo YOU late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjBN _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-  
intros c Nl Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcH.YeG(strlit "nl")(Ysw,z)YjBM _ _ Loop(or_introl eq_refl));exact Nl).
rewrite(Sw a Hi).
rewrite(YjBJ u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit
(cut_path_reaches _ _ _ _ _(Yhrc Yqo stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Yj9X z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End QdTm.

Module QdTn.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QaR QKD Qf0 Qdx Qac QcuH QcuI QcuJ QdTl QdTm.
 
Definition within(Y:word 64->N->Prop)(b:word 64)(len:N):=exists B L,Y B L/\w2n B<=w2n b/\w2n b+len<=w2n B+L.
Definition with_fresh(O:word 64->N->Prop)(lo stop:word 64):word 64->N->Prop:=
fun b len=>O b len \/(w2n lo<=w2n b/\24<=len/\w2n b+len<=w2n stop).
Definition list_at_exit(Y:word 64->N->Prop)(floor l d0:word 64)(c0:N)(u:S):=exists d n c,
Yfa u l d n c/\0<c/\n<=c/\c0<=c/\w2n l+24<=w2n d/\((d=d0/\c=c0) \/w2n floor<=w2n d) /\within Y d(8*c).

Lemma runtime_within(s:S)bs tx msg fence first(Y V:word 64->N->Prop):
Y7 s bs tx msg fence first Y ->
(forall b len,V b len ->24<=len/\within Y b len) ->Y7 s bs tx msg fence first V.
Proof.
intros(hp&old&fresh&warm&H&A&Max&B1&T1&F1&M1&Fi&Bs&Ts&Bl&Tr&Wa& (Gr&Dis) &Un&Bounds)Sub.
exists hp,old,fresh,warm.
split;[exact H|split;[exact A|split;[exact Max|split;[exact B1|split;[exact T1|split;[exact F1|split;[exact M1|split;[exact Fi|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Bl|split;[exact Tr|split;[exact Wa|split;[|split;[exact Un|]]]]]]].
- split;[|exact Dis];intros r I;destruct(Gr r I)as(Ready&Away);split;[exact Ready|].
intros b len c k Vb Seg;destruct(Sub b len Vb)as(_&B&L&Yb&Lo&Hi).
pose proof(Away B L c k Yb Seg)as Gap;unfold YU in*;lia.
- intros b len Vb;destruct(Sub b len Vb)as(Wide&B&L&Yb&Lo&Hi);pose proof(Bounds B L Yb);lia.
Qed.

Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Lemma layout_more Y:(forall b len,O b len ->Y b len) ->Yrc Y ws item bs pl rows n bo arr tx log buf fence first.
Proof.
intro I;destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))).
Qed.

Section Fresh.
Variable W:word 64->N->Prop.
Hypothesis Free:YKA O item bs arr tx msg W.
Lemma fresh_packet(z w:S)hz:Pk z ->Yo z hz ->YjA(YM3(w2n hz))w ->
(forall k,List.In k(strlit "bs"::strlit "ts"::YTk) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) ->
memaddrs w=memaddrs z ->be w=be z ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside W a ->memory w a=memory z a) ->
exists stop,Yo w stop/\w2n hz<=w2n stop/\Pk0(with_fresh O hz stop)w.
Proof.
intros P H(stop&Stop&Span&Al)Names Dom Byte Write.
exists stop;split;[exact Stop|split;[exact(proj1 Span)|]].
set(Y:=with_fresh O hz stop).
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(Yj8W O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free z w hz stop P H Stop Al Span Names Dom Byte Early Write)as Pw.
destruct(N.lt_ge_cases(w2n stop)(w2n hz+24))as[Small|Big].
{ split;[exact(proj1 Pw)|split;[|exact(proj2(proj2 Pw))]].
refine(Yd0 w bs tx msg fence first O Y _(proj1(proj2 Pw))).
intros b len[A|A];[exact A|lia]. }
clear Pw.
set(m:=set_memory(memory z)w).
assert(None0:YKA O item bs arr tx msg(fun _ _=>False))by(intros b len[]).
pose proof(Yj8W O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ None0 z m hz stop P H Stop Al Span Names Dom Byte Early(fun _ _ _ _=>eq_refl))as Pm.
assert(Own:Y7 m bs tx msg fence first Y).
{ refine(Y5Y z m bs tx msg fence first hz stop O Y _(proj1(proj2 P))H Stop Al Span(Names _ ltac:(left;reflexivity))(Names _ ltac:(right;left;reflexivity))Dom Byte(fun _ _=>eq_refl)).
intros b len[A|(A&B&C)];[left;exact A|right].
destruct(proj1(proj2 P))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_).
pose proof(Yc0 z hz h H Hh)as E;subst h;lia. }
pose proof(conj(proj1 Pm)(conj Own(proj2(proj2 Pm))):Pk0 Y m)as Py.
set(W1:=fun b len=>W b len \/(b=hz/\len=w2n stop-w2n hz)).
assert(Free1:YKA Y item bs arr tx msg W1).
{ intros b len[A|(-> & ->)].
- destruct(Free b len A)as((B&L&I&Fit) &Rest);split;[exists B,L;exact(conj(Inc _ _ I)Fit)|exact Rest].
- destruct(proj1(proj2 P))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 z hz h H Hh)as E;subst h.
split;[exists hz,(w2n stop-w2n hz);split;[right;lia|lia]|split;[lia|split;[right;lia|]]].
intros c k Seg Hi;destruct Layout as(_&_&_&_&_&_&_&Sub).
pose proof(Bounds c k(Sub c k(or_intror(or_intror Seg))));unfold YU;lia. }
refine(Yj8W Y ws item bs pl rows n bo arr tx log buf msg fence first(layout_more Y Inc)W1 Free1 m w stop stop Py Stop Stop Al
(conj(N.le_refl _)(proj2 Span))(fun _ _=>eq_refl)eq_refl eq_refl Early _).
intros a Lo Hi Out;change(memory w a=memory z a).
pose proof(Out hz(w2n stop-w2n hz)(or_intror(conj eq_refl eq_refl)))as Gap.
apply Write;[exact Lo|lia|intros b len A;exact(Out b len(or_introl A))].
Qed.
End Fresh.

Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhl bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Ya9 start ws.
Hypothesis Storage:YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb0,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YU raw 24 sd(8*sc).
Hypothesis Caps:3<=rc/\3<=sc.
Theorem prefix_vectors:Yl5g caller u stb/\exists Y lo,
(forall b len,O b len ->Y b len/\w2n b+len<=w2n lo) /\(forall b len,Y b len ->O b len \/w2n lo<=w2n b) /\w2n first+88<=w2n lo/\
Pk0 Y u/\list_at_exit Y lo raw rd rc u/\list_at_exit Y lo stb sd sc u/\
Yan u bo 40 raw/\Yan u bo 72 stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YjBs O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YjBt O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(QdTm.rows_exit_moved O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers z t Inv At Tail)
as(w&v&Added& (hz&H& (Mraw&Mstb) &Ptr&Nm&Dm&Bt&Wr) &Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YjBj O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(Yj9B caller z w(Hz Nz)_)].
destruct(YjBp z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(fresh_packet W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=with_fresh O hz stop)in*.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(layout_more Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)
by(intros s q A1 A2 A3 A4;exact(Yj8j Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(YjIE O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(Yj8i Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(Yj8O Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(Yj8k Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(Yj7y bs tx log msg fence first x y ls Kt)). }
assert(F1:Yy u=Yy cut)by exact(f_equal(@Yy HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
destruct(Yj8j O ws item bs pl rows n bo arr tx log buf msg fence first W caller cut u F1 F2 F3 Whole)as(Pu&_&Su).
destruct Rows as(Raw&Stb&_).
assert(Slot:forall off l d count cap,YjBP O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->Yan u bo off l).
{ intros off l d count cap((Dom&Cell) &Sc&_).
split;[rewrite F2;rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|unfold Yj in*;rewrite(Su _ Sc);exact Cell]. }
assert(Hw:Yo w stop)by exact Stop.
assert(List0:forall off l d count cap,YjBP O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->3<=cap ->W d(8*cap) ->
YJL hz l d cap w ->list_at_exit Y hz l d cap u).
{ intros off l d count cap(_&_&_&_&_&_&Head)Three Reg(hp&d1&n1&c1&Hp&_& (V1&V2&V3) &Pos&Size&Cap&Hd&End&Place).
pose proof(Yc0 w hp stop Hp Hw)as E.
assert(Same:forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
exists d1,n1,c1;split;[unfold Yfa,Yj in*;rewrite !Same by(cbn;auto);auto|].
split;[exact Pos|split;[exact Size|split;[exact Cap|split;[exact Hd|split;[exact Place|]]]]].
destruct Place as[(-> & ->)|Far].
- destruct(Free _ _ Reg)as((B&L&I&Fit) &_);exists B,L;exact(conj(Inc _ _ I)Fit).
- exists d1,(8*c1);split;[right;subst;lia|lia]. }
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 z hz h H Hh)as E;subst h.
split.
{ pose proof Stb as(_&_&_&_&_&_&ReceiptHead).
pose proof Inv as((_&_&ReceiptSz) &_).
destruct Added as(Receiptm&ReceiptA&ReceiptB0&ReceiptFit);exists Receiptm;split;[|split;[|exact ReceiptFit]].
- unfold Yj in ReceiptA|-*;rewrite ReceiptSz in ReceiptA by(apply ReceiptHead;cbn;auto);exact ReceiptA.
- assert(ReceiptEq:memory u(stb+n2w 8)%w=memory w(stb+n2w 8)%w).
{ apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(ReceiptHead 8 ltac:(cbn;auto)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
unfold Yj;rewrite ReceiptEq;exact ReceiptB0. }
exists Y,hz;split;[intros b len I;split;[exact(Inc _ _ I)|exact(proj2(proj2(Bounds b len I)))]|].
split;[intros b len[A1|A1];[now left|right;exact(proj1 A1)]|].
split;[exact Fh|split;[exact(proj1 Ju)|]].
split;[exact(List0 40 raw rd rn rc Raw(proj1 Caps)(or_intror(or_introl(or_intror(conj eq_refl eq_refl))))Mraw)|].
split;[exact(List0 72 stb sd sn sc Stb(proj2 Caps)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))Mstb)|].
split;[exact(Slot 40 _ _ _ _ Raw)|exact(Slot 72 _ _ _ _ Stb)].
Qed.
End Exit.
End QdTn.

Module QdTo.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QaR QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qfn Qn6 QcrX Ql7 QfJ QvC Qy2 Qzi QuF QTV QLd QL4 QcJ QaA QmF Qbz QIP Qbb QN Qad.
 
Lemma runtime_low(s:S)bs tx msg fence first msg1 fence1 first1(O V:word 64->N->Prop):
Y7 s bs tx msg fence first O ->Ybz s msg ->
Y7 s bs tx msg1 fence1 first1 V ->(forall b len,V b len ->w2n b+len<=w2n tx) ->
Y7 s bs tx msg fence first(fun b len=>O b len \/V b len).
Proof.
intros(hq&old2&fresh2&warm2&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl2&Tr2&Wa2&G2&ND&Bounds) (Wo1&Wo2)
(hp&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Fit)Low.
assert(Eo:old2=old).
{ apply(Yhp s hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yhp s hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
subst old2 fresh2.
exists hq,old,fresh,warm2;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R&Ap);split;[exact R|].
intros b len c k[J|J]Seg;[exact(Ap b len c k J Seg)|].
apply in_app_or in I as[I|I].
+exact(proj2(proj1 GT r(in_or_app _ _ _(or_introl I)))b len c k J Seg).
+left;pose proof(YH8 s msg warm2 Wa2 Wo1 Wo2 r I);pose proof(Yre s hq r c k R Seg);pose proof(Low b len J);lia.
- intros b len[J|J];[exact(Bounds b len J)|].
unfold Yo in H,P;rewrite H in P;injection P as<-;exact(Fit b len J).
Qed.

Import QdTl QdTn.
Theorem vectors_after_prefix input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner
c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet stop owns held(X:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeu caller ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yb0,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
YjGb start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->Ybz u msg ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet stop owns held caller ->
3<=rcap ->3<=scap ->w2n raw+24<=w2n stable ->
(forall b len,YiA raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
Y7 caller bs tx msg fence first X ->
Yl5g caller u stable/\exists(rdata1:word 64)(rn1 rcap1:N)(sdata1:word 64)(sn1 scap1:N)(lo:word 64),
let V:=YiA raw rdata rcap stable sdata scap in
let V1:=YiA raw rdata1 rcap1 stable sdata1 scap1 in
rcap<=rcap1/\scap<=scap1/\Yj u bo 32=Yj caller bo 32/\
((rdata1=rdata/\rcap1=rcap) \/w2n lo<=w2n rdata1) /\((sdata1=sdata/\scap1=scap) \/w2n lo<=w2n sdata1) /\
YVD u bo raw rdata1 rn1 rcap1 stable sdata1 sn1 scap1/\
(forall b len,X b len ->w2n b+len<=w2n lo) /\w2n first+88<=w2n lo/\(forall b len,V1 b len ->V b len \/w2n lo<=w2n b) /\
(forall w q,YaC u w q ->forall p k,YZ q p k ->w2n p+k<=w2n lo) /\
Y7 u bs tx msg fence first(fun b len=>X b len \/V b len \/V1 b len \/(b=bo/\len=Yc6 bo arr)).
Proof.
intros D start Root U P Run Time Frame(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)
Warm((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtX.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
set(V:=YiA raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhl bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del
input ctxt s0 k lower caller cut D M0 Base Root U P World Lay Stor Pk Run Time u Frame O Own)as(_&Same).
pose proof Lay as((_&KeyEnd) &_&_&LogEnd&_&_&_&Sub).
assert(Fr:O fence(w2n first-w2n fence)).
{ apply Sub;left;right;split;reflexivity. }
assert(Field:forall o,o+8<=176 ->memory caller(msg+n2w o)%w=memory u(msg+n2w o)%w).
{ intros o Lt;symmetry;apply Same;assert(Eo:w2n(msg+n2w o)%w=w2n msg+o)by(apply Yq;pose proof(w2n_lt first);lia).
split;[exists fence,(w2n first-w2n fence);split;[exact Fr|split;[lia|split;[lia|unfold YB;lia]]]|].
intros b len I;right;pose proof(Older b len I);lia. }
assert(WarmC:Ybz caller msg).
{ unfold Ybz,Yaa in*;rewrite !Field by lia;exact Warm. }
assert(Field32:Yj u bo 32=Yj caller bo 32).
{ pose proof Stor as(_&_& (_&_&_&_& (_& (In32&Out32)) &_) &_).
apply Same;split;[exact In32|].
assert(E32:w2n(bo+n2w 32)%w=w2n bo+32)by(apply Yq;pose proof(w2n_lt arr);lia).
intros b len[I|I];[exact(Out32 b len I)|].
assert(J:V b len)by(unfold V,YiA;tauto).
pose proof(Low88 b len J);rewrite E32;lia. }
set(VL:=fun b len=>V b len \/(b=bo/\len=Yc6 bo arr)).
assert(OwnV:Y7 caller bs tx msg1 fence1 first1 VL).
{ refine(Yd0 caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Yc6;lia]. }
pose proof(YPH caller bs tx msg fence first O VL X(runtime_low caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjCv O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
destruct(QdTn.prefix_vectors O1 ws item bs pl rows n bo arr tx log buf msg fence first
(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)(proj1 World)be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del
input ctxt s0 k lower caller cut D M0 Base Root U P World Stor1(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))))Run Time u Frame
ltac:(left;lia)(conj RCap SCap))
as(ReceiptAdded&Y&lo&Old&New&Lo&PkY& (d1&n1&c1&V1&P1&Z1&C1&H1&Pl1&W1) & (d2&n2&c2&V2&P2&Z2&C2&H3&Pl2&W2) &S1&S2).
pose proof(proj1(proj2 PkY))as OwnY.
pose proof OwnY as(top&_&_&_&Htop&_&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
assert(In0:forall b len,within Y b len ->w2n b+len<=w2n top)by(intros b len(B&L&I&Fit);pose proof(BoundY B L I);lia).
split;[exact ReceiptAdded|].
exists d1,n1,c1,d2,n2,c2,lo;cbn zeta.
split;[exact C1|split;[exact C2|split;[exact Field32|split;[exact Pl1|split;[exact Pl2|split;[|split;[|split;[exact Lo|split;[|split]]]]]]]]].
- exists top;split;[exact Htop|split;[exact S1|split;[exact S2|split]]].
+exact(conj V1(conj P1(conj Z1(conj H1(conj(In0 _ _ W1)Max))))).
+exact(conj V2(conj P2(conj Z2(conj H3(conj(In0 _ _ W2)Max))))).
- intros b len I;exact(proj2(Old b len(or_intror(or_intror I)))).
- intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+left;left;auto.
+destruct Pl1 as[(-> & ->)|F];[left;right;left;auto|right;exact F].
+left;right;right;left;auto.
+destruct Pl2 as[(-> & ->)|F];[left;right;right;right;auto|right;exact F].
- intros w q Live p y Seg;pose proof PkY as(_&_&_&Lv&_).
destruct(live_cache_unique u ws item w q Lv Live)as(_& ->).
exact(proj2(Old p y(or_introl(Sub p y(or_intror(or_intror Seg)))))).
- assert(Self:forall b len,O1 b len ->within Y b len)by(intros b len I;exists b,len;split;[exact(proj1(Old b len I))|lia]).
refine(runtime_within u bs tx msg fence first Y _ OwnY _).
assert(Wide:forall b len,V b len ->24<=len).
{ intros b len[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
intros b len[I|[I|[I|I]]].
+destruct RtX as(q1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundX).
split;[exact(proj1(proj2(BoundX b len I)))|exact(Self b len(or_intror(or_intror I)))].
+split;[exact(Wide b len I)|exact(Self b len(or_intror(or_introl(or_introl I))))].
+destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
*split;[lia|exact(Self raw 24(or_intror(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))].
*split;[lia|exact W1].
*split;[lia|exact(Self stable 24(or_intror(or_introl(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))))))].
*split;[lia|exact W2].
+split;[|exact(Self b len(or_intror(or_introl(or_intror I))))].
destruct I as(_& ->);unfold Yc6;lia.
Qed.
End QdTo.

Module QdTp.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.









Import QXX.



















Import QWA QZf.

Import QOn QVK QWZ Qty QeH.







Import QOP.







Import QYS.

Import Qxs Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI QMj QVM QH7 QWT QXK QWe QS3 QTg QWy QUn QVU.

Import QT4 QHB QXW QYu QSA QM9 QaI QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ QDJ Q8a.

Import QOA Qdr.

Import Q9j QBg Q9i QR8 QDA.


Import QvL QIP QaR QaA Qw7 QA0 QrJ QbG QsF QI1 QxP QCn Qy4 Qd5 Qa8 QmF Qpv Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX QEJ Qd0 QFm Q9k Q43 Q3m Qir Q9p QRV Q2r Q2i Qv3 QT8 QXi Qcga Qcgc QVY QOw Qsl QMh Q9X QK1 Qkj QcnU Qb8t QfJ Qcnf Qcna Qcnc QUB Qt2 Q3c QchG QchE QchD Q9V QTu QUz QYJ QOK Qc8t Qcaj Q2Y QfH QMF Q4b QchP.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw QfT QlG Qoi QdV Qe9 Qh5 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qcj Qbt Qcc QoG Qol QV5 Qg6 QmQ Qcng Q20.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcoP Q7u QcuN QdDH QdDQ QdDU QdDV.

Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.









Import QXX.



















Import QWA QZf.

Import QOn QVK QWZ Qty QeH.







Import QOP.







Import QYS.

Import Qxs Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI QMj QVM QH7 QWT QXK QWe QS3 QTg QWy QUn QVU.

Import QT4 QHB QXW QYu QSA QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ QDJ Q8a.

Import QOA Qdr.

Import Q9j QBg Q9i QR8 QDA.


Import QvL QIP QaR QaA Qw7 QA0 QrJ QbG QsF QI1 QxP QCn Qy4 Qd5 Qa8 QmF Qpv Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX QEJ Qd0 QFm Q9k Q43 Q3m Qir Q9p QRV Q2r Q2i QXi Qcga Qcgc QVY QOw Qsl QMh Q9X QK1 Qkj QcnU Qb8t QfJ Qcnf Qcna Q3c QchE QchD Q9V QTu QYJ QOK Qc8t Qcaj Q2Y QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.





Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QIZ Qax Qa9 QbA Qcl Qbs Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qb9 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qrx Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qcj Qbt Qcc QoG Qol QV5 QmQ.


Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob QcoW Q20 QchI Qcoc Qcng QchG QT8 QUz Qvw Qv3 QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qt2 QSG QCv Qre Qb5 QqF Qjb QdE QcB QuY Qcol.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QtL QL4 Q7u QcuN QcuP QdDH QdDQ QdDU QdDV.

Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Qa0 QOT QcmP QaN Qka Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT Q7u QcuP QcuD Qcuv Qcux QLd QCj QuF QvC Qy2 Qzi QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QcvF QdDH QdDQ QdDU QdDV.

Import QdDW QdID QdIL QdIG QcuE Qd7a Qcuw QcuR QcvI QdC.
Local Opaque evaluate Yi guestAst.
 
Local Example tail_keeps_ts:keeps_key(strlit "ts")YikZ Yeu=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_keeps_buffer:keeps_key YbA Yhh Yal=true.
Proof. vm_compute;reflexivity. Qed.
Lemma head_contained(l d:word 64)o:w2n l+24<=w2n d ->o+8<=24 ->YB l 24(l+n2w o)%w.
Proof. intros A B;pose proof(w2n_lt d);unfold YB;rewrite Yq by lia;lia. Qed.
Lemma low_region_word(b0 a bo bs arr:word 64)len:w2n b0+len<=w2n arr+128 ->w2n bo+88<=w2n b0 ->w2n(YE bs)+64<=w2n bo ->
w2n b0<=w2n a ->w2n a+8<=w2n b0+len ->YkDh bs arr a.
Proof. unfold YkDh;intros;split;lia. Qed.
Import QdRu QdTo QdTl.
Theorem transaction_lists input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->Yhu start lower ->Yf4 start(lower+1) ->
Yl3 start bo pl bs cell ->reached QG.entry_call start YaV first ->
YbP first bo arr pl rows n bs cell ->
Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->
reached QG.entry_call start Yal en ->
evaluate(Yal,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->count_state start fin bo arr pl rows n bs cell ->
YA8 start bo arr pl rows n bs cell raw stable rcs en ->
YjHz en fin rv lower site ls mid val caller z u mark ->
reached QG.entry_call start YGr mark ->evaluate(YGr,mark)=(Some(panSem.Return rv),last) ->
Yl fin=Yl last ->
(YPK en bo bs arr ->YjGd start en caller u bs pl rows n bo arr) ->
loop_writes start lower en caller bo arr pl rows n bs cell raw stable rcs ->
Yl5g caller u stable/\Yl1P start lower en caller u fin bo arr pl rows n bs cell raw stable rcs.
Proof.
intros D start lower U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State StateF(Entry0&Clear0&buf&Kb&Sides)
Path ToAfter After Same Scans Writes.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
assert(Fresh:reached QG.entry_call start fresh_tx_call en).
{ change Yal with(Seq fresh_tx_call(Yde false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start en fresh_tx_call M Base eq_refl Fresh)as(tx&Pt&_&_&Al).
change(Yo en tx)in Pt.
assert(Sides0:YjIT(Yt9 en bo)arr)by(intros c l J;exact(proj1(Sides c l J))).
pose proof(YjIV _ en bo bs arr(ex_intro _ tx(conj Pt Al))Sides0(fun c l J=>J) (Yjoh _ _ _ _ Clear0))as Sel.
destruct(YjI9 input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark
D U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State Entry0 Sel Path(Scans Sel)Writes)
as((PlSpot&KeyBo&Order) & (rdata&rn&rcap&sdata&sn&scap&tx1&log1&buf1&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&
RCap&SCap&Ready&Ord&World) &CacheU&Watch).
destruct Path as(Trail&Seen&Enter&Body&Time&Name&Visit&End&Tz&Reach&Inc&Tmark&cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound0.
pose proof(YjJd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as VecE.
set(V:=YiA raw rdata rcap stable sdata scap)in*.
pose proof(Yn _ _ _ _ _ _ Visit Reach)as Route.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
pose proof(path_mapped _ _ _ _ M Root)as Men.
 
destruct(YRy input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(_&Vectors&_).
assert(Heads:w2n bo+88<=w2n raw/\w2n raw+24+128<=w2n arr/\w2n arr+128<=w2n stable).
{ destruct Vectors as(r0&count&logs&ld&st&da& (_&_&_&Fields) &_&S1&S2&S3&S4&S5&_).
destruct(Fields 40 logs ltac:(cbn;tauto))as(_&_&F1);destruct(Fields 72 st ltac:(cbn;tauto))as(_&_&F2).
change(Yj first bo 40=Word logs)in F1;change(Yj first bo 72=Word st)in F2.
rewrite Raw in F1;injection F1 as<-;rewrite St in F2;injection F2 as<-;lia. }
destruct Heads as(HRaw&HArr&HStable).
pose proof VecE as(hE&PE&_&_& (_&_&_&HdR& (EdR&CapE)) & (_&_&_&HdS& (EdS&_))).
assert(hE=tx)by(unfold Yo in PE,Pt;rewrite PE in Pt;now injection Pt);subst hE.
assert(Vtx:forall b len,V b len ->w2n b+len<=w2n tx)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
pose proof World as(ReadyC& (RtC&_) &_&_&_&KbC&_).
pose proof RtC as(topC&_&_&_&_&_&_&_&_&_&_&_&_&TsC&_).
assert(tx1=tx).
{ assert(TsU:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx1)).
{ rewrite(proj2(Yak _ _(proj1 edit_room_checks)_ _ _ _(proj1 Mc)tail_keeps_ts Reach));exact TsC. }
pose proof(Yj5h start en u tx1 M Base Root Route TsU)as P1.
unfold Yo in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx1.
assert(buf1=buf).
{ pose proof(proj2(Yak _ _(proj1 builder_key_checks)_ _ _ _(proj1 Men)body_keeps_buffer Visit))as K1.
change YbA with(strlit "bal_key_buf")in K1,Kb;rewrite KbC,Kb in K1;now injection K1. }
subst buf1.
pose proof Ord as(_&_&_&_&_&ArrBuf&_&BufTx&_).
assert(Heads0:w2n raw+24<=w2n stable)by lia.
assert(BoArr:w2n bo+88<=w2n arr)by lia.
assert(ArrTx:w2n arr+128<=w2n tx)by lia.
 
destruct(Sel buf Kb)as(v&prev&Inner&hp0&registry&oldRegions&private&Arch).
destruct(Scans Sel buf v prev Inner hp0 registry oldRegions private Arch)
as(tx2&log2&name2&dir2&floor2&packet2&stop2&msg2&fence2&first2&X2&
_&Warm2&Data2&_&_&_&_&_&_&_&_&Input2&_&Rt2&_).
pose proof(proj1 Input2)as(top2&_&_&_&_&_&_&BsTx2&TxF2&FM2&MF2&_&_&Ts2&_).
assert(tx2=tx).
{ pose proof(Yj5h start en u tx2 M Base Root Route Ts2)as P1.
unfold Yo in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx2.
destruct(QdTo.vectors_after_prefix input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log2 buf msg2 fence2 first2 private Inner
cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _
D Cont U P Run ltac:(lia)Frame Data2 Warm2 World RCap SCap Heads0 Vtx BoArr ArrTx Rt2)
as(ReceiptAdded&rdata1&rn1&rcap1&sdata1&sn1&scap1&lo&RGrow&SGrow&Cell32&PlR&PlS&New&_&FLo&VLo&_&_).
fold V in VLo;set(V1:=YiA raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(TxLo:w2n tx<=w2n lo)by lia.
set(W:=fun b len=>(V b len \/V1 b len) /\w2n arr+128<=w2n b).
set(bx:=(n2w(w2n arr-88):word 64)).
assert(Bx:w2n bx=w2n arr-88)by(unfold bx;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt arr);lia).
assert(SidesV:YjJO V arr buf)by(intros b len J;exact(Sides b len(proj2(Yr8 _ _ _ _ _ _ _ _ _ _ b len VecE)J))).
assert(Watched:YjI2(YjJP W bs pl rows n bo bx arr)en u u bs pl rows n bo bo arr).
{ apply Watch.
exact(YjJQ input ctxt s0 k lower en caller cut u bs pl rows n bo bx arr cell raw rdata rn rcap stable sdata sn scap rcs
tx log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held rdata1 rn1 rcap1 sdata1 sn1 scap1 buf
D Cont U P Run ltac:(lia)Frame Pt World RCap SCap Heads0 Vtx BoArr ArrTx BufTx Kb SidesV New ltac:(lia)ltac:(lia)). }
assert(ClearW:YP8 W en bs arr).
{ refine(Yjoi(YjIS(Yt9 en bo)arr)W en bs arr tx Pt _ _(Clear0 tx Pt Al)).
- intros c l([J|J] &Hi).
+left;split;[exact(proj2(Yr8 _ _ _ _ _ _ _ _ _ _ c l VecE)J)|exact Hi].
+destruct(VLo c l J)as[J1|J1];[left;split;[exact(proj2(Yr8 _ _ _ _ _ _ _ _ _ _ c l VecE)J1)|exact Hi]|right;lia].
- pose proof State as(((_&_&_&Reads&_) &_) &_);eexists;exact Reads. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&KeyLo&_).
pose proof State as(((((_&_&PlBs&_) &_) &_) &_) &_).
destruct(YjJS start mark YGr M Base after_merge_marked ToAfter)as(top&Ptop&_&CapT&AlT).
change(Yo mark top)in Ptop.
assert(Lim:w2n top<=w2n Yz)by(change(w2n Yz)with scratchStart;exact CapT).
destruct(YjpT W input ctxt s0 k en u mark bs pl rows n bo bx arr cell lower
D M Base U P Root Route Inc Tmark(proj1(proj2 PlSpot))Sponge PlBs KeyLo KeyBo Order BoArr ltac:(lia)ltac:(lia)ltac:(lia)State Places
(fun b final _ Fr _=>YjJg W en u b bs pl rows n bo bx arr ltac:(lia)ltac:(lia)Fr Watched)
CacheU(ex_intro _ top(conj Ptop(conj AlT Lim)))ClearW Sides0
(fun c l J=>conj(or_introl(proj1(Yr8 _ _ _ _ _ _ _ _ _ _ c l VecE)(proj1 J)))(proj2 J)))as(Low&RowsM&Later).
 
pose proof(path_mapped _ _ _ _ M ToAfter)as Mm.
destruct(YjI1 mark last _ Mm After)as(Keys&Dom&Byte&Mem).
assert(KeysF:forall key,List.In key(strlit "heap_ptr"::strlit "ws"::Yag true::Yhv) ->
FLOOKUP(globals fin)key=FLOOKUP(globals mark)key).
{ intros key I;rewrite<-(Keys key I);exact(f_equal(fun s=>FLOOKUP(globals s)key)Same). }
assert(DomF:memaddrs fin=memaddrs mark)by exact(eq_trans(f_equal memaddrs Same)Dom).
assert(ByteF:be fin=be mark)by exact(eq_trans(f_equal be Same)Byte).
assert(MemF:forall a,memory fin a=memory mark a)by(intro a;exact(eq_trans(f_equal(fun s=>memory s a)Same)(Mem a))).
assert(PtF:Yo fin top)by(unfold Yo;rewrite(KeysF _(or_introl eq_refl));exact Ptop).
assert(SameTop:forall h,Yo mark h ->w2n h<=w2n top).
{ intros h H;unfold Yo in H,Ptop;rewrite H in Ptop;injection Ptop as ->;exact(N.le_refl _). }
destruct(Later fin(ex_intro _ top(conj PtF(conj AlT(conj SameTop Lim))))DomF ByteF
(fun key I=>KeysF key ltac:(cbn in I|- *;unfold YbA in I;intuition))MemF)as(ClearF&KeptF&RegionF&CacheF).
pose proof New as New0.
destruct New as(topU&PU& (_&Slot40) & (_&Slot72) & ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(YjJT u mark mark(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Route)))Inc eq_refl topU top PU RCapU Ptop)as Rise.
destruct(evaluate_invariants _ _ _ _ Inc)as(DomI&_).
pose proof(w2n_lt arr)as SmallA;pose proof(w2n_lt top)as SmallT.
assert(LowF:forall a:word 64,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bx ->memory fin a=memory u a)
by(intros a A B;rewrite MemF;exact(Low a A B)).
assert(StF:forall o,o+8<=24 ->memory fin(stable+n2w o)%w=memory u(stable+n2w o)%w).
{ intros o Lo;refine(KeptF stable 24 _(conj(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))HStable)_).
exact(head_contained stable sdata o HdS Lo). }
pose proof Ord as(_&_& (_&LogBo&_) &KeyLog&_).
 
assert(Plain:Yj5i en u u bs pl rows n bo arr)by exact(YjI3 _ en u u bs pl rows n bo arr Watched).
assert(LowGap:forall a:word 64,YkDh bs arr a ->memory fin a=memory u a).
{ intros a Ga;rewrite MemF.
refine(YkDk input ctxt s0 k lower en u mark bo arr pl rows n bs cell D U P
(conj Places(ex_intro _ first(conj Rb Cat)))Root State(conj Sel _)Route Inc Tmark a Ga).
intros inc mark1 Inc1 _ _;pose proof(YkDQ en inc u(proj1 Men)Inc1 Route)as ->;exact Plain. }
assert(High88:forall b len,V1 b len ->w2n bo+88<=w2n b)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];clear - HRaw HdS RHd SHd Heads0;lia).
assert(DataF:forall b len a,V1 b len ->YB b len a ->memory fin a=memory u a).
{ intros b len a J(A1&A2).
assert(Sd:w2n b+len<=w2n arr+128 \/w2n arr+128<=w2n b).
{ destruct(VLo b len J)as[J1|J1];[exact(proj1(SidesV b len J1))|right;clear - J1 TxLo ArrTx;lia]. }
destruct Sd as[E|E].
- exact(LowGap a(low_region_word b a bo bs arr len E(High88 b len J)KeyLog A1 A2)).
- exact(KeptF b len a(conj(or_intror J)E)(conj A1 A2)). }
assert(ClkC:clock cut=clock u)by exact Clock.
split;[exact ReceiptAdded|].
exists tx,rdata,rn,rcap,sdata,sn,scap,log1,buf,dir1,floor1,msg1,fence1,first1,packet1,stop1,owns1,held,rdata1,rn1,rcap1,sdata1,sn1,scap1,cut,top.
split;[exact Pt|split;[exact(conj RCap SCap)|split;[exact VecE|split;[exact World|]]]].
split;[|split;[exact Vtx|split;[exact Run|split;[exact Frame|split;[clear - ClkC Tinc Tmark;lia|split;[exact New0|split;[exact PtF|split;[exact Lim|split;[|exact DataF]]]]]]]]].
- pose proof Places as(b9&_&_&_&_&F1&F2&_&_&F3).
unfold Yl1O;clear - LogBo Heads0 BoArr ArrTx KeyLog HRaw F1 F2 F3;repeat split;lia.
- intros h H;unfold Yo in H,PU;rewrite PU in H;injection H as<-;exact Rise.
Qed.
End QdTp.

Module QdTq.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.









Import QXX.



















Import QWA QZf.

Import QOn QVK QWZ Qty QeH.







Import QOP.







Import QYS.

Import Qxs Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI QMj QVM QH7 QWT QXK QWe QS3 QTg QWy QUn QVU.

Import QT4 QHB QXW QYu QSA QM9 QaI QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ QDJ Q8a.

Import QOA Qdr.

Import Q9j QBg Q9i QR8 QDA.


Import QvL QIP QaR QaA Qw7 QA0 QrJ QbG QsF QI1 QxP QCn Qy4 Qd5 Qa8 QmF Qpv Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX QEJ Qd0 QFm Q9k Q43 Q3m Qir Q9p QRV Q2r Q2i Qv3 QT8 QXi Qcga Qcgc QVY QOw Qsl QMh Q9X QK1 Qkj QcnU Qb8t QfJ Qcnf Qcna Qcnc QUB Qt2 Q3c QchG QchE QchD Q9V QTu QUz QYJ QOK Qc8t Qcaj Q2Y QfH QMF Q4b QchP.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw QfT QlG Qoi QdV Qe9 Qh5 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qcj Qbt Qcc QoG Qol QV5 Qg6 QmQ Qcng Q20.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcoP Q7u QcuN QdDH QdDQ QdDU QdDV.

Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.









Import QXX.



















Import QWA QZf.

Import QOn QVK QWZ Qty QeH.







Import QOP.







Import QYS.

Import Qxs Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI QMj QVM QH7 QWT QXK QWe QS3 QTg QWy QUn QVU.

Import QT4 QHB QXW QYu QSA QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ QDJ Q8a.

Import QOA Qdr.

Import Q9j QBg Q9i QR8 QDA.


Import QvL QIP QaR QaA Qw7 QA0 QrJ QbG QsF QI1 QxP QCn Qy4 Qd5 Qa8 QmF Qpv Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX QEJ Qd0 QFm Q9k Q43 Q3m Qir Q9p QRV Q2r Q2i QXi Qcga Qcgc QVY QOw Qsl QMh Q9X QK1 Qkj QcnU Qb8t QfJ Qcnf Qcna Q3c QchE QchD Q9V QTu QYJ QOK Qc8t Qcaj Q2Y QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.





Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QIZ Qax Qa9 QbA Qcl Qbs Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qb9 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qrx Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qcj Qbt Qcc QoG Qol QV5 QmQ.


Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob QcoW Q20 QchI Qcoc Qcng QchG QT8 QUz Qvw Qv3 QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qt2 QSG QCv Qre Qb5 QqF Qjb QdE QcB QuY Qcol.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QtL QL4 Q7u QcuN QcuP QdDH QdDQ QdDU QdDV.

Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Qa0 QOT QcmP QaN Qka Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT Q7u QcuP QcuD Qcuv Qcux QLd QCj QuF QvC Qy2 Qzi QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QcvF QdDH QdDQ QdDU QdDV.

Import QdDW QdID QdIL QdIG QcuE Qd7a Qcuw QcuR QcvI QdC.
Local Opaque evaluate Yi guestAst.
Import QcpO QcU Qdx QcY QIr Qd1d Qd6o QdC QbG QdRl QdRv QdN4 QdMy QdRo QdRp QdRx QdRy QdRt QdRR QdRu.
Local Opaque evaluate Yi guestAst.
Import QdRz QdTl.
Theorem rows_through_step input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yl3 start bo pl bs cell ->reached QG.entry_call start YaV first ->
YbP first bo arr pl rows n bs cell ->
Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->
reached QG.entry_call start Yal en ->
evaluate(Yal,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
YA8 start bo arr pl rows n bs cell raw stable rcs en ->
YjHz en fin rv lower site ls mid val caller z u mark ->
Yl5g caller u stable/\Yl1P start lower en caller u fin bo arr pl rows n bs cell raw stable rcs ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->
Yl1U start low ->message_rows start low ->YkiN start low ->Yl1X start(low+13) ->
(forall caller,reached QG.entry_call start Yeu caller ->YkiF caller(fun _=>True)) ->
block_rows raw stable en ->block_rows raw stable fin/\ Yl5g en fin stable.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path(ReceiptAdded&Lists)Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top&
Pt& (RCap&SCap) &VecE&World& (LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front) &Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_& ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=YiA raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(HdRS:w2n raw+24<=w2n rdata/\w2n rdata+8*rcap<=w2n tx/\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? &_&_&_& (_&_&_& ? &_) &_);auto. }
destruct HdRS as(HdR&EdR&EdS).
 
pose proof(Yn _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YAJ _ _ _(YP _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)
by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State
(YjpW _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))
as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3) &_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_&
_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yo in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_& (Jc&_) &_).
assert(log3=log1).
{ rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YP _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
 
destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yo in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&FRn&_& (EdR1&_)) & (VWs&_&_&_& (EdS1&_))).
destruct(words_same en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(YP _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))
as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yo in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:good_rows(row_below hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up tx hC w _ Bw);lia].
unfold Yj in*;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YB;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yl19 caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:YjZs(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q& [] &_)]. }
assert(RowsU:rows_state(row_below hC)u raw stable).
{ refine(rows_after_message input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs
log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC
D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3
(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU) &ApartU).
assert(hU=topU)by(unfold Yo in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(words_same u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(Yj64 caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YB;rewrite Yq by lia;lia. }
split;[|destruct ReceiptAdded as(num&Before&After&Bound);exists num;split;[|split;[|exact Bound]]].
2: { unfold Yj in Before|- *;rewrite MemC,(SameM stable 24(stable+n2w 8)%w)in Before.
- exact Before.
- right;right;left;split;reflexivity.
- apply head_contained with(d:=tx);[exact(Vtx stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|lia]. }
2: { unfold Yj;rewrite(KF stable 24 8)by(first[right;right;left;split;reflexivity|lia]);exact After. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[exact AlU|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold Yfa,Yj in*.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up hC top w _ Bw);lia].
unfold Yj in*;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold Yfa,Yj in*;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End QdTq.

Module QdTr.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdCk QdD0 QdN QdRm QdRl Qd6u QdD1 QdCC.


Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.


Import QdDW QdHD QcvI QcvF QdHN Qre Qde Qcn QeM QJm Qyv Qlh QdRR QdRt QdRu QdRz QdRx QdRy QdRv QdN4 QdMy QdN6 QdMk QdS1 QdS2 QdS4 QdRK QdRS QdRk QE6 QeO.
Local Opaque evaluate Yi guestAst.
 
Import QdS5 QdTp QdTq QdTl QdMf QdLo Qav.
Definition receipt_rows(raw stable:word 64)(s:S):=
block_rows raw stable s/\exists hp num,Yo s hp/\Yj s stable 8=panSem.Word(n2w num) /\
num<dimword 64/\ (num=0 \/2701131776+22000*num<=w2n hp).
Lemma Yl5i s t raw stable hp top:
Yo s hp ->Yo t top ->2701131776<=w2n hp ->w2n hp+22000<=w2n top ->
receipt_rows raw stable s ->block_rows raw stable t/\ Yl5g s t stable ->receipt_rows raw stable t.
Proof.
intros Hp Ht Lo Grow(_&h0&num&H0&Old&Small&Count) (Rows&j&A&Z&Bound).
assert(h0=hp)by(unfold Yo in H0,Hp;rewrite Hp in H0;now injection H0);subst h0.
rewrite Old in A;injection A as E.
rewrite !N.mod_small in E by lia;subst j.
split;[exact Rows|exists top,(num+1);split;[exact Ht|split;[exact Z|split;[exact Bound|right;lia]]]].
Qed.
Theorem rows_carried input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yhu start(high+1) ->Yf4 start(high+1) ->
Y4G start(high+1) ->YjJt start(high+1) ->rows_ready start high ->
Yl09 start bo arr pl rows n bs c raw stable rcs ->
Yl1j start(high+1)bo arr pl rows n bs c raw stable rcs(receipt_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YJG start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs(Rs&h0&num&H0&Sz&Bd&Cnt).
destruct(Yk9v start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_& ((rdata&rn&rcap&sdata&sn&scap&_&_& (_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_)) &_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
split.
2: { assert(h0=hp)by(unfold Yo in H0,H;rewrite H in H0;now injection H0);subst h0.
exists top,num;split;[exact T|split;[|split;[exact Bd|lia]]].
destruct Rs as(h1&d&m&cap&d2&m2&cap2&H1&_&_&_&_&_&_&_&_&_&Hd&Ed&_).
assert(h1=hp)by(unfold Yo in H1,H;rewrite H in H1;now injection H1);subst h1.
pose proof(w2n_lt hp);unfold Yj in*;rewrite Keep;[exact Sz| | | ];rewrite Yq by lia;lia. }
refine(block_rows_framed raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
pose proof(Yl1s input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)as Fresh.
split;[exact(fresh_rows bo arr raw stable t Fresh)|].
destruct Fresh as(rd&sd& (hp&H&_&_&_& ((_&W&_) &_)) &_).
exists hp,0;split;[exact H|split;[exact W|split;[vm_compute;reflexivity|left;reflexivity]]].
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(YjI0 start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YkYz start u high M(Yae _ _ _ D)U P ltac:(lia)Ru)as(hp&fp&sp&Ptr&Ord).
destruct(body_grows u v hp fp sp rv(path_mapped _ _ _ _ M Ru)Ptr Ord Run)as(top&Ht&Grow&_).
refine(Yl5i u v raw stable hp top(proj1 Ptr)Ht(proj1 Ord)Grow Ys _).
refine(QdTq.rows_through_step input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark
D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers(proj1 Ys)).
refine(QdTp.transaction_lists input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la
D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjpW _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjpW _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
End QdTr.

Module QdTs.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdCk QdD0 QdN QdRm QdRl Qd6u QdD1 QdCC.


Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.


Import QdDW QdHD QcvI QcvF QdHN Qre Qde Qcn QeM QJm Qyv Qlh QdRR QdRt QdRu QdRz QdRx QdRy QdRv QdN4 QdMy QdN6 QdMk QdS1 QdS2 QdS4 QdRK QdRS QdRk QE6 QeO.
Local Opaque evaluate Yi guestAst.
 
Import QdS5 QdTr QdHC QdRM QdRK.
Definition Yl5j(start:S)(lower:N):=
forall b last,reached QG.entry_call start YaV b ->reached YaV b Yfp last ->lower<=clock last ->
exists bo arr pl rows n bs c raw stable rcs nib,
Yl09 start bo arr pl rows n bs c raw stable rcs/\
Ya last(strlit "pl")pl/\
FLOOKUP(globals last)YaH=Some(ValWord nib) /\FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
w2n nib+64<=w2n c/\w2n nib+64<=w2n pl/\
Yk97 start last bo arr pl rows n bs c/\
YA8 start bo arr pl rows n bs c raw stable rcs last/\
Y8V last bo arr/\receipt_rows raw stable last.
Theorem exit_facts_at input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->low+17<=clock start ->
YD QG.entry_call start(low+1) ->YC QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->Yl5j start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts) &_);destruct(Facts ltac:(lia))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Yk0W input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(rows_ready_holds input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(Yl1y input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>receipt_rows raw stable)D U P Seeds Rest Txs Scans Writes
(fun bo arr pl rows n bs c raw stable rcs At=>QdTr.rows_carried input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)
b last Rb Rl Tl)
as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Rows))))))))).
Qed.
 
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem covered_exit_facts_hold:covered_starts(fun _ _ s0 k=>YjG 17 s0 k ->Yl5j(set_clock k s0)(1+1)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)
by(intros p s r t A Q;exact(YkhS 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(exit_facts_at input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End QdTs.

Module QdTt.
Import Qb8t Q4b QHB Q2o Qac QCn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QarF QPW.












Import Qaf Qcm QbH QbC QkB QEX QgC Qw6 Qa4 QaF Qcx Qix Qap QbB Qce QaY Qpj QlB QcIA Qcy.




Import QZL QXw QsB Qaei Qaer Qao QU Qac Qaem Qaeu Qaev QBy Qaex Qaez.


Import Qaeq QafH QafL.


Import QahR Qq3 QGh QiW QnV QBK QaJS.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5.

Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk QafG QmB Qaee Qaef Qaey QwL QeM QeO QJm Qfm QiJ Qlh Qyv QaM QvD Qaa Qa2 QahP Qag9 QagA QdRT QdRi Qcq4 Qcpt Qcps Qcb QdMp QdRU QdRb QdRg QdRh QaE Qat.

Local Opaque evaluate Yi guestAst source_work.
 
Import QdTk QdTs QdTr QdTj QdNa QdRk QdS5.
Definition Yl5k(s:S) :=exists e bo st n,
reached Qrm.request_site e YQW s/\ mapped e/\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ Yj e bo 72=panSem.Word st/\ Yj e st 8=panSem.Word(n2w n) /\ n<=11439.
Lemma Yl5l:covered_starts(fun _ _ s0 k=>YjG 17 s0 k ->
forall s r t,reached QG.entry_call(set_clock k s0)YQW s ->
evaluate(YQW,s)=(r,t) ->Yl5k s).
Proof.
pose proof(QdTs.covered_exit_facts_hold Qfm.Yc3 QiJ.YfK)as Exits.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ YkOC(YaA _ _ YfK Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t As E.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZs input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl5f start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhS 17 s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _ Rest)as Z;lia. }
assert(Cl:1+1<=clock last)by(pose proof(YaE _ _ _ _(Yac _ _ _ _ Way));lia).
destruct(Exit Late b last Rb Tail Cl)as(bo&arr&pl&rows&n&bs&cell&raw&stable&rcs&nib&V&Pl&Nib&N0&Nc&Np&C&L&A&Receipts).
assert(Cap:exists num,Yj last stable 8=panSem.Word(n2w num) /\num<=11439).
{ destruct Receipts as((hpEnd& ? & ? & ? & ? & ? & ? &HEnd&MaxEnd&_) &hp&num&Hp&W&_&Bound).
assert(hp=hpEnd)by(unfold Yo in HEnd,Hp;rewrite HEnd in Hp;now injection Hp);subst hp.
change(w2n hpEnd<=2952790016)in MaxEnd;exists num;split;[exact W|lia]. }
destruct(QdTk.loop_tail_to_requests input ctxt s0 k 1 b last e bo arr pl rows n bs cell raw stable rcs nib D U1 P1 Seeds(Yl15 input ctxt s0 k 1 D U1 P1)V Rb Tail Pl Nib N0 Nc Np C L A Cap Way Ce)as(bo0&st&cnt&Props).
exists e,bo0,st,cnt;split;[exact Rest|split;[|exact Props]].
exact(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Tail) (Yac _ _ _ _ Way)).
Qed.
End QdTt.

Module QdTu.
Import alist.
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
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV.

Import QPl Qq4 QmK QaYc Qb0 QaY QaM Qai Qa2 Qrm QdTj QdNa QQO Qax.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QdRT.
Definition local_calls f:=tail_member f&&Yl5e f.
Lemma YknM:forallb(YaG scan_mark local_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkaA:excludes_site(fun _=>false)local_calls Yh1=true/\
forallb(YaG(fun _=>false)local_calls)(functions guestAst)=true/\
excludes_site scan_mark local_calls YyC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yl5m {F}(s sys:state 64 F):mapped s ->reached request_site s YQW sys ->
exists en,lreach Yh1 en YQW sys/\ globals en=globals s/\ memory en=memory s.
Proof.
intros M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq YAo YyC)in E;inversion E;subst.
- destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold YAo in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yh1,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split.
exact(YMG scan_mark local_calls Yh1(set_locals ls(dec_clock u))YQW sys YknM(proj1(proj2 YkaA)) (proj1 YkaA) (proj1 M)Rest eq_refl).
split;reflexivity.
- pose proof(YaT _ _ YknM YyC _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E))) (proj2(proj2 YkaA))Next)as Bad;discriminate Bad.
Qed.
End QdTu.

Module QdTv.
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
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP.

Import QaS6 QaRv QaIk Qdl Qds.
Lemma Yl5n {F}(s:state 64 F)j n:
j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nr")(n2w n) ->
eval s(Yc7j "nr")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc7j loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold Ye5 in*;
change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;
repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.

Import QdNa QdY.
Definition Yl5o {F} n(s:state 64 F)j:=j<=n/\ Ya s(strlit "i")(n2w j) /\ Ya s(strlit "nr")(n2w n).
Lemma Yl5p {F}(x y:state 64 F)n j w r:
n<=31457280 ->Yl5o n x j ->eval x YkoD=Some(ValWord w) ->w<>n2w 0 ->
evaluate(YUY,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Yl5o n y(j+1).
Proof.
intros Small(Le&I&Nn)G Nz Run Active.
change(eval x(Yc7j "nr")=Some(ValWord w))in G.
rewrite(Yl5n x j n Le ltac:(change(n<=4294967296);lia)I Nn)in G.
destruct(j<?n)eqn:C;[apply N.ltb_lt in C|injection G as<-;contradiction].
pose proof(YhS(strlit "i")YUY 1 eq_refl(dec_clock x)_ I)as Delta.
rewrite Run in Delta.
destruct Active as[->| ->];[|exact(False_ind _ Delta)].
split;[lia|split].
- rewrite word_add_n2w in Delta;exact Delta.
- unfold Ya;rewrite(Ybk(strlit "nr")YUY eq_refl _ _ _ Run Logic.I);exact Nn.
Qed.
End QdTv.

Module QdTw.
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
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP.

Import QaS6 QaRv QaIk Qdl Qds QdTv QdNa Qa2 Qoo Qel QtA QY QcX QQF QSR.
Lemma Yl5q {F} n(s u:state 64 F):
n<=31457280 ->Yl5o n s 0 ->lreach YQW s YQW u ->exists j,Yl5o n u j.
Proof.
intros Small Initial Path.
destruct(QtA.YdPG YkoD YUY s(fun st=>exists j,Yl5o n st j)YQW u(ex_intro _ 0 Initial)ltac:(intros x y r w(j&Cur)Guard Nz Cl Run Live;exists(j+1);exact(Yl5p x y n j w r Small Cur Guard Nz Run Live))Path)
as[(_&H)|(x&w&_&_&_&Bad)].
- exact H.
- pose proof(Yfts _ _(QQF.lreach_sub _ _ _ _ Bad))as Fail;exfalso;apply(N.lt_irrefl(psize YUY));eapply N.lt_le_trans;[|exact Fail];vm_compute;reflexivity.

Qed.
Lemma cursor_at {F} n(s u:state 64 F)bo st:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yj s bo 72=panSem.Word st ->
Yj s st 8=panSem.Word(n2w n) ->n<=31457280 ->
lreach YkoC s YQW u ->exists j,Yl5o n u j.
Proof.
intros Bo Slot Count Small Path.
unfold YkoC,Yh in Path;cbn[guestFn_process_general_purpose_requests body]in Path.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Path)as[(Bad&_)|(a&A&Pa)];[discriminate Bad|].
destruct(Yg0 _ _ _ A)as(va& ->).
lazymatch type of A with eval ?p(panLang.Load One ?e)=_=>pose proof(Ymk p e(bo+n2w 72)%w _ ltac:(cbn[eval OPT_MMAP];rewrite Bo;reflexivity)A)as Eq end.
unfold Yj in Slot;rewrite Slot in Eq;injection Eq as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Pa)as[(Bad&_)|(b&B&Pb)];[discriminate Bad|].
destruct(Yg0 _ _ _ B)as(vb& ->).
lazymatch type of B with eval ?p(panLang.Load One ?e)=_=>pose proof(Ymk p e(st+n2w 8)%w _ ltac:(cbn[eval OPT_MMAP set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)B)as Eq2 end.
change(Yj s st 8=panSem.Word vb)in Eq2;rewrite Count in Eq2;injection Eq2 as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Pb)as[(Bad&_)|(c&C&Pc)];[discriminate Bad|].
destruct(Qel.YmY _ _ _ _ _ _ _ _ Pc)as[(Bad&_)|(p&ls&rt&val&z&_&_&_&Pd)];[discriminate Bad|].
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Pd)as[(Bad&_)|(d&D&Pe)];[discriminate Bad|].
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Pe)as[(Bad&_)|(e&E&Pf)];[discriminate Bad|].
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Pf)as[(Bad&_)|(f&H&Pg)];[discriminate Bad|].
injection H as<-.
destruct(Qel.lreach_seq _ _ _ _ _ Pg)as[(Bad&_)|[Loop|(mid&_&L)]];[discriminate Bad| |].
- refine(Yl5q n _ u Small _ Loop);split;[lia|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity].
- pose proof(QQF.lreach_sub _ _ _ _ L)as Fail;vm_compute in Fail;intuition discriminate.
Qed.
End QdTw.

Module QdTx.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Definition Yl5r(c:word 64):N:=37-N.log2(w2n c+1).
Lemma Yl5s(c n:word 64):w2n n<=YcP ->
(if word_cmp Lower c(n+n2w 192)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->
Yl5r(c*n2w 2+n2w 1024)%w<Yl5r c.
Proof.
intros D G. unfold YcP in D.
destruct(word_cmp Lower c(n+n2w 192)%w)eqn:B;[|contradiction].
cbn[word_cmp]in B;rewrite word_lo_w2n in B;apply N.ltb_lt in B.
rewrite sum_value in B by(unfold wrap;change(w2n(n2w 192:word 64))with 192;lia).
change(w2n(n2w 192:word 64))with 192 in B.
assert(E:w2n(c*n2w 2+n2w 1024)%w=w2n c*2+1024).
{ rewrite<-(n2w_w2n c)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
unfold Yl5r;rewrite E.
pose proof(N.log2_le_mono(2*(w2n c+1)) (w2n c*2+1024+1)ltac:(lia))as L.
rewrite N.log2_double in L by lia.
assert(U:N.log2(w2n c+1)<37)by(apply N.log2_lt_pow2;[lia|change(2^37)with 137438953472;lia]).
lia.
Qed.
Eval vm_compute in(Y0N,YSL,receipt_extra).

Definition Yl5t(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with
| [_;_;panSem.Val(Word n)]=>w2n n<=YcP|_=>False end.
Lemma Yl5u F:@spec_ok F(strlit "memcpy") (priced(fun _=>YSL)Yl5t).
Proof.
intros ps p sh D s w vs kx kr M V L Shape[X R].
refine(Y9Q F _ _ _ D s w vs kx kr M V L Shape _).
rewrite(proj2 scan_code_lookup)in D;injection D as<- <- <-.
destruct vs as[|[[d]|?|? ?] [|[[src]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Shape.
split;[intros k K;apply X;exact(N.le_trans _ _ _ K(YkoF _))|].
intros v u k K I;apply R;[exact(N.le_trans _ _ _ K(YkoF _))|].
cbn[copied]in I;cbn[Yl5t];unfold inside in I;lia.
Qed.
Definition log_specs:specs:=[(strlit "extract_deposit_data",Ygo Y0N);(strlit "alloc",Ygo 100);(strlit "memeq",priced YbKJ(fun _ _=>True));
(strlit "memcpy",priced(fun _=>YSL)Yl5t)].
Lemma log_specs_ok F:@specs_ok F log_specs.
Proof.
apply specs_cons;[exact(Yy1 F _ _ _ _ _ YkoE(YkoB F _ _ _ YkoE))|].
apply specs_cons;[apply Y0w|apply specs_cons;[apply Ykfz|apply specs_cons;[apply Yl5u|apply specs_nil]]].
Qed.
End QdTx.

Module QdTy.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdTx.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>Yl5r c|_=>0 end.

Definition advance(b n:panSem.v 64):N:=match b,n with
|Val(Word x),Val(Word y)=>YcP+1-w2n(x+y)%w
|_,_=>0 end.
Definition Yl5v:=Y0N*(YcP+1).
Definition Yl5w:=YSL+Y0N+Yl5v.
Definition money c b n:=Yl5w*potential c+Y0N*advance b n.
Local Opaque Y0N YSL.
Lemma Yl5x b n:advance b n<=YcP+1.
Proof. unfold advance;destruct b as[[x]| |],n as[[y]| |];lia. Qed.
Lemma Yl5y c(b n:word 64):
w2n(b+n)%w<=YcP ->
Y0N+money c(ValWord b)(ValWord(n+n2w 192)%w)<=money c(ValWord b)(ValWord n).
Proof.
intros R;unfold money;cbn[advance ValWord];rewrite WORD_ADD_ASSOC.
rewrite sum_value by(change(w2n(n2w 192:word 64))with 192;unfold YcP,wrap in*;lia).
change(w2n(n2w 192:word 64))with 192.
assert(L:Y0N*(1+(YcP+1-(w2n(b+n)%w+192)))<=Y0N*(YcP+1-w2n(b+n)%w))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L;lia.
Qed.
Lemma Yl5z c d b n b' n':potential d<potential c ->
YSL+Y0N+Y0N*advance b' n' +Yl5w*potential d<=money c b n.
Proof.
intros H;pose proof(N.mul_le_mono_l(N.succ(potential d)) (potential c)Yl5w ltac:(lia))as L.
change(Yl5w*N.succ(potential d)<=Yl5w*potential c)in L;rewrite N.mul_succ_r in L.
pose proof(N.mul_le_mono_l _ _ Y0N(Yl5x b' n')).
unfold money,Yl5w,Yl5v in*;lia.
Qed.
End QdTy.

Module QdTz.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qaa.

Import QJ QaP Qay QcK QaD.
Lemma path_mapped {F} root(s:state 64 F)p t:
mapped s ->reached root s p t ->mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;
match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact(YQ _ src dst _ E IHR)end.
Qed.
Lemma binding_return_frame {F} k sh f args q root(start s t:state 64 F)ret:
reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcQ s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root(start s t:state 64 F)ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v/\ shape_of v=sh/\ reached root start q(set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=YcQ s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
Fixpoint no_return(p:prog 64):bool:=match p with
|Seq a b=>no_return a&&no_return b
|If _ a b=>no_return a&&no_return b
|Raise _ _=>true
|_=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(Yio _ H _ _ _ E)as Bad;contradiction].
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
Definition Yl60:=strlit "out".
Definition marked_copy(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "memcpy")|_=>false end.
Fixpoint YddD(p:prog 64):option(prog 64):=
if marked_copy p then Some p else match p with
|Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(k=Yl60)then None else YddD q
|Seq a q=>if no_return a&&framed Yl60 a then YddD q else None
|_=>None end.
Lemma Yl61 {F} p target:YddD p=Some target ->
forall root(start s t:state 64 F)ret dest,mapped start ->reached root start p s ->
FLOOKUP(locals s)Yl60=Some dest ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last:state 64 F,mapped u/\ FLOOKUP(locals u)Yl60=Some dest/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret dest M Path Slot Run;
cbn[YddD]in Check;
match type of Check with(if ?test then _ else _)=_=>destruct test eqn:Test in Check end;
try solve[injection Check as<-;exists st,fin;exact(conj(path_mapped _ _ _ _ M Path)(conj Slot Run))];try discriminate.
- destruct(bool_decide _)eqn:Diff;[discriminate|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E&_).
eapply IHp;[exact Check|exact M|exact R| |exact E].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[unfold bool_decide in Diff;destruct(decide _)in Diff;congruence|exact Slot].
- destruct(no_return p1&&framed Yl60 p1)eqn:Fall;[|discriminate].
apply Bool.andb_true_iff in Fall as[N Fr].
destruct(Qay.Ydq p1 p2 st fin ret(no_return_sound _ N)Run)as(mid&A&B).
eapply IHp2;[exact Check|exact M|eapply reached_child;[exact Path|eapply seq_right_run;exact A]| |exact B].
rewrite(Ybk Yl60 p1 Fr _ _ _ A Logic.I);exact Slot.
- destruct(bool_decide _)eqn:Diff;[discriminate|].
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E&_).
eapply IHp;[exact Check|exact M|exact R| |exact E].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[unfold bool_decide in Diff;destruct(decide _)in Diff;congruence|exact Slot].
Qed.
Definition Yl62:=Eval vm_compute in match YddD(Yh guestFn_extract_deposit_data)with Some p=>p|None=>panLang.Skip end.
Lemma Yl63:YddD(Yh guestFn_extract_deposit_data)=Some Yl62.
Proof. vm_compute;reflexivity. Qed.
End QdTz.

Module QdU0.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.


Import QJ QdTz QmH.
Definition Yl64:specs:=[(strlit "memcpy",returns copied)].
Lemma Yl65 F:@specs_ok F Yl64.
Proof. apply specs_cons;[apply YkPS|apply specs_nil]. Qed.
Lemma Yl66(d:word 64)w:
goes Yl64 20 Yl62[(Yl60,ValWord d)]w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ _=>True) (fun _ _ _=>w2n d<=YcP).
Proof.
unfold Yl62,Yl64,Yl60;walk;try exact Logic.I.
match goal with H:copied(Val(Word d)::_)_|- _=>change(inside d 48)in H;unfold inside in H;lia end.
Qed.
Definition deposited(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with
|[_;_;Val(Word d)]=>w2n d<=YcP|_=>True end.
Lemma Yl67 F Y0N(Price:@Ycm F YI(Yh guestFn_extract_deposit_data)Y0N):@spec_ok F(strlit "extract_deposit_data") (priced(fun _=>Y0N)deposited).
Proof.
intros ps p sh Decl s w vs kx kr M V L Shape[X R]r t j E Nt W.
assert(D:FLOOKUP Yi(strlit "extract_deposit_data")=Some([(strlit "data",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_extract_deposit_data,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as<- <- <-.
pose proof(Price s r t j M E Nt W)as Cost.
destruct r as[[]|];try exact(X j Cost).
exists {|wm:=memory t;wg:=fun x=>FLOOKUP(globals t)x|};split;[split;[reflexivity|intros;reflexivity]|apply R;[exact Cost|]].
destruct vs as[|a[|b[|[[d]| |] [|vv rest]]]];try exact Logic.I.
destruct(Yl61 _ _ Yl63 _ _ _ _ _(ValWord d)M(reached_root _ _)ltac:(rewrite L;reflexivity)E)as(u&z&Mu&Dest&Run).
set(ww:={|wm:=memory u;wg:=fun x=>FLOOKUP(globals u)x|}).
assert(Vu:YM1 u ww)by(split;[reflexivity|intros;reflexivity]).
assert(Env:env_is u[(Yl60,ValWord d)]).
{ intros x y vv Ax B;cbn[assoc]in Ax;destruct(YeO x Yl60)as[->|];[congruence|discriminate]. }
destruct(YaN YI Yl62 u)as[i Work].
destruct(@goes_sound F Yl64 20(Yl65 F)Yl62 u _ ww 0 _ _ _ _ Mu Env Vu(Yl66 d ww)_ _ _ Run ltac:(discriminate)Work)as(_&_&Paid).
exact Paid.
Qed.
End QdU0.

Module QdU1.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdTx QdTy QdU0.
Definition log_specs:specs:=[(strlit "extract_deposit_data",priced(fun _=>Y0N)deposited);(strlit "alloc",Ygo 100);(strlit "memeq",priced YbKJ(fun _ _=>True));
(strlit "memcpy",priced(fun _=>YSL)Yl5t)].
Lemma log_specs_ok F:@specs_ok F log_specs.
Proof.
apply specs_cons;[exact(Yl67 F Y0N(YkoB F _ _ _ YkoE))|].
apply specs_cons;[apply Y0w|apply specs_cons;[apply Ykfz|apply specs_cons;[apply Yl5u|apply specs_nil]]].
Qed.


Definition log_base:N:=3700.
Definition log_next(c b n:panSem.v 64)(l:env)(_:world)(j:N):Prop:=
exists d x y,assoc cap_key l=Some d/\ assoc(strlit "dep")l=Some x/\ assoc(strlit "dep_n")l=Some y/\
j+money d x y<=log_base+money c b n.
Local Opaque YSL Y0N.
Lemma log_go(c b n:panSem.v 64)w:
goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",n);(strlit "dep",b)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c b n) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YUY,YQW,YkoC,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkoG in*;try exact I.
all:unfold log_next,cap_key;eexists _,_,_;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
all:unfold after,log_base in*;try lia.
all:try solve[match goal with H:deposited[_;_;Val(Word(?x+?y)%w)]_|- _<=_+money ?a _ _=>cbn[deposited]in H;pose proof(Yl5y a x y H)as Bound;unfold ValWord in Bound;lia end].
all:try solve[match goal with H:Yl5t[_;_;Val(Word ?len)]_,G:(if word_cmp Lower ?cap _ then _ else _)<>_|- _=>
cbn[Yl5t]in H;pose proof(Yl5s cap len H G)as Step;
match goal with|- _+money ?d ?x ?y<=_+money ?a ?p ?q=>pose proof(Yl5z a d p q x y ltac:(cbn[potential ValWord];lia));unfold money in*;lia end end].
Qed.
Definition value_at {F}(s:state 64 F):=match FLOOKUP(locals s)cap_key with Some v=>v|None=>ValWord(n2w 137438953472)end.
Definition Yl68 {F}(s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>panSem.RStruct[]end.
Definition balance {F}(s:state 64 F):=money(value_at s) (Yl68 s(strlit "dep")) (Yl68 s(strlit "dep_n")).
Lemma credit_le {F} (s:state 64 F)l c b n:env_is s l ->
assoc cap_key l=Some c ->assoc(strlit "dep")l=Some b ->assoc(strlit "dep_n")l=Some n ->
balance s<=money c b n.
Proof.
intros A C B Nn;unfold balance,money,value_at,Yl68;apply N.add_le_mono;apply N.mul_le_mono_l.
- destruct(FLOOKUP _ _)as[x|]eqn:H;[rewrite(A _ _ _ C H);lia|apply N.le_0_l].
- destruct(FLOOKUP _(strlit "dep"))as[x|]eqn:H;[rewrite(A _ _ _ B H)|apply N.le_0_l].
destruct(FLOOKUP _(strlit "dep_n"))as[y|]eqn:J;[rewrite(A _ _ _ Nn J);lia|destruct b as[[z]| |];apply N.le_0_l].
Qed.
Lemma log_row_next {F}(s t:state 64 F)j:
mapped s ->evaluate(log_row,s)=(None,t) ->
source_work YI log_row s=Some j ->
j+balance t<=log_base+balance s.
Proof.
intros M E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YM1 s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,value_at s);(strlit "dep_n",Yl68 s(strlit "dep_n"));(strlit "dep",Yl68 s(strlit "dep"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(YeO x cap_key)as[->|].
- injection D as<-;unfold value_at;now rewrite U.
- destruct(YeO x(strlit "dep_n"))as[->|];[injection D as<-;unfold Yl68;now rewrite U|].
destruct(YeO x(strlit "dep"))as[->|];[injection D as<-;unfold Yl68;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go _ _ _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&x&y&D&X&Y&Pay).
exact(N.le_trans _ _ _(proj1(N.add_le_mono_l _ _ j) (credit_le _ _ _ _ _ Env D X Y))Pay).
Qed.
End QdU1.

Module QdU2.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat.
Open Scope N_scope.

 
Theorem Yl69 {F} charge g body(inv:state 64 F ->N ->Prop)price(credit:state 64 F->N) (fund:forall s n,inv s n->credit s<=n)
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall j,source_work charge body(dec_clock s)=Some j ->
match r with
|None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ charge(While g body)+j+m<=n
|Some panSem.Break=>False|_=>j<=n+price end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k+(match r with None=>credit t|_=>0 end)<=charge(While g body) +price+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W. pose proof(fund _ _ I)as Fund.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection E as<- <-;injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection E as<- <-;injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as next.
destruct(YaN charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try contradiction;try solve[injection E as<- <-;injection W as<-;lia].
all:destruct next as(m&smaller&next&Paid);
destruct(YaN charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;lia.
Qed.
End QdU2.

Module QdU3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=
if bool_decide(f=strlit "op_dispatch")then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"rlp_item"]then 1%nat else O.
Definition reserve(f:funname) :nat:=
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "compute_jumpdests")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"_decode_witness_node_body"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"divmnu";"run_frames";"process_general_purpose_requests";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a||calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q
|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(mark n b)
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(prefix(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End QdU3.

Module QdU4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import QdU3 QcJ7.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with
|panLang.Break|While _ _=>false
|Seq x y|If _ x y=>straight x&&straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call(Some(_,Some(_,(_,h))))_ _=>straight h
|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick=>true|_=>false end.
Fixpoint flows(b:Z) (allow:funname->Z) (p:prog 64):Z*Z:=
let own:=Z.of_N(bare p)in
match p with
|Seq x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in
(own+Z.min(if is_t x then 200+g else g) (a+h),own+a+c)
|If _ x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in
(own+Z.min 0(Z.min g h),own+Z.min a c)
|Dec _ _ _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0 g,own+a)
|While _ q=>let g:=own+Z.min 0(fst(flows b allow q)-b)in(g,if straight q then own else g)
|Call k f _=>let g:=own+Z.min 0(allow f-b+match k with Some(_,Some(_,(_,h)))=>Z.min 0(fst(flows b allow h))|_=>0 end)in(g,g)
|DecCall _ _ f _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0(allow f-b+Z.min 0 g),own+allow f-b+a)
|Tick=>(own-b,own-b)
|_=>(own,own)end.
Definition surplus b allow p:=fst(flows b allow p).
Definition reserve_get(table:fmap funname Z)f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Fixpoint safe b allow(p:prog 64):bool:=match p with
|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x&&safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(flows b allow q))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p&& (allow f<=?surplus b allow p).


Definition improve b(a:funname->Z):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->Z:=match n with O=>QcJ7.guest_allow|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 5 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 5 a5.

Lemma allowance_ok:List.forallb(ok 5 a5)(functions shadow)=true/\ a5(strlit "main")= -16.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true/\ allow name<=surplus b allow p.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];split;[exact A|apply Z.leb_le,B].
Qed.
Lemma rate_lookup name args p rt:FLOOKUP shadow_table name=Some(args,(p,rt)) ->
valid p=true/\ a5 name<=surplus 5 a5 p.
Proof. exact(checked_lookup(functions shadow)5 a5 name args p rt(proj1 allowance_ok)). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:
code s=shadow_table ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true/\ a5 name<=surplus 5 a5 p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP shadow_table name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque shadow_table a5 bare evaluate.
End QdU4.

Module QdU5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Import QdU4 QO8.
Local Opaque evaluate.
Lemma no_brk {F} p:straight p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;
try solve[exact(YaIS _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Section Simulation.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->
let balance:=(Z.of_N k+5*Z.of_N(clock(snd out))-5*Z.of_N(clock st))%Z in
(fst(flows 5 a5 p)<=balance)%Z/\
(fst out=None -> (snd(flows 5 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=shadow_table ->
f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:
is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut.
Proof. intros T E;destruct p;try discriminate T.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(clock st=?0);congruence. Qed.
Ltac cash:=
unfold paid in*;cbn[fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;
let Nt:=fresh in intro Nt;try solve[exfalso;apply Nt;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence))end;
repeat match goal with H:_/\ _|-_=>destruct H end;
try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>exfalso;apply Nt;f_equal;exact(tick_exit _ _ _ _ T H)end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in*end;(split;[|let D:=fresh in intro D;try discriminate D]);
repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;lia.
Lemma priced_layer lower: (forall p,priced_run lower p) ->
forall p,priced_run(work_layer bare lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>
pose proof(YDQ q 0 eq_refl st)end;
cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
cbn[work_layer]in W.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer bare lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer bare lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer bare lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer bare lower q t)eqn:A; [|discriminate W];
match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yao in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer bare lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Yli]in W;
try solve[injection W as<-;cash].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;
try solve[injection W as<-;cash].
all:repeat match goal with
| |- context[if ?test then _ else _] =>destruct test
|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)
end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;
try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as<-;cash.
- rename V into V2. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:
valid p=true ->code s=shadow_table ->source_work bare p s=Some k ->
paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbL bare d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QdU5.

Module QdU6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdU1 QdTx QbS QdU2 QdU5.
Definition left {F}(r:option(panSem.result 64))(s:state 64 F):=match r with None=>balance s|_=>0 end.
Definition carries {F}(p:prog 64)(n:N):=forall(s:state 64 F)r t h,mapped s->evaluate(p,s)=(r,t)->r<>Some TimeOut->source_work YI p s=Some h->h+left r t<=n+balance s.
Lemma capacity_window {F} guard base key scale stride byte:
Ya9f log_row=Some(byte,indexed_address base key scale) ->
nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->
0<stride*scale<=32 ->
let cost:=YI(While guard log_row)in @carries F(While guard log_row) (cost+YkoH+(cost+log_base)*Yjo(stride*scale)).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y05 base key scale stride st).
set(fuel:=fun st=>(cost+log_base)*rank st+balance st).
assert(bound:h+left r t<=cost+YkoH+fuel s).
{ eapply(Yl69 YI guard log_row(fun st k=>mapped st/\ k=fuel st)YkoH balance);
[intros st z[_ ->];unfold fuel;lia| |split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt j J.
pose proof(YkoI F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia|exact(QdU5.no_brk log_row eq_refl _ _ B)].
all:destruct(Ya9g _ _ _ _ _ _ read B ltac:(auto))as[val V];
destruct(Y7y _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);
destruct(Ya7H _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
pose proof(log_row_next(dec_clock st)u j Map B J)as Pay;change(balance(dec_clock st))with(balance st)in Pay.
assert(L:rank u<rank st).
{ unfold rank,Y05;rewrite(Yus _ _ _ _ _ scale p' i'),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya24;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u);split;[unfold fuel;lia|split;[split;[exact(YQ _ _ _ _ B Map)|reflexivity]|unfold fuel;fold cost;lia]].
}
unfold fuel in bound;assert(S:rank s<=Yjo(stride*scale)).
{ unfold rank,Y05.
unfold Yjo;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywk;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
End QdU6.

Module QdU7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdTy QdU1 QdTx QbS QdU6.
Local Open Scope fmap_scope.
Lemma paid_dec {F} key sh e q n:key<>cap_key ->key<>strlit "dep" ->key<>strlit "dep_n" -> @carries F q n -> @carries F(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Ne Nb Nn Q s r t k M E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;cbn[left];lia].
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s)_ _ _ M B Nt J)as P.
unfold left,balance,value_at,Yl68 in*;cbn[set_var set_locals locals]in*;rewrite !FLOOKUP_UPDATE in P;repeat(destruct(decide _)in P;[congruence|]).
destruct(FLOOKUP(locals s)key);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;repeat(destruct(decide _);[congruence|]);lia.
Qed.
Lemma paid_inc {F} x e:x<>cap_key ->x<>strlit "dep" ->x<>strlit "dep_n" ->@carries F(Assign Local x e)(YI(Assign Local x e)).
Proof.
intros N Nb Nn s r t k M E Nt W;rewrite Ybb in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;cbn[left];try lia.
unfold balance,value_at,Yl68;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[congruence|]);lia.
Qed.

Lemma seq_fee {F} p q a b:@carries F p a->@carries F q b->@carries F(Seq p q)(1+(a+b)).
Proof.
intros P Q s r t k M E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ _ M L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+balance s);cbn[left]in*;lia.
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ _ M L ltac:(discriminate)J)as X;cbn[left]in X.
pose proof(Q _ _ _ _(YQ _ _ _ _ L M)E Nt Hw).
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+balance s);lia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkoH+(4+log_base)*Yjo 8.
Theorem log_loop_work F:@carries F log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.

Theorem row_fee F:@carries F YUY(100+log_extra).
Proof.
assert(P:exists x,@carries F YUY x/\ x<=100+log_extra).
{ eexists;split. - do 4(eapply paid_dec;[discriminate|discriminate|discriminate|]). eapply seq_fee;[apply log_loop_work|apply paid_inc;discriminate]. - vm_compute;discriminate. } destruct P as(x&P&L);intros s r t k M E G W;specialize(P s r t k M E G W);lia.
Qed.
End QdU7.

Module QdU8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdTy QdU1 QdTx QbS QdU6 QdU7 QdTv.
Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*11439+(Yl5w*37+Yl5v).
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=11439 ->Yl5o n s i ->
mapped s ->evaluate(YQW,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YQW s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YI(While YkoD YUY)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(Yl5G YI YkoD YUY(fun st k=>mapped st/\ exists j,Yl5o n st j/\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map&x&Ix& ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhS(strlit "i")YUY 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(Yl5p st u n x v _ ltac:(lia)Ix G nz B ltac:(auto))as Next;
pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);
assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);
rewrite N.mul_add_distr_l,N.mul_1_r in L0;
exists(fuel u(x+1));unfold fuel;fold cost;rewrite<-L0;split;[lia|split;[exact(conj(YQ _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,Yl5r;destruct(value_at s)as[[m]| |];lia).
pose proof(Yl5x(Yl68 s(strlit "dep")) (Yl68 s(strlit "dep_n")))as D.
unfold fuel,balance,money in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*11439+(Yl5w*37+Yl5v));unfold Yl5v;nia.
Qed.
Print receipt_extra.
End QdU8.

Module QdU9.
Import alist.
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
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV.

Import QPl Qq4 QmK QaYc Qb0 QaY QaM Qai Qa2 Qrm QdTj QdNa QQO Qax.
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Import QdRT QdTt QdTu QdTw QdU8 QeO Qyv Qlh QY.
Theorem Yl6A:YjF YQW(4+QdU8.receipt_extra).
Proof.
refine(YkhR 17 _ _ _).
refine(YbZ _ _ _ Yl5l).
intros input ctxt s0 k Sites Late s r t j At M E Nt W.
destruct(Sites Late s r t At E)as(e&bo&st&n&Path&Me&Bo&Slot&Count&Small).
destruct(Yl5m e s Me Path)as(en&Run&G&Mem).
destruct(cursor_at n en s bo st ltac:(rewrite G;exact Bo)ltac:(unfold Yj;rewrite Mem;exact Slot)ltac:(unfold Yj;rewrite Mem;exact Count)ltac:(lia)Run)as(i&Cur).
exact(limited_receipt s t n i r j Small Cur M E Nt W).
Qed.
End QdU9.

Module QdUA.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaD Qaw QaP QaO QaG QZ Qad QvH Qaf QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QiY Qcv QfQ QfM Qcq Qn1 Qab QaK QfO QaV Qfl QdLo QaF5 QgT QbW Qac Qhq QbH Qi0 Qag Qaa Qau Qde Qcn Qai QaM Qcf QvD QAk QuO QnM QhV QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qja Qqs Qij QeM QeO Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QyV Qzh QdLU QdLQ QsD QmH QSw Qlh QdMX.

Import QsO QoV QaZ Qae Qcz Qav Qgk Qfp QdMf Qld QdMN QxA QxB QdNa QdNb.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QdNc QdU8.
Local Opaque QdU8.receipt_extra Ymv YQo.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:YiY root start YQo.
Theorem checked_paid s c:Yb7 C root start(Yh guestFn_process_unchecked_system_transaction)s ->YkoT s=Some c ->
Yb7 C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkoU C root start _ _ _ _ _ _ YkfF(YkoU C root start _ _ _ _ _ _ QKP.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkgU C _ _ _ root start(fun p n H=>YWv _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
Theorem requests_paid c t:Yb2 root start YQW(4+QdU8.receipt_extra) ->Yb7 C root start(Yh guestFn_process_checked_system_transaction)c ->YkoS c=Some t ->
Yb7 C root start YkoC(200+QdU8.receipt_extra+t).
Proof.
intros Budget S Q.
pose proof(YkgU C _ _ _ root start(fun p n H=>YWv _ _ _ 2 env p n H)env(YkoU C root start _ _ _ _ _ _ YkfG(no_rate C root start)S)_ _ _ Q)as Tail.
pose proof(YzW C root start YQW _ ltac:(vm_compute;reflexivity)Budget)as Loop.
assert(Alloc:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->Yb7 C root start body 84).
{ intros ps body rt D;rewrite QKP.alloc_decl in D;injection D as _<- _;apply alloc_paid. }
refine(YkgP _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(YkgS _ _ _ _ _ _ _ _ _ _ Alloc
(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_seq _ _ _ _ _ _ _ Loop Tail))))))))_).
repeat match goal with|-context[YI ?p]=>let v:=eval vm_compute in(YI p)in change(YI p)with v end;lia.
Qed.
End Price.
End QdUA.

Module QdUB.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdTx.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>Yl5r c|_=>0 end.
Definition log_base:N:=Y0N+10000.
Definition log_next(c:panSem.v 64)(l:env)(_:world)(j:N):Prop:=
exists d,assoc cap_key l=Some d/\ j+YSL*potential d<=log_base+YSL*potential c.
Local Opaque YSL Y0N.
Lemma log_go(c len:panSem.v 64)w:
goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",len)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YUY,YQW,YkoC,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkoG in*;try exact I.
all:try(unfold log_next,cap_key;eexists;split;[reflexivity|]).
all:try(unfold after,log_base in*;lia).
all:lazymatch goal with H:Yl5t[_;_;Val(Word ?n)]_,G:(if word_cmp Lower ?c _ then _ else _)<>_|- _=>
cbn[Yl5t]in H;pose proof(Yl5s c n H G)as Step;
pose proof(N.mul_le_mono_l(N.succ(Yl5r(c*n2w 2+n2w 1024)%w)) (Yl5r c)YSL ltac:(lia))as Less;
rewrite N.mul_succ_r in Less;cbn[potential];unfold after,log_base in*;lia end.
Qed.
Definition slot {F} (s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end.
Definition has_cap {F} (s:state 64 F)c:=forall u,FLOOKUP(locals s)cap_key=Some u ->u=c.
Lemma slot_cap {F}(s:state 64 F):has_cap s(slot s cap_key).
Proof. intros u H;unfold slot;now rewrite H. Qed.
Lemma log_row_next {F}(s t:state 64 F)c j:
mapped s ->has_cap s c ->evaluate(log_row,s)=(None,t) ->
source_work YI log_row s=Some j ->
exists d,has_cap t d/\ j+YSL*potential d<=log_base+YSL*potential c.
Proof.
intros M A E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YM1 s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,c);(strlit "dep_n",slot s(strlit "dep_n"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(YeO x cap_key)as[->|].
- injection D as<-;exact(A u U).
- destruct(YeO x(strlit "dep_n"))as[->|];[injection D as<-;unfold slot;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go c _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&D&Pay). exists d;split;[intros z Z;exact(Env _ _ _ D Z)|exact Pay].
Qed.
End QdUB.

Module QdUC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QTv QbW Qat.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QxA QAp QxB QdNZ QdNa QdLK QdMc Qa4y QdTb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdUB QdTx QbS.
Lemma capacity_window {F} guard base key scale stride byte:
Ya9f log_row=Some(byte,indexed_address base key scale) ->
nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->
0<stride*scale<=32 ->
let cost:=YI(While guard log_row)in @Ycm F YI(While guard log_row) (cost+YkoH+(cost+log_base)*Yjo(stride*scale)+YSL*37).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y05 base key scale stride st).
set(fuel:=fun st c=>(cost+log_base)*rank st+YSL*potential c).
assert(bound:h<=cost+YkoH+fuel s(slot s cap_key)).
{ eapply(Yl5G YI guard log_row(fun st k=>mapped st/\exists c,has_cap st c/\ k=fuel st c)YkoH);
[|split;[exact M|exists(slot s cap_key);split;[apply slot_cap|reflexivity]]|exact E|exact good|exact W].
intros st k v res u[Map[c[A0 ->]]]G nz clk B nt j J.
pose proof(YkoI F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia].
all:destruct(Ya9g _ _ _ _ _ _ read B ltac:(auto))as[val V];
destruct(Y7y _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);
destruct(Ya7H _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
destruct(log_row_next(dec_clock st)u c j Map A0 B J)as(d&Cap&Pay).
assert(L:rank u<rank st).
{ unfold rank,Y05;rewrite(Yus _ _ _ _ _ scale p' i'),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya24;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u d);split;[unfold fuel;lia|split;[split;[exact(YQ _ _ _ _ B Map)|exists d;auto]|unfold fuel;fold cost;lia]].
}
assert(C:potential(slot s cap_key)<=37)by(unfold potential,Yl5r;destruct(slot s cap_key)as[[m]| |];lia).
unfold fuel in bound;assert(S:rank s<=Yjo(stride*scale)).
{ unfold rank,Y05.
unfold Yjo;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywk;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkoH+(4+log_base)*Yjo 8+YSL*37.
Theorem log_loop_work F:@Ycm F YI log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.
Definition row_quote:option N:=normal_quote_using(fun _ _=>Some log_extra) (fun _=>None)YUY.
Definition receipt_price:N:=Eval vm_compute in match row_quote with Some n=>n|None=>0 end.
Lemma receipt_checked:row_quote=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_row_work F:@Ycm F YI YUY receipt_price.
Proof.
refine(@YBe F(fun _ _=>Some log_extra) (fun _=>None)_ YUY receipt_price _ receipt_checked);[intros f args p sh k D H;discriminate H|].
pose proof(log_loop_work F)as W;rewrite(proj2 loop_shapes)in W.
unfold YUY,YQW,YkoC,Yh;cbn[guestFn_process_general_purpose_requests body loop_obligations];repeat split.
intros extra E;injection E as<-;exact W.
Qed.
Definition receipt_extra:N:=Eval vm_compute in(4+receipt_price)*Yjo 8.
Theorem receipt_loop_work F:@Ycm F YI YQW(4+receipt_extra).
Proof.
rewrite(proj1 loop_shapes);exact(@Yalx F YkoD YUY(strlit "rp") (strlit "i")8 1 false receipt_price eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate) (receipt_row_work F)).
Qed.

Eval vm_compute in receipt_extra.
End QdUC.

Module QdUD.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaD Qaw QaP QaO QaG QZ Qad QvH Qaf QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QiY Qcv QfQ QfM Qcq Qn1 Qab QaK QfO QaV Qfl QdLo QaF5 QgT QbW Qac Qhq QbH Qi0 Qag Qaa Qau Qde Qcn Qai QaM Qcf QvD QAk QuO QnM QhV QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qja Qqs Qij QeM QeO Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QyV Qzh QdLU QdLQ QsD QmH QSw Qlh QdMX.

Import QsO QoV QaZ Qae Qcz Qav Qgk Qfp QdMf Qld QdMN QxA QxB QdNa QdNb.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QdNc QdUC.
Local Opaque QdUC.receipt_extra Ymv YQo.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:YiY root start YQo.
Theorem checked_paid s c:Yb7 C root start(Yh guestFn_process_unchecked_system_transaction)s ->YkoT s=Some c ->
Yb7 C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkoU C root start _ _ _ _ _ _ YkfF(YkoU C root start _ _ _ _ _ _ QKP.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkgU C _ _ _ root start(fun p n H=>YWv _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
Theorem requests_paid c t:Yb7 C root start(Yh guestFn_process_checked_system_transaction)c ->YkoS c=Some t ->
Yb7 C root start YkoC(200+QdUC.receipt_extra+t).
Proof.
intros S Q.
pose proof(YkgU C _ _ _ root start(fun p n H=>YWv _ _ _ 2 env p n H)env(YkoU C root start _ _ _ _ _ _ YkfG(no_rate C root start)S)_ _ _ Q)as Tail.
pose proof(YzW C root start YQW _ ltac:(vm_compute;reflexivity) (Yfi root start _ _(receipt_loop_work F)))as Loop.
assert(Alloc:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->Yb7 C root start body 84).
{ intros ps body rt D;rewrite QKP.alloc_decl in D;injection D as _<- _;apply alloc_paid. }
refine(YkgP _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(YkgS _ _ _ _ _ _ _ _ _ _ Alloc
(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_seq _ _ _ _ _ _ _ Loop Tail))))))))_).
repeat match goal with|-context[YI ?p]=>let v:=eval vm_compute in(YI p)in change(YI p)with v end;lia.
Qed.
End Price.
Theorem requests_rated_small C s c t:YFT C(Yh guestFn_process_unchecked_system_transaction)s ->YkoT s=Some c ->YkoS c=Some t ->
phase_ok Requests(200+QdUC.receipt_extra+t+C*2952790018).
Proof.
intros S Qc Qt;refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)(YaA _ _ covered_table S))).
intros input ctxt s0 k((D&Facts) & (Env&Sys)).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkgQ _ _ _ _ _(requests_paid C _ _ Env c t(checked_paid C _ _ Env s c Sys Qc)Qt)u r z j At Mu(YkoK _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(room_cap u));lia.
Qed.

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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 QUS Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdNX Qcz Qav Qde QdMf Qax QdNY QdNa QdNc.

Import QdNd.

Definition requests_price:N:=Eval vm_compute in 200+QdUC.receipt_extra+requests_tail+YDE*2952790018.
Lemma requests_price_is:200+QdUC.receipt_extra+requests_tail+YDE*2952790018=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjF YGy YFf ->YL7 ->Yko5 ->Yko4 ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small YDE system_flat requests_checked requests_tail(system_paid G Bl M B) (some_value _ _(proj1 YkoX)) (some_value _ _(proj2 YkoX))).
Qed.
End QdUD.

Module QdUE.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIV QyL Qnh Qlh Qij QcJ4 QcJ9 QdOd QdPE QdPH QdR2 QdPD QdRF QdRG QdRJ QdRj QdS6 QBZ QUS Qq1 QaX QJ QeM QeO Qfm QiJ.
Open Scope N_scope.

Import Qzl QdS7 QdSG QdSN QdST Qzq QdTD QZx Q2k QdTi QL5 QdUD QdNd QdNY QdNc QdOc.
Definition Yl6B:=replaced(replaced(replaced(replaced(replaced(replaced(replaced(Yl33 log_block_price)
Attempt Yl3k)Oversized Yl27)Main(Yl24+main_tail_fixed))PayloadTrie trie_price)Header payload_price)StateRoot paid_root_price)Requests QdUD.requests_price.
Theorem Yl6C p:YJp p ->
Certificate(YVt baselineSubmission(QcJ4.clock_quote(Yhx1(Yhuq p))))
(finite(QcJ4.clock_quote(Yhx1(Yhuq p)))).
Proof.
intros H;apply QcJ4.clock_certificate;intros input gas out events src covered.
apply Yhx2;exact(Yhuu p H input gas out events src covered).
Qed.


Lemma Yl6D:Yw3 YV YGy YFf.
Proof.
apply Yl3v;unfold launch_codes.
repeat(apply List.Forall_cons;[cbn[fst snd]|]);[| | | | | |apply List.Forall_nil].
- exact create_covered.
- exact call_covered.
- exact callcode_covered.
- exact delegatecall_covered.
- exact create2_covered.
- exact staticcall_covered.
Qed.
End QdUE.

Module QdUF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa1D.
 
Corollary paid_list_node {F} (s t:state 64 F)hp fp sp top fs p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next/\
(YaHS t out next fp sp top fs \/exists f,w2n hp+8*(Ya9x f+2)<=w2n next/\ YaHN t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaHQ s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)
as[Br|(u&final&Frame&Mu&A&Src&Size&G&Mem&Pair)].
- exists(Yab(Yab hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);split;[cbn[Ya9x]|exact Br]];
destruct O as(_&Heap&_);change(w2n hp<=2952790016)in Heap;
pose proof(YaHU hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1;
pose proof(YaHU(Yab hp(n2w 272))176 ltac:(change(w2n(Yab hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room&Pu&Ou&_&High).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YH9 _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yab hp(n2w 32)))).
{ apply(YaHG _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YaHT u final(Yab hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)
as(next&Rise& [Leaf|Ext]).
+exists next;split;[clear -Rise Room;lia|left];unfold YaHS,YaL in*;rewrite G,Mem;exact Leaf.
+exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame;split;[cbn[Ya9x];clear -Rise Room;lia|]];exact(YaHP final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
Definition paid_step_result {F} (t:state 64 F)out next fp sp top fs(hp:word 64) :=
(out=YaHY/\ YaL t next fp sp/\ YbI next fp sp/\
witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n next)) \/
YaHS t out next fp sp top fs \/exists f,w2n hp+8*(Ya9x f+2)<=w2n next/\ YaHN t out next fp sp fs top f.

Theorem paid_step_state {F} (s t:state 64 F)hp fp sp top fs p n out:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG6 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:QrC.framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHW _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YH9 _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(YaHG _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YaHZ _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(paid_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next&Rise&Result).
exists next;split;[exact Rise|right];exact Result.
Qed.

Corollary paid_step_call {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out:
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(paid_step_state _ _ hp fp sp top fs p n out)in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdUF.

Module QdUG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa1D QdUF.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbI next fp sp ->
w2n hp+8*(Ya9x f+2)<=w2n next ->
Yon(residual next) (f::fs)2<Yon(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold Yon,residual;cbn[chain_work];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s Ygv(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd Ylq,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaL t hp' fp sp' /\ YbI hp' fp sp' /\ Ya t YbJ root' /\
Ya t Ygv(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\
Yon(residual hp')fs' mode<Yon(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->
YaL z next fp sp ->YbI next fp sp ->
witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->
Ya(YcQ s(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)
by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold Yon,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaL u next fp q);unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdUG.

Module QdUH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QdUG.
 
Definition funded {F} (s:state 64 F)rank:=
((exists hp fp sp,YaL s hp fp sp/\ rank=residual hp) /\ Ya s go_key(n2w 0)) \/
exists hp fp sp root fs mode,Yzl s hp fp sp root fs mode/\
rank=Yon(residual hp)fs mode.

Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:
Yzl s hp fp sp root(BranchFrame slot::fs)0 ->
Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->
evaluate(snd Ylq,s)=(None,t) ->
exists rank,rank<Yon(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(residual hp)
M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(Yon(residual hp)frames mode);split;[exact Rank|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
split;[exact(YQ _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.

Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->evaluate(snd Ylq,s)=(None,t) ->
exists rank,rank<Yon(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)
as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(Yon(residual next) (f::fs)mode);split;[unfold Yon,residual in*;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w& [= <-] & ->).
exists(residual hp);split;[unfold Yon;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(residual hp)
M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(Yon(residual(Yab hp(n2w 56)))fs 0);split;[unfold Yon,residual in*;lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)
as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split].
Qed.
End QdUH.

Module QdUI.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat Qgk Qfp.
Open Scope N_scope.

 
Theorem Yl6E {F} C g body(inv:state 64 F ->N ->Prop)price
(bound:forall s n,inv s n ->C*room s<=n)
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall j,source_work YI body(dec_clock s)=Some j ->
match r with
|None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YI(While g body)+j+m<=n
|_=>j+owed C r u<=n+price end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work YI(While g body)s=Some k ->
k+owed C r t<=YI(While g body) +price+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W;pose proof(bound s n I)as B0.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia|].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as next.
destruct(YaN YI body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia].
all:destruct next as(m&smaller&next&Paid);
destruct(YaN YI(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;cbn[owed resumes]in*;lia.
Qed.
End QdUI.

Module QdUJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Lemma scan_floor:floor_ok(snd Ylq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Ycm F YI(snd Ylq)price.
Hypothesis Fits:YI witness_scan+price<=8*C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(8*n+8).
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
rewrite(YDg s hp H(proj2 B));apply N.mul_le_mono_l.
change(w2n Yz)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];
rewrite P in H;injection H as<-;unfold Yon,residual;lia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->
source_work YI witness_scan s=Some k ->
k+owed C r t<=YI witness_scan+price+n.
Proof.
intros Start E Nt W.
refine(Yl6E C _ _ funded_inv price bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YhK _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
assert(Exit:j+owed C res u<=bank(Yon(residual hp)frames mode)+price).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
exists(bank d);fold witness_scan;split;[unfold bank;nia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*unfold bank;nia.
Qed.
End Funding.
End QdUJ.

Module QJ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n:
(forall v,eval s e=Some v ->Yfx C(set_var key v s)q n) ->
Yfx C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.

Lemma scan_return(s:state 64 F)p e a:
Yfx C s p a ->Yfx C s(Seq p(panLang.Return e)) (1+(a+YI(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YI(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;
try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YI(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YI(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.

Import QB5 QdLE.
Definition witness_rate:N:=87000000000000.
Definition body_allowance C:=YI witness_scan+decoder_row+24*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:
witness_rate<=C ->mapped s ->has_heap s ->YaL s hp fp sp ->YbI hp fp sp ->
Yfx C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:YI witness_scan+decoder_row<=8*C/\ 0<C).
{ assert(A:YI witness_scan+decoder_row<=688454782106540)by(vm_compute;discriminate);unfold witness_rate in Big;lia. }
assert(Goal:forall b,Yfx C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->
Yfx C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];
eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;
eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yfx _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(Yon(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(Yon(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YDg s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yz)with 2952790016.
unfold bank,Yon,residual,body_allowance in*;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(YhK witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YI ?p] =>let x:=eval vm_compute in(YI p)in change(YI p)with x end;lia.
Qed.
End QJ0.

Module QdUK.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qde Qau Qcn.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa Qcz Qav Qfp QJ0 QeM QeO Qfm.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>
bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
Yb7 C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.

assert(A:Y8 u).
{ refine(YkR scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdUK.

Module QNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE QJ0.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaX capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdUK QeM QeO QJ QG.
Definition from_base:N:=2782625228137968.
Definition decode_base:N:=2782625228137862.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base);
(strlit "_decode_witness_node",2776454782106673);(strlit "_decode_witness_node_mpt",2776454782106640);
(core_name,2776454782106619)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq funded_prices)).
Proof.
refine(YbZ _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Ykgl witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Yfi;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YHV.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QNn.

Module QMr.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qde Qau Qcn.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa Qcz Qav Qfp QJ0 QeM QeO Qfm.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QNn Qld Qgk QL5 QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yfx C s mpt_in from_base).
Proof.
intro Big;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.

assert(A:Y8 u).
{ refine(YkR mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }

destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QMr.

Module QdUL.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ Qvx QvA QdY QY QnM QyJ QtR Qof Qod Qn0 Qom QGz Qc9.
Local Opaque root_lookup.

Import QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ.
Local Opaque root_lookup.
 
Import Qgk Qfp.
Section Bind.
Context {F:Type}.
Variable C:N.
Lemma Yl6F key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->Yfx C(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays C u q b) ->
mapped s ->pays C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[Qgk.left owed resumes]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[Qgk.left owed resumes]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Cost _ _ _ En _ _ _ B Good J)as(Paid&_);change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[Qgk.left owed resumes]in*;lia].
cbn[owed resumes]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[Qgk.left owed resumes]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[Qgk.left _ ?o ?u]=>assert(Lf:Qgk.left C o u=Qgk.left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
End Bind.
End QdUL.

Module QdUM.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qgk.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdUL QNb Qfp QMr QNn QL5 QWD.
Lemma mpt_code:Y0I "mpt_from_witness" mpt_in.
Proof. unfold Y0I;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)YuO)).
Definition funding_tail:=YkOQ 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)YuO=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YXP,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YI funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->Yfx C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(Yl6F C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YKt _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
End QdUM.

Module QNz.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qcq QbN Qcs Qax Qft QfO QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qgk.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdUL QNb Qfp QMr QNn QL5 QWD QdUM.
Definition Yl6G L c callee w:=
bind(heap_quote c callee no_marks slot_row) (fun r=>bind(heap_quote c callee no_marks YkOX) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t))funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b))YuO) (fun r1=>
bind(region_quote no_marks no_loops callee YGp) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSU) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y53 root start L.
Hypothesis Env:YiY root start callee.
Hypothesis Wit:Yb2 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->Yfx C s mpt_in from_base.
Lemma funded_root_paid n:Yl6G L C callee w=Some n ->Yb2 root start replay n.
Proof.
intros Q;unfold Yl6G in Q.
pose proof(fun p m=>YQZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YXP(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _ _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YuO r1).
{ refine(quote_marks C root start callee Env _ _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQZ root start _ _ replay n Env _ Q);apply YUJ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QNz.

Module QMR.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz.
Lemma Yl6H:witness_rate<=set_price.
Proof. vm_compute;discriminate. Qed.
Definition Yl6I:N:=Eval vm_compute in match Yl6G table_limit set_price(over root_layers)YUh with Some n=>n|None=>0 end.
Lemma Yl6J:Yl6G table_limit set_price(over root_layers)YUh=Some Yl6I/\dead_cost replay<=Yl6I.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yl6G set_price over YUh Yl6I root_layers.
Theorem Yl6K:phase_ok StateRoot Yl6I.
Proof.
refine(YbZ _ _ _(YaA _ _ Ykp5(YaA _ _ root_layers_covered(YaA _ _ YkeO(funded_mpt _ Yl6H))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)(proj2 Yl6J)).
- refine(funded_root_paid replay en table_limit set_price YUh(over root_layers)_(Counts en At _)_ _ _ _(proj1 Yl6J)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(Yn _ _ _ _ _ _ At As)).
Qed.
End QMR.

Module QdUN.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIV QyL Qnh Qlh Qij QcJ4 QcJ9 QdOd QdPE QdPH QdR2 QdPD QdRF QdRG QdRJ QdRj QdS6 QBZ QUS Qq1 QaX QJ QeM QeO Qfm QiJ.
Open Scope N_scope.

Import Qzl QdS7 QdSG QdSN QdST Qzq QdTD QZx Q2k QdTi QL5 QdUD QdNd QdNY QdNc QdOc QdUE QMR.
Definition Yl6L:=replaced Yl6B StateRoot Yl6I.
Theorem Yl6M:YJp Yl6L.
Proof.
refine(YCN _ _ _ _ Yl6K).
refine(YCN _ _ _ _(QdUD.requests_phase(YkmB Yl6D YkzT)sharp_blob_price Yku0 Ykty)).
refine(YCN _ _ _ _ paid_root_phase).
refine(YCN _ _ _ _ sharp_header_phase).
refine(YCN _ _ _ _ sharp_trie_phase).
refine(YCN _ _ _ _(proj2 startup_phases)).
refine(YCN _ _ _ _(proj1 startup_phases)).
refine(YCN _ _ _ _ Yl3l).
refine(Yl34 log_block_price Ykwq(withdrawal_phase Yc3 YfK)log_block_closed Yl6D YkzT sharp_blob_price).
Qed.
End QdUN.
