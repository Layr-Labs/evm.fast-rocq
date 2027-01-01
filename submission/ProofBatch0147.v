From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0025 ProofBatch0031 ProofBatch0012 ProofBatch0033 ProofBatch0034 ProofBatch0032 ProofBatch0036 ProofBatch0013 ProofBatch0011 ProofBatch0038 ProofBatch0039 ProofBatch0044 ProofBatch0040 ProofBatch0020 ProofBatch0010 ProofBatch0059 ProofBatch0045 ProofBatch0049 ProofBatch0022 ProofBatch0035 ProofBatch0047 ProofBatch0060 ProofBatch0046 ProofBatch0137 ProofBatch0132 ProofBatch0114 ProofBatch0072 ProofBatch0105 ProofBatch0133 ProofBatch0126 ProofBatch0103 ProofBatch0054 ProofBatch0085 ProofBatch0104 ProofBatch0067 ProofBatch0068 ProofBatch0073 ProofBatch0112 ProofBatch0062 ProofBatch0077 ProofBatch0079 ProofBatch0080 ProofBatch0063 ProofBatch0055 ProofBatch0078 ProofBatch0065 ProofBatch0120 ProofBatch0128 ProofBatch0129 ProofBatch0115 ProofBatch0125 ProofBatch0093 ProofBatch0070 ProofBatch0076 ProofBatch0069 ProofBatch0043 ProofBatch0113 ProofBatch0057 ProofBatch0074 ProofBatch0051 ProofBatch0134 ProofBatch0135 ProofBatch0138 ProofBatch0052 ProofBatch0095 ProofBatch0071 ProofBatch0146 ProofBatch0075 ProofBatch0140 ProofBatch0053 ProofBatch0041 ProofBatch0118 ProofBatch0061 ProofBatch0119 ProofBatch0082 ProofBatch0050 ProofBatch0056 ProofBatch0081 ProofBatch0096 ProofBatch0089 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0139 ProofBatch0141 ProofBatch0130 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0106 ProofBatch0087 ProofBatch0131 ProofBatch0091 ProofBatch0037 ProofBatch0124 ProofBatch0090 ProofBatch0042 ProofBatch0058 ProofBatch0084 ProofBatch0121 ProofBatch0127 ProofBatch0066 ProofBatch0083 ProofBatch0122 ProofBatch0142 ProofBatch0094 ProofBatch0111 ProofBatch0064 ProofBatch0099 ProofBatch0017 ProofBatch0019 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0117 ProofBatch0108 ProofBatch0136.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list extra.
From Stdlib Require Lia Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module Qd3S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import QaT Qfk.
  Definition YjkK(p:prog 64):=match p with Dec v _ _ _=>bool_decide(v=strlit "tx_frame_mark")|_=>false end.
Example frame_mark_writers_exclusion:forallb(YaD YjkK writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example frame_mark_init_exclusion:forallb(YaD YjkK Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example after_merge_marked:YjkK YEk=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjkL {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YjkK p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR YjkK Ykd frame_mark_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel YjkK frame_mark_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End Qd3S.
Module Qd3T.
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
Import QN QT QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QbU Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qaq Qbe.
Import Qav Qdc Qfm QdD ProtectedGlobal Qeq Qqp Qe3.
Import QbU Qab Qae.
  Local Example merge_heap_track:YFd YaY=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjkM {F}(s cut t:state 64 F):code s=Yi ->evaluate(YaY,s)=(None,cut) ->Yj cut=Yj t ->forall h h',Yn s h ->w2n h<=w2n Yy ->Yn t h' ->w2n h<=w2n h'.
Proof.
intros C Run Frame h h' Hp Max T.
set(low:=w2n h).
assert(Init:YkB(YlB low)s)by(exists h;exact(conj Hp(conj(N.le_refl _)Max))).
pose proof merge_heap_track as Check;unfold YFd in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Marks&Pure) &NoCode).
assert(NoInit:forall q v args,reached YaY s q v ->YJ q(strlit "mem_init")args ->False).
{ intros q v args Path Here;pose proof(YaR _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoCode Path)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Saved:YbeE YaY s low 0).
{ apply(YbeH _ _ _ C Marks);intros lower Earlier k sh tail v Site Bound.
exact(YbeA YaY s lower(YlB low)C(Y33 YaY s low C NoInit lower Earlier)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct(Ybe7 YaY s 0(YlB low)C(Y33 YaY s low C NoInit 0 Saved) (YaY,s)ltac:(constructor)Pure None cut Run Logic.I(N.le_0_l _)Init)as(top&H&Bound&_).
assert(Last:Yn cut h').
{ change(Yn(Yj cut)h');rewrite Frame;exact T. }
unfold Yn in Last;rewrite Last in H;injection H as<-;exact Bound.
Qed.
End Qd3T.
Module Qd3U.
Import QJ9 QtP Qau.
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
Import QUQ QWk QeH.
Import QDx QmO QeX QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QcC QJ9.
Import QcF QWD Q7m.
Import Qa9.
Import Qas QeN QT QJ Qab QpH QqH QPv QBj QQj QBs QN Qau QAW Qae Q69 QaT QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 Qat Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 QVQ Q2N QKs QlT Q4x.
Import Q4l.
Open Scope N_scope.
Import Qd3J Qd3K.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcns Q52.
Import QEc Qlf Qp9 QcF QhN Qb8R Qcb QY9 QBb Qxs.
  Theorem YjkN {F}(s:state 64 F)hp bo arr pl rows n bs cell(L:word 64->N->Prop):YbR s bo arr pl rows n bs cell ->Yql s bs bo arr ->Yn s hp -> (forall b len,L b len ->w2n bo+88<=w2n b/\24<=len/\w2n b+len<=w2n arr+128) ->YFj s hp bs bo arr cell L.
Proof.
intros(_&_&Idx&h&dir&parts&records&zones&keybuf&floor&Cat&Views&Floor&Range&Key&KeyEnd&P1&P2&P3&P4)Rows Ptr Low.
assert(h=hp)by(pose proof(proj1 Cat)as Q;unfold Yn in Q,Ptr;rewrite Q in Ptr;now injection Ptr);subst h.
split;[intros b len J;exact(proj1(Low b len J))|split;[|split]].
- intros h1 items Bind Ready r I c l p k J Seg.
pose proof(Rows h1 items Bind Ready r I p k Seg)as Gap;destruct(Low c l J).
unfold YU,Yds in*;lia.
- intros r Nm Rd c l p k J Seg.
destruct Idx as(h2&lg&bf&its&r2&H2&_&_&_&_&_&_&_&_&_&N2&_&Up&Rd2&_).
rewrite Nm in N2;injection N2 as Ad.
assert(r=r2)by exact(Yba s hp h2 r r2(YaQ s hp r Rd)(YaQ s h2 r2 Rd2)Ad).
subst r2;pose proof(YuG s hp r Rd p k Seg);destruct(Low c l J)as(_&_&E).
unfold YU;lia.
- exists dir,(YS0 parts L),records,zones,keybuf,floor.
assert(Lift:forall p k,YcP parts records zones p k ->YcP(YS0 parts L)records zones p k).
{ intros p k((q&m&J&A&B) &Rest);split;[exists q,m;split;[now left|exact(conj A B)]|exact Rest]. }
pose proof Floor as(F1&F2&F3).
split.
+refine(conj _(conj _(conj Floor(conj Range(conj Key(conj KeyEnd(conj(Lift _ _ P1)(conj(Lift _ _ P2)(conj(Lift _ _ P3)(Lift _ _ P4)))))))))).
*apply YixR;[exact Cat|intros b k J;destruct(Low b k J);lia|].
intros b len Piece c k J;destruct(Low c k J)as(_&_&E).
pose proof(Ywb s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Cat)))))Floor b len(or_introl Piece)).
unfold YU;lia.
*destruct Views as(V1&V2);split.
-- intros items Bind Good r I p k Seg;exact(Lift p k(V1 items Bind Good r I p k Seg)).
-- intros r Nr Rr p k Seg;exact(Lift p k(V2 r Nr Rr p k Seg)).
+intros b len J;destruct(Low b len J)as(_&_&E);split;[exists b,len;split;[now right|lia]|split].
*intros ad R;pose proof(F2 ad R);unfold YU;lia.
*intros ad k p m R Z;pose proof(F3 ad k p m R Z);unfold YU;lia.
Qed.
Theorem YjkO {F}(s:state 64 F)hp bo arr bs cell(V W:word 64->N->Prop):YFj s hp bs bo arr cell V ->YFj s hp bs bo arr cell W ->YFj s hp bs bo arr cell(fun b len=>V b len \/W b len).
Proof.
intros(L1&R1&I1&dir&pA&rA&zA&kA&fA&WA&PA)(L2&R2&I2&dirB&pB&rB&zB&kB&fB&WB&PB).
destruct WB as(CatB&Views&FloorB&Range&Key&KeyEnd&PB1&PB2&PB3&PB4).
pose proof(proj1 WA)as CatA.
assert(dirB=dir).
{ pose proof(proj1(proj2 CatA))as Q1;pose proof(proj1(proj2 CatB))as Q2;rewrite Q1 in Q2;now injection Q2. }
subst dirB.
split;[intros b len[J|J];[exact(L1 b len J)|exact(L2 b len J)]|split;[|split]].
- intros h items Bind Ready r I c l p k[J|J];[exact(R1 h items Bind Ready r I c l p k J)|exact(R2 h items Bind Ready r I c l p k J)].
- intros r Nm Rd c l p k[J|J];[exact(I1 r Nm Rd c l p k J)|exact(I2 r Nm Rd c l p k J)].
- exists dir,(Yezc pA pB),(fun p=>rA p/\rB p),(YI5 zA zB),kB,fB.
assert(LiftB:forall p k,YcP pB rB zB p k ->YcP(Yezc pA pB)(fun p=>rA p/\rB p)(YI5 zA zB)p k).
{ intros p k((q&m&Pq&A1&A2) &O1&O2);split;[exists q,m;split;[now right|exact(conj A1 A2)]|split].
- intros ad(_&Rb);exact(O1 ad Rb).
- intros ad kind q1 m1(_&Rb) (_& (q2&m2&Z2&B1&B2));pose proof(O2 ad kind q2 m2 Rb Z2)as Gap;unfold YU in*;lia. }
assert(LiftA:forall p k,YcP pA rA zA p k ->YcP(Yezc pA pB)(fun p=>rA p/\rB p)(YI5 zA zB)p k).
{ intros p k((q&m&Pq&A1&A2) &O1&O2);split;[exists q,m;split;[now left|exact(conj A1 A2)]|split].
- intros ad(Rb&_);exact(O1 ad Rb).
- intros ad kind q1 m1(Rb&_) ((q2&m2&Z2&B1&B2) &_);pose proof(O2 ad kind q2 m2 Rb Z2)as Gap;unfold YU in*;lia. }
split;[|intros b len[J|J];[exact(LiftA b len(PA b len J))|exact(LiftB b len(PB b len J))]].
refine(conj(Yezd s hp dir pA pB _ rB zA zB CatA CatB)(conj _(conj _(conj Range(conj Key(conj KeyEnd(conj(LiftB _ _ PB1)(conj(LiftB _ _ PB2)(conj(LiftB _ _ PB3)(LiftB _ _ PB4)))))))))).
+destruct Views as(V1&V2);split.
*intros items Bind Good r I p k Seg;exact(LiftB p k(V1 items Bind Good r I p k Seg)).
*intros r Nr Rr p k Seg;exact(LiftB p k(V2 r Nr Rr p k Seg)).
+destruct FloorB as(F1&F2&F3);split;[exact F1|split].
*intros ad(_&Rb);exact(F2 ad Rb).
*intros ad kind q m(_&Rb) (_& (q2&m2&Z2&A1&A2));pose proof(F3 ad kind q2 m2 Rb Z2);lia.
Qed.
End Qd3U.
Module Qd3V.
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
Import QcD Qbm Qbi Qti QcP QN Qat Qa9 Qau Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Definition target_clear(sys:S) (bs tx arr:word 64) (q:word 64->N->Prop) := (forall c len,q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\ (forall c len,q c len ->YU(YE bs)52 c len) /\ (exists w prev,Yay sys w prev/\forall b k c len,YV prev b k ->q c len ->YU b k c len) /\ (forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaU u bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB u hp r) ->forall r,List.In r old ->forall b k c len,YV r b k ->q c len ->YU b k c len).
End Qd3V.
Module Qd3W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qaa Qab QN QT QlO QvG QfA QvP.
Open Scope N_scope.
Import QZ.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38 Qgw.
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
Import Qe0 QJ SiteTracker QN QT.
Import QZ Qaa QbY Qdc QgI QaM Qab QY6.
Import Qgw.
Import QIB QaQ.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Q1L.
Import alist.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QfS Qfi.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YjkP(bo raw rdata:word 64)(rcap:N)(stable sdata:word 64)(scap:N)(b:word 64)(len:N):=Yii raw rdata rcap stable sdata scap b len \/(b=(bo+n2w 64)%w/\len=24) \/(b=(bo+n2w 32)%w/\len=24).
    Theorem YjkQ {F}(b:state 64 F)bs pl rows n bo arr ws raw stable rdata sdata rn sn rcap scap:Yhnv b bs pl rows n bo arr ws ->Yl b bo 40=panSem.Word raw ->Yl b bo 72=panSem.Word stable ->w2n arr+128<dimword 64 ->YeR b raw rdata rn rcap ->YeR b stable sdata sn scap ->rcap<dimword 64 ->scap<dimword 64 ->rcap=16/\scap=16/\ forall buf,FLOOKUP(globals b)(strlit "bal_key_buf")=Some(ValWord buf) ->forall c len,YjkP bo raw rdata rcap stable sdata scap c len ->w2n c+len<=w2n buf.
Proof.
intros(rcs&count&r1&d1&s1&e1&F1&I&Space&Size&Head&End&Stable&Data&Lw&Sw&_)Pr Ps ArrFit Vr Vs Cr Cs.
destruct(proj2(proj2(proj2 F1))40 r1 ltac:(cbn;tauto))as(_&_&P1).
destruct(proj2(proj2(proj2 F1))72 s1 ltac:(cbn;tauto))as(_&_&P2).
rewrite P1 in Pr;injection Pr as ->;rewrite P2 in Ps;injection Ps as ->.
destruct Lw as(L1&L2&L3),Sw as(S1&S2&S3),Vr as(R1&R2&R3),Vs as(T1&T2&T3).
rewrite L1 in R1;injection R1 as<-;rewrite S1 in T1;injection T1 as<-.
assert(rcap=16).
{ rewrite L3 in R3;apply(f_equal(fun q=>match q with panSem.Word w=>w2n w end))in R3.
rewrite !w2n_n2w,!N.mod_small in R3 by(try assumption;vm_compute;reflexivity);now symmetry. }
assert(scap=16).
{ rewrite S3 in T3;apply(f_equal(fun q=>match q with panSem.Word w=>w2n w end))in T3.
rewrite !w2n_n2w,!N.mod_small in T3 by(try assumption;vm_compute;reflexivity);now symmetry. }
subst rcap scap;split;[reflexivity|split;[reflexivity|]].
intros buf Name.
destruct I as(lo&b2&stop&Floor&_&_&_&Name2&Tabs).
rewrite Name in Name2;injection Name2 as<-.
pose proof(Ycxx b builder_rows buf lo Tabs)as Up.
assert(OutAt:w2n(bo+n2w 64)%w=w2n bo+64)by(rewrite Yq by lia;reflexivity).
assert(OutLow:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite Yq by lia;reflexivity).
intros c len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|[(-> & ->)|(-> & ->)]];lia.
Qed.
End Qd3W.
Module Qd3X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qe2 QT QQf QK0 Qd3V QcP QN QVy Qat Qaz Qae QdB QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriorInner.
Context(sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:word 64->N->Prop).
Local Abbreviation extended:= (fun b len=>extra b len \/q b len).
Lemma target_mark_layout(s:S):target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->Yb7 s tx ->YcQ bs pl rows count bo arr tx log buf extra s ->YcQ bs pl rows count bo arr tx log buf extended s.
Proof.
intros(Span&_&_&Block)Snap Tx(Active&Bounds&Apart).
split;[exact Active|split].
- intros hp Ptr b len[E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Range).
destruct Active as(h&old&fresh&H&_&_&_&Fit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1(Range bs 80(or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L&K&F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k[E|Seg]Piece.
+exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+apply in_app_or in I as[J|J].
*assert(Ready:forall r,List.In r old ->YaB s hp r)by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhSA _ _ _ _ Fresh J)as(spec&Member& (_&Slot) &_).
pose proof(Tx spec(Yo item)Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(YtX s hp item c k(YaQ s hp item Ready)Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.
Context(cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
End PriorInner.
End Qd3X.
Module Qd3Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qio Qb9 Qe2 Qr5 QT QU Qan Qah QQ Qc1 QK0 Qb30 Q6A Q65 QVw Qu4 QLG Qac Qai QJ Qab Qd3V QhN Qd3X QcP Qfv Qic QY QN Qau Qat QG Qaz QlC QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import lemmas.
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->YcQ bs pl rows n bo arr tx log buf(Yn0(Yqs bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->Yb7 s tx ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycf q s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Yn0(Yqs bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span&Gap&_).
assert(Q:query_owned wide addr).
{ destruct(Yeho(Yqs bs pl rows n bo arr tx log buf)addr Al Fit)as(F&Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0&len&R&C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor wide nib addr a D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia)Cell Buf ltac:(lia)U P Full(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan)Q eq_refl Get TimeMid)as(Layout&Catalog&Keep).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(Yo3 input ctxt s0 k out Ytw code_entry D Out Hit)as(block&NameB&KeyB).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as<-.
pose proof(YwG input ctxt s0 k out Ytw code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide(YE bs)64)by(left;left;split;[apply active_key_region|lia]).
destruct(YelP bs pl rows n bo arr tx log buf wide code_entry post v(path_mapped _ _ _ _ Mo Hit)Layout Own KeyB ltac:(lia)ltac:(lia)CodeRun)as(_&Words).
intros c len x Seg CellX.
change(memory(Yj t)x=memory s x);rewrite Final.
refine(eq_trans(Words c len x(or_intror Seg)CellX _) (Keep c len x(or_intror Seg)CellX)).
destruct(Gap c len Seg);unfold Yds in*;unfold YD in CellX;lia.
Qed.
End Qd3Y.
Module Qd3Z.
Import HostMemory.
Import Qd3Y Qd3V QlC Qat Q4A QcP QciT.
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
Import QaD QfL Qb9 Qas QT QU Q0d Qaca Qb3 Qan Qah QQ Qba QyJ QLG Qac Qai Qig QacP QJ QaU Qab QciS QciU QY QN QG QF0 Qaz Qavt Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition target_step(sys s t:state 64 HostMemory.HostMemory)bs tx arr:=account_snapshot s t bs tx/\ (account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->Ycf q s t).
Lemma target_step_trans sys s u t bs tx arr:target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros(A&L)(B&R);split;[exact(Ych s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R(Ych sys s u bs tx Seed A)q Clear b len x Seg Cell) (L Seed q Clear b len x Seg Cell)).
Qed.
Lemma target_step_frame sys s u t bs tx arr:Yj t=Yj u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E(Snap&Carry);split;[exact(Yej s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(Yj t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.
Lemma target_step_earlier sys s t bs tx arr:88<=w2n bs ->account_snapshot s t bs tx ->YLn s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L&Size&End).
exact(Prior b len x ltac:(lia)Size End Cell).
Qed.
Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yai base key stop in YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->w2n bs<=w2n key ->Yav warmed ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\ evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\ Yav post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(Ytv key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YGv bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YeEs input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(YGE input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(Yirp ex bs pl rows n bo arr tx log buf msg fence first owns key(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(Yirl input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(Yirn input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P Clear(Yej sys warmed ex bs tx eq_refl Seed) (proj1(Ycc warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(Yej warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl(Ych warmed ex ef bs tx(Yej warmed warmed ex bs tx eq_refl(Yjc warmed bs tx))Snap)). }
2:{ exact(Ycc ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YGv bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qd3Z.
Module Qd3a.
Import Qat.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QJ QfF QN QciH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
End Qd3a.
Module Qd3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcx QaD QfL Qb9 Qas QZ QT Qch Qm6 QU Q2D Qaw Qb3 Qan Qap Qah QaL QQ Qba Qac Qai Qbr Ql4 Qig Q6W QJ QaU Qab QciY Qd3Z Qcia Qdw QY QN QG Qaz Qavu Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yyd post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaN,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Ya post(strlit "msg")msg ->YdH post child msg ->Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan post msg 152 first ->YaV post bs tx msg fence first base ->Yav post ->evaluate(Yyd,post)=(YdZ false rv,resumed) ->Yav ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Yirr post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)as(gate&last&Gate&Exit&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaN dispatch Ygq s ->YaV s bs tx msg fence first base ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),last) ->Yav s ->target_step sys post s bs tx arr ->Yav ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(Yirv dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Ycc last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)| (end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yai base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yiru dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep) (target_step_trans sys warmed done_ tail bs tx arr ExtSnap(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Ycc tail end_arm Frame Held)|exact EndSnap].
+change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YC8 tail bs tx msg fence first owns base Cover AfterTables).
+exact(YCs tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qd3b.
Module Qd3c.
Import Qd3Z Qd3Y QciS QcP QciT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QaD QfL QcH Qb9 QDF Qas QZ QT Qag Qm6 QU Q2i QoG QFM Qcu Q7f Qan Qaa Qap QpM Qah QaL QQ Qacp Qba Qc1 QyJ Qac Qai Qbr Ql4 Qig QJ QaU Qab QciS Qd3b Qdw QY QN Qau Qln QG Qaz Qavu Qavt QbE Qbb Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ false rv,t) ->lower<=clock t -> (forall ptr,Yl s msg 24=Word ptr ->aligned 3 ptr/\w2n YG<=w2n ptr/\ forall nib,FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->Yav s ->Yav t/\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycr s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YGA false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YGV s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yyd,call)=(YdZ false rv,end_))in R.
destruct(YGW false YaN s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yip(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Before:YgU ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YCs s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al&Sp&Low).
destruct(YGE input ctxt s0 k out YaN s D Out Site)as(owner&nib&B&Nib&Above).
assert(NibE:FLOOKUP(globals ent)YaF=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yj ent))YaF=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(Yirm input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand) (YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al Lo Hi Addr U P(Ycc s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(Yiro input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand) (YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al Lo Hi Addr U P(Ycc s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,YcI ptr 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A;destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEs input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yj post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yav t/\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Ych s ent ef bs tx(Yej s s ent bs tx(eq_trans En Same)(Yjc s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_&_&_&_&_&_&_&_&_&_&_&_&BsE&TsE&_).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (Yirk ent bs pl rows n bo arr tx log buf ptr(YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi) (YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(Yej sys s ent bs tx(eq_trans En Same)Seed) (proj1(Ycc s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yj ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run ltac:(now rewrite Exit)Cover Message _(YpP post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables) (YCs ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)_ FinalTables(Ycc ef post Frame Held)Tail).
all:assert(Observed:forall a,YlO s msg a ->memory post a=memory s a)by(intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbH _ _ _ _ Next).
- unfold Yl in*;rewrite Observed;[exact Value|left;unfold YD].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yuu child Fr)as(High&FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YD.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qd3c.
Module Qd3d.
Import Qd3Z QcP Qpl Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QZ QT QpM QciX QaH QJ Qawe Qab Qd3a QfF QN QawH QciH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold Yl in*;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(Ymt y x hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros;now rewrite Mem.
+unfold Yl in*;now rewrite Mem in Slot.
Qed.
End Qd3d.
Module Qd3e.
Import Qd3Y QZm QciS Qau Qd3V QlC Qat QcXY QciT QcP.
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
Import QxE QfL QcQW QaiF Qb8 Qb9 Qb5 Qas Qr5 QFD QT QMq QU Qcb Qbw Qaw QKL Qan Qah QciX QJh QUd QaY QQ Qd7 Qu4 Qac Qai Qnx Qc4 QJ QkI QciS Qfv QSn QAo QY QN QG Q9v QjP QawH QQx QRc Qae Qbb Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import QcIE Qgo.
Theorem later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv wrapper0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->YcB sys bs ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yh5 wrapper0 ->Yav wrapper0/\ exists tx,Yn sys tx/\FLOOKUP(globals wrapper0)(strlit "ts")=Some(ValWord tx) /\ account_snapshot sys wrapper0 bs tx/\(forall q,target_clear sys bs tx arr q ->Ycf q sys wrapper0).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEG start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyN,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyN mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
assert(Tsys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ys3 start sys mid lower M Base FreshSite U P Tsys Fresh)as(base&H&Ts&_&Dfresh&Bfresh&Older).
pose proof Group as(_&_&_&_&_&_&BsEnd&_&_&Ts0&_).
rewrite Ts0 in Ts;injection Ts as<-.
assert(Bound:forall hp,Yn sys hp ->w2n bs+80<=w2n hp).
{ intros hp Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;lia. }
assert(Links:Yav mid).
{ apply(Yhqr start sys mid lower M Base FreshSite U P Tsys Fresh);intros block h1 Bg Hh;rewrite Stored in Bg;injection Bg as<-.
split;[lia|exact(conj(Bound h1 Hh)SysLinks)]. }
destruct(YeFS input ctxt s0 k b sys ext_body ent pl target lower D Beacon Pl At Origin Tsys U P Visit)as(nib0&N0&Nlow&Sponge&_).
pose proof(Yirq start sys target M Base At Origin)as AlT.
destruct(YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as(Ge&Ce).
pose proof(Yirm input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0 D Out(reached_trans _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT Lo Near Addr U P(Ycc mid ent eq_refl Links)Call PostTime)as Post.
pose proof(Yiro input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0 D Out(reached_trans _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT Lo Near Addr U P(Ycc mid ent eq_refl Links)Call PostTime)as ReadSnap.
pose proof(YeEU bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit) (conj Ge Ce)ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as Done.
destruct(YHA bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
destruct(Yd6U YIB Yml Yh5 ready last rv returning_system_constructor_path Tail)as(wrapper&final&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Next From)as W.
assert(wrapper0=wrapper)by exact(Yedf sys wrapper0 wrapper(proj1 Ms)Hit W);subst wrapper0.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Tables as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bg&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Next Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M Base Full Hn)as Aln.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbH _ _ _ _ From).
pose proof(QUd.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor Mr Tables Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H0=>Keep a H0)Keys)as(WGroup&_).
split.
2:{ exists tx;split;[exact H|split].
- destruct WGroup as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- assert(Low:88<=w2n bs)by(pose proof(proj1 S)as(_&L1&L2&_);lia).
split.
2:{ intros q Clear c len x Seg Cell.
destruct(YeWg start sys mid M Base FreshSite Fresh)as(owner0&Tx0&Fields).
rewrite Ts0 in Tx0;injection Tx0 as<-.
pose proof(YiaC sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)as Seed.
pose proof(target_ext_code sys q input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0 D Out(reached_trans _ _ _ _ _ _ Site Visit) (Yirk ent bs pl rows n bo arr tx log buf target Ge Lo Near)Ce ltac:(lia)N0 ltac:(lia)ltac:(lia)Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(Yej sys mid ent bs tx eq_refl Seed)Fields Call PostTime c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg)as(Gap&_&End).
unfold YD in Cell.
exact(eq_trans(Keep x ltac:(lia))(eq_trans Same(Older x ltac:(lia)ltac:(lia)))). }
refine(Ych sys mid wrapper bs tx(YiaC sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)_).
refine(Ych mid ready wrapper bs tx(Yej mid post ready bs tx eq_refl(Ych mid ent post bs tx(Yej mid mid ent bs tx eq_refl(Yjc mid bs tx))ReadSnap))_).
exact(YiaD ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Tables Ptr Low Dom Byte(fun a _=>Keep a)). }
refine(YiJ2 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Tables WGroup hp next Ptr Hn ltac:(lia)Dom Byte _(Ycc post ready eq_refl Post)).
intros h0 a0 E _ F;unfold Yn in Ptr,E;rewrite Ptr in E;injection E as<-;exact(Keep a0 F).
Qed.
End Qd3e.
Module Qd3f.
Import Qd3V QlC Qat QcXY QcP.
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
Import QfL QcQW Qb8 Qb9 Qas QT QU Qcb Qgi Qaw Qah QQ QcZ QaH Qac Qai QbX QJ Qqs Qla QcYD QxT QcYE Qfv QY QN QG QBu Qae QawA Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qgo Qd3e.
Theorem later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->YcB sys bs ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Ycq process ->Yav process/\ exists tx,Yn sys tx/\FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) /\ account_snapshot sys process bs tx/\(forall q,target_clear sys bs tx arr q ->Ycf q sys process).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YhaJ sys bo arr pl rows n bs cell S)as SeedArea.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YicF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv YSW SeedArea D Out Site U P Cut Run S CellFit)as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
destruct(later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv call D Beacon Pl SysLinks Out Site U P Cut Run S CellFit CallSite)as(Links&tx0&TxBase&TxName&Snap&Carry).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YicJ wrapper returned bs pl rows n bo arr owner log buf cell directory floor msg ptr packet(YSW owner)Mw Message Region Field Lo G(Y0X call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)as(en&mid&frame&hp&top&Seen&_&_&HF&Tables&Scan).
assert(en=process)by exact(YeFI sys en process(proj1(path_mapped _ _ _ _ M At)) (reached_trans _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct HF as[H T A Span _ _ Dom Byte Older].
split.
2:{ pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as<-.
exists tx0;split;[exact TxBase|split].
- destruct Tables as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
change(Yn wrapper h0)in P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Ych sys call process bs tx0 Snap _).
exact(YiaD call process bs pl rows n bo arr tx0 log(BuilderKeyBuffer buf)hp G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(YiJ2 wrapper process bs pl rows n bo arr owner log(BuilderKeyBuffer buf)G Tables hp top H T(proj1 Span)Dom Byte _(Ycc call wrapper eq_refl Links)).
intros h a P0 L K;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End Qd3f.
Module Qd3g.
Import Qd3V QlC Qat QcXY QcP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQW Qb8 Qb9 Qas QT QU Qcb Qai Qavj Qaf QboR QJ QbL QfF QY QN QG QciH Qae QYM Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qgo Qd3a Qd3e Qd3f.
Theorem later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv after:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->YcB sys bs ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->Yav after/\ (forall tx,Yn sys tx ->FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\account_snapshot sys after bs tx/\(forall q,target_clear sys bs tx arr q ->Ycf q sys after)).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YirY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
destruct(later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process D Beacon Pl SysLinks Out Site U P Cut Run S CellFit Body)as(Links&tx0&TxBase&TxName&Snap&Carry).
destruct(Ycd _ _ _ U P)as(Un&Pn).
destruct(YeEg input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D Un Pn(reached_trans _ _ _ _ _ _ Root Body)Name Empty G Process Tmid)as(other&z&Tail&_&_&_&_&_&_&_&_&Group&hp&Frame&_).
assert(other=after).
{ apply(YQe sys other after(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body Tail)(YrU other)).
- exact(reached_trans _ _ _ _ _ _ Hit(YrU after)). }
subst other.
destruct Frame as[H T A Span _ _ Dom Byte Older].
split.
2:{ intros tr Htr;unfold Yn in Htr,TxBase;rewrite TxBase in Htr;injection Htr as<-.
pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as Eq;subst tx0.
split;[destruct Group as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg|].
split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Ych sys process after bs tx Snap _).
exact(YiaD process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(YiJ2 process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)G Group hp hp H T(proj1 Span)Dom Byte _ Links).
intros h a P0 L K;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End Qd3g.
Module Qd3h.
Import Qd3Z Qd3V QlC QcP Qat Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QfL QcQY Qb8 Qb9 Qas QZ QT QU Qcb Qaw Qb3 Qaa QpM Qah QciX QUd QFz QQ QaH QBU Qac Qai Qig Qavk Qaf QboR QJ QaU Qawe Qab Qaj Qd3a Qd3c QfF QY QN Qln QG QawH Qavl QciH Qbb QYM Qcp.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qgo Qd3d Qd3e Qd3f Qd3g.
Theorem later_ready_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry ready:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->YcB sys bs ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA entry ->reached YaA entry prepared ready ->Yav ready/\(forall owner,Yn sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Ycf q sys ready)).
Proof.
intros D start Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit Rdy.
destruct(later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry D Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit)as(Live&StartRows).
pose proof(YirY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros x len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args cal ls sh C0 S0 A E B Arenas;exact(U p x f args cal ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEi input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as Code.
assert(after=entry).
{ apply(YQe sys after entry Code).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body TailAt)(YrU after)).
- exact(reached_trans _ _ _ _ _ _ Hit(YrU entry)). }
subst entry.
pose proof(reached_trans _ _ _ _ _ _ Hit Rdy)as Scope.
assert(Success:evaluate(preparation,after)=(None,ready)).
{ apply(YeG1 sys after ready Code); [exact(reached_trans _ _ _ _ _ _ Hit(YrU after))|exact Scope]. }
assert(Keep:forall finish,YD1 false after finish tailfin(ValWord child) ->memaddrs finish=memaddrs after ->be finish=be after ->Yav finish -> (forall owner,Yn sys owner ->target_step sys after finish bs owner arr) ->Yav ready/\(forall owner,Yn sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Ycf q sys ready))).
{ intros finish(z&Z&Eq&_)Dom Byte Links Rows.
assert(z=ready)by exact(YdZw sys z ready Code(reached_trans _ _ _ _ _ _ Hit Z)Scope);subst z.
split.
2:{ intros owner Ptr.
split.
2:{ intros q Clear pbase len x Seg Inside.
rewrite(f_equal fst Eq:memory ready=memory finish).
destruct(StartRows owner Ptr)as(_&Seed&BeforeTargets).
exact(eq_trans(proj2(Rows owner Ptr)Seed q Clear pbase len x Seg Inside)(BeforeTargets q Clear pbase len x Seg Inside)). }
exact(Ych sys after ready bs owner(proj1(proj2(StartRows owner Ptr))) (Ych after finish ready bs owner(proj1(Rows owner Ptr)) (unchanged_account_snapshot finish ready bs owner(f_equal fst Eq) (eq_trans(YbH _ _ _ _ Rdy)(eq_sym Dom)) (eq_trans(QUd.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))))). }
exact(YJH finish ready Eq(eq_trans(YbH _ _ _ _ Rdy)(eq_sym Dom)) (eq_trans(QUd.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))Links). }
destruct(YeEj after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ exact(Keep after Skip eq_refl eq_refl Live(fun owner _=>conj(Yjc after bs owner)(fun _ _ _ _ _ _ _ _=>eq_refl))). }
destruct raised;[pose proof(RaisedReturn eq_refl);congruence|].
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgY dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(YvO start after depth dispatch lower child _ M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yuu child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
assert(Data:Yx dispatch=Yx after).
{ change(Yx(Yj dispatch)=Yx after);rewrite DispatchFrame;exact DepthData. }
pose proof(YbH _ _ _ _ Dispatch)as Dom.
pose proof(QUd.reached_byte_order _ _ _ _ Dispatch)as Byte.
destruct(evaluate_invariants _ _ _ _ Eval)as(DomEnd&_&ByteEnd&_).
enough(DispatchResult:Yav ended/\target_step sys dispatch ended bs tx arr).
{ apply(Keep finish Journal).
- change(memaddrs(Yj finish)=memaddrs after);rewrite End;exact(eq_trans DomEnd Dom).
- change(be(Yj finish)=be after);rewrite End;exact(eq_trans ByteEnd Byte).
- exact(Ycc ended finish End(proj1 DispatchResult)).
- intros owner Ptr.
pose proof(proj1(StartRows owner Ptr))as TsAfter.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in TsAfter;injection TsAfter as<-.
refine(target_step_frame sys after ended finish bs tx arr End(target_step_trans sys after dispatch ended bs tx arr _(proj2 DispatchResult))).
split;[exact(unchanged_account_snapshot after dispatch bs tx(f_equal fst Data)Dom Byte)|].
intros _ q _ b0 len x _ _;exact(f_equal(fun m=>m x)(f_equal fst Data:memory dispatch=memory after)). }
refine(history_dispatch_links input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime _(YJH after dispatch Data Dom Byte Live)).
intros ptr Read;unfold Yl in Read,TargetAtChild;rewrite(f_equal fst Data:memory dispatch=memory after),TargetAtChild in Read;injection Read as<-.
destruct(YeFS input ctxt s0 k b sys YaN dispatch pl target lower D Beacon Local Root Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P AtDispatch)as(nib&Nib&NLo&Sp&_).
split;[exact(Yirq start sys target M(Yaa _ _ _ D)Root Target)|].
split;[exact Sp|intros n0 N0;rewrite Nib in N0;injection N0 as<-;exact NLo].
Qed.
End Qd3h.
Module Qd3i.
  Import Qol Qceo Qcep Q60 Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaD Qas QT Qdv Qj5 Qan Qa3 QaG QaP QQ QaH Qai Qb4 QJ Q1a Qlj QgQ Qh4 QcJ Qim Qi4 QcG QbL QfF QN Qgn QG Qa2 Qaz Qcp Qzq Q0O QnZ Qb3 QdZ Qmg QfJ.
Import QWu FrameIterationWork.
Import Qcd4 Qcd1 Qcd2 Qcd3 Qat QkD Qcd6 Qcfl Qlp QYX QcWv QMd Qcfq Q60 QfI Qcdw QcXB Qau Qcs Qcdy Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QmO QlT Qoi QnK QhK QhO QcZT QqH QY Qah Qn8 Qaw Qab Qbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qdv Qan FrameIterationWork Qa3 QaG QaP QQ QaH Qai Qb4 Qqt Qmg QhK Qn6 QqK Qim Qi4 QcG QN Qgn QG Qaz Qcp.
Import QpX Qo7 Qoz QAZ Qpn QgQ Qbu Qa2 QbL QfI QcU5 QpB QJ Qrs QcJ Q1a Qlj QnZ QcSW QWu Q0O Qne Qzq QdZ Qh4 QMd Qb3 Qcs QrG QkD Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab QoF QqC Qn8 Qah QgZ Qbp QT QnK Qoi QaE QoJ Qq6 QiV QhO Qrn Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q60 Qcti Qctj Qctk Qctl Qctm Qctn Qcto Qctr Qctq Qcts Qctt Qctu Qctv Qctw Qctx Qcty.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Variable W:word 64->N->Prop.
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x.
Let selB:=fun b len=>sel b len \/W b len.
Theorem YjkR input ctxt s0 k(head:state 64 HostMemory.HostMemory)cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start driver head ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n bo ->YbW bs tx log bo arr floor ->Yjv head msg owns -> (forall ev,YF head ev ->Ybw head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ybe start pl ->Yg0 start driver head -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) -> (forall b len,W b len ->owns b len/\w2n bo<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->Yga selB head -> (forall p len,sel p len ->owns p len) -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->YkT head cut Live -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a cut ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a(cut+1) ->Yga sel a) ->QcWv.covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel ->YfH dir(w2n arr+128) (w2n tx)sel head -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YfH dir(w2n arr+128) (w2n tx)sel x) ->forall x,live_history Live head x ->Yam Yap x=true ->cut<clock x ->forall b len p,W b len ->YD b len p ->memory x p=memory head p.
Proof.
intros D start Uc Pc Sc Site Digit Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR Area ClearHead Incl Sizes Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof Geo as(GA&GB&GC&GD&GE).
assert(J88:88<=QaE.YP)by(vm_compute;discriminate).
assert(PL:w2n pl<=w2n arr+128)by lia.
assert(Bound:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(PlBo:w2n pl<=w2n bo)by lia.
assert(SpBo:w2n YG<=w2n bo)by lia.
assert(BoFloor:w2n bo<=floor)by lia.
destruct(Ycd _ _ _ Uc Pc)as(Uplus&Pplus).
assert(InclB:forall p len,selB p len ->owns p len)by(intros p len[H|H];[exact(Incl p len H)|exact(proj1(Area p len H))]).
assert(SizesB:forall p len,selB p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)by(intros p len[H|H];[exact(Sizes p len H)|destruct(Area p len H)as(_&X1&X2&X3);split;[lia|split;assumption]]).
assert(Wide:forall x:state 64 HostMemory.HostMemory,YfH dir(w2n arr+128) (w2n tx)sel x ->YfH dir(w2n bo) (w2n tx)selB x).
{ intros x(hp&ps&rs&zs&ix&H&F&C);exists hp,ps,rs,zs,ix.
refine(conj H(conj F _));intros b len Q;destruct(C b len Q)as(A&B&E);split;[now left|split;[lia|exact E]]. }
assert(FinishB:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _.
refine(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Yo8 _ _ _ _ pre a Same(ReadsAt pre Hist On Tick)). }
assert(HeapWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Q60.Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(Qcty.history_setter_heap bs bo tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Q60.Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut Q60.Yq0).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YYW input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(PublishSites:forall a,reached driver head Ybo a ->YbC a log ->YGc a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo).
{ intros a Here Names.
refine(YHW input ctxt s0 k cut Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub Heads InclB(fun p len S=>proj2(SizesB p len S))Every(ClearCache selB ClearHead SizesB))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc Site KeyBo Heads InclB PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->forall b len p,selB b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->YD b len p ->YZ7 Qcs.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(InclB b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB M(Qaw.Yaa _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every InclB Stored CodeWords HeapWords HighWords)as BodyWords.
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB M Site PublishSites(fun p len S=>proj1(proj2(SizesB p len S)))InclB Mhead Room KeyBo SubR Geo Stored FinishB BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D InclB Site KeyBo Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc InclB Site KeyBo Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads InclB(fun p len S=>proj2(SizesB p len S))Stored(ClearCache selB ClearHead SizesB) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D M Uc Pc Site SpBo BoFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D M Site Digit PlBo KeyBo Geo Writers)as Reads.
intros x Past On Time b len p Pick Cell;destruct(Area b len Pick)as(_&X1&_&X3).
exact(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB head cut Mhead Reads(Wide head Selected)x Past On Time b len(or_intror Pick)X1 X3 p Cell).
Qed.
End Head.
End Qd3i.
Module Qd3j.
Import QR3 Qol Qceo Qcep Q60 Qne QiV Qq1 QoF QaU QqG Qoz QcF Qla Q6T QdB QtP Qe5 QcC QM1 Q4A Qcfd Qcfc Qcfb QcfS QcfT QcP Qti Qn9 QcY3 Qcfg Qn4 Qcff Qcfa QrO QaS QcfY QrK QcfX QrJ QcfW QrB QcTd Qcfh QBs QBj QGq QCc Qu9 Qev QpH QmH.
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
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QbZ QeK Qb9 Qas Qb2 QT QU Qdv Qcb Qj5 Qan Qa3 QaG Qah Qbp QaP QQ QaH Qb7 Qac Qai Qb4 Qd8 QJ Qd3 QeF Qn8 Q1a QcYt Qlj QgQ Qh4 QcJ Qim Qi4 Qjx QcG QbL Qck QfF Qb0 QY QaR QN Qgn QG Qa2 Qaz QbU Qcp Q4c Qzq Q0O QoU QnZ Qb3 QdZ Qmg QaJ QfJ.
Import QWu FrameIterationWork.
Import Qcfk Qtx Qcd4 Qcd1 Qcd2 Qcd3 QeB Qat QkD QZF QnJ Qek Qcd6 Qcfl Qlp QYX QcWv QMd Qcfq Q60 QfI Qcdw QcXB Qau Qcs Qcdy Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Qcr Qae Q7R Qgo.
Open Scope N_scope.
Import QmO QlT QcYH Qla QcYn.
Local Opaque evaluate Yi guestAst.
Import Qoi QnK QhK QhO QcgI QcZT QcD.
Import Qk3 Qlj QaR Qab Qae QQ.
Import Qcio Qcip Qciy Qcj1 QtP QmO Q9P QR3 Qcoy QctU.
Import QfL QcD5 QaI Qn9 QcF QqH Qcek.
Open Scope N_scope.
Import Qd3i.
  Definition area_segments {F} (W:word 64->N->Prop)(x y:state 64 F):=forall b len p,W b len ->YD b len p ->memory y p=memory x p.
Theorem YjkS input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N) (W:word 64->N->Prop):let bytes:=w2n stop-w2n reservation in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in let Live:=fun x=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->Ydg launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Ycj launch driver head ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->YbI start high ->Ya out(strlit "pl")pl ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) -> (forall x,reached driver head Yce x ->YbC x log) ->Yjv head msg owns -> (Yoy(Ydf head) ->Yp2 head bs msg(Ydf head)) -> (forall ev,YF head ev ->Ybi head ev msg) -> (forall ev,YF head ev ->Ybw head ev 16=0) ->Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Yny owns head ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) -> (forall q,target_clear sys bs tx arr q ->forall b len,YV q b len ->owns b len) -> (forall b len,W b len ->owns b len/\w2n bo<=w2n b/\24<=len/\w2n b+len<=w2n tx) -> (forall v item,Yay sys v item ->forall b len c q,W b len ->YV item c q ->YU c q b len) -> (forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->let WideLive:=fun x=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yav x) /\Ycs x in WideLive head ->YfH dir(w2n arr+128) (w2n tx)wide head ->YLP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->w2n(YE bs)+64<=w2n log ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before ->Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->exists tailfin x,evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ Qbp.driver_prefix head x/\Yam Yap x=true/\lower<clock x/\ live_history Live head x/\YkY x dir/\ Y4c bs arr tx msg fence first dir x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YLn x tailfin tx/\Yb7 tailfin tx) /\Live x/\ YvY sys head x bs tx arr) /\ Yj1 before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yay before w q ->Ylg bs arr tx reservation q/\YhB bs buf q) /\ (forall v prev w q,Yay sys v prev ->Yay before w q ->Yo7 tx prev q) /\ w2n msg+176<=w2n reservation/\ Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\ Ym6 tailfin before tx reservation/\ YpN(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\ YbF before msg/\ YnC before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\ YkY before dir/\YnV before dir tx/\ (forall area,Yin sys(Yc0 area) ->Ydp x dir area) /\ (forall area,Yin sys(Yc0 area) ->Ydp before dir area) /\ YcB before bs/\area_segments W head x.
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds PLName Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn AreaW ClearW Supply KeyGap Seen Output Size.
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YioW input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low) (reached_trans _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(YidC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbW bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:Yg0 start driver head).
{ exists out;exact(conj Out(reached_trans _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,Yin sys(Yc0 bound) ->Ydp head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(YisD head dir bound tx(proj1(YioK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head ltac:(intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:Ydp head dir(Yc0(YhD sys)tx) /\(forall m,Ya after(strlit "msg")m ->YbF head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(YioK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir(YhD sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(YicN head dir tx _ Area)as Seed.
destruct(Yid5 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yn sys hp ->YbY sys hp w q ->YhB bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yn in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(YhcB sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(YiO8 head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (QeB.YeW head hp dir parts records zones b len \/Qat.YV index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:YfH dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=YibQ head(w2n tx)owns).
pose proof(Yhc9 sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(YibS head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(YibR head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Ycg 20 base q ->Ycg 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:Yjv head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:Yny owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YQP input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high Yq0).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YYW input ctxt s0 k high Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Yg0 start Qcs.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHW input ctxt s0 k high Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yiek bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head high Mhead Own Room Bound Geo Setters)as Pending.
  assert(ReadParts:forall cut,high<=cut ->YkT head cut Live -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a cut ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a(cut+1) ->Yga sel a) -> (forall a,reached driver head Ybo a ->YbC a log ->YGc a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo) /\ YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\ covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\ history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycd _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbI start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut Yq0).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybo a ->YbC a log ->YGc a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo).
{ intros a Here Names.
refine(YHW input ctxt s0 k cut Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YD b len p ->YZ7 Qcs.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M(Qaw.Yaa _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi14 bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:YfH dir(w2n arr+128) (w2n tx)owns a).
{ exact(YPA a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(YiZm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind _).
exact(YilW bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(Yia1 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>Yild bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev OriginA LiveA Heads Every Epi Kind EntryE) (creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(Yism bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(Qaw.Yaa _ _ _ D)ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YD in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YAO Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Past OnX ltac:(lia)). }
destruct(Yiei bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>let Read:=YAO Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Yms _ _ _ _ O)))))))x Hist On ltac:(lia)in conj(YPA x dir(w2n arr+128) (w2n tx)sel owns Incl Read) (ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YUj _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(Yia4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)))as Step.
destruct(Yia2 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a lower ->Yga sel a) -> (forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->area_segments W head x) /\ (forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->YvY sys head x bs tx arr) /\ YiZS Live head dir(w2n tx)high(w2n arr+128)sel/\ (forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->YfH dir(w2n arr+128) (w2n tx)sel x) /\ YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ assert(Floors:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 Prior)))).
assert(OutTime:high<=clock out).
{ pose proof(Yas _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);unfold lower in Cut;lia. }
assert(KeyBo:w2n(YE bs)+64<=w2n bo)by(destruct Geo as(_&GB&_);lia).
assert(ReadsAt:forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YfH dir(w2n arr+128) (w2n tx)sel x).
{ intros x Hx Ox Tx;exact(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x Hx Ox ltac:(lia)). }
assert(CacheSeg:forall v item,Yay head v item ->item=originItem).
{ intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri).
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
refine(Yba head ht tx item originItem(YaQ _ _ _ Ri) (YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
assert(ClearArea:Yga(fun b len=>sel b len \/W b len)head).
{ intros v item Lc b len[Pick|InW]c q Seg;[exact(ClearHead v item Lc b len Pick c q Seg)|].
pose proof(CacheSeg v item Lc);subst item.
destruct PriorCache as(h0&P0a&P0b&P0c&P0d&C0).
pose proof(ClearW _ _(ex_intro _ h0(conj P0a(conj P0b(conj P0c(conj P0d C0)))))b len c q InW Seg)as Z.
clear -Z;unfold YU in*;lia. }
intros x Hx Ox Tx b len p InW InB.
exact(YjkR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel W input ctxt s0 k head high D U0 P0 Seeds Site Digit Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR(fun b0 l0 I=>conj(or_introl(proj1(AreaW b0 l0 I)))(proj2(AreaW b0 l0 I)))ClearArea Incl Sizes Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt x Hx Ox ltac:(unfold lower in Tx;lia)b len p InW InB). }
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Yba head ht tx item originItem(YaQ _ _ _ Ri) (YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:YiXq bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Yo8 _ _ _ _ pre a Same(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Hist On ltac:(lia))). }
assert(Residual:YiNH bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(YiXr bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q0O.YilS bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(Yti pre a dir _ Frame(Y7j _ _ _ _ _(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(YilT bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiNI input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:YkT head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(YeA x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>area_segments W head x/\YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) /\YvY sys head x bs tx arr/\YSX x dir tx(dimword 64) /\YkY x dir/\Y4c bs arr tx msg fence first dir x/\ (forall bound,Yin sys(Yc0 bound) ->Ydp x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a lower ->Yga sel a) -> (forall last,live_history Live head last ->lower<clock last ->Y7N head(clock last-1)) ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(EarlyX&Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(YilR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj(EarlyX x Hist On Time) (conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_))))))).
assert(Away:Yga sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yn in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(YibW Live head dir tx high(w2n arr+128)sel Mhead Selected(YibV head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(YiZW Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:Yd4 Live head a high)by(exists a;exact(conj(YUj Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(YisE Live head dir bound(w2n tx)high(w2n arr+128)sel Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(YeA x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjML input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (EarlyNow&WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YCf sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(YeA y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(YiXm input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(YioD bs pl rows n bo arr tx log buf msg fence first head lower Live start Mhead Actions Heads Every)as NonLog.
pose proof(Yio7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi))) (fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yio5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yio3 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(YinV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head lower Mhead Readers)as Steps.
pose proof(Yell Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Ych head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaP _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi1E bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&FinalLinks).
pose proof(Yisn final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns(YI _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:YbF before msg).
{ assert(Continue:YisH head msg high).
{ refine(YisM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (Yms _ _ _(high+1)Past0)).
- refine(Yish bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D U P Site Bound Geo Sub(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun z OriginZ=>StorageExit z(Yms _ _ _ high OriginZ)) (N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(YisK final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop SourcePub End0 Room Size _).
refine(YisJ head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(YilR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,Yin sys(Yc0 area) ->Ydp before dir area)by(exact(fun area S=>MoveBound area(AtBound area S))).
assert(LinkBefore:YcB before bs).
{ assert(TailLinks:Yav tf).
{ exact(Ycc final0 tf End0 FinalLinks). }
pose proof SourcePub as(RtT&DomT&ByteT&WriteT&KeysT).
pose proof RtT as(ht&_&_&_&_&_&_&_&_&_&_&_&BsT&TsT&_).
refine(Yhgr tf before bs pl rows n bo arr tx log buf msg fence first reservation stop RtT _ BufEnd Room Size DomT ByteT WriteT KeysT _).
- change(w2n YG)with 2701132496 in Sponge;lia.
- exact(proj2(proj2(TailLinks bs tx BsT TsT))). }
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound(conj AtBuilder(conj LinkBefore EarlyNow)))))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaJ(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(YioE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L) (fun addr Seed0=>Yine bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live input ctxt s0 k D M Site Digit Low Before After(Ying bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z) (Yinj bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yinm bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L)))) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yinq bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yint bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query(fun z L=>proj1(Tables z L)) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yiny bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (Yio1 bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query Light(fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (YioB bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables Heads Every(fun _ z=>z) (YioC bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End Qd3j.
Module Qd3k.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QlT QaT QciE QaP Q5S QgQ Qbp QtP Qat QciI Qcfd Qcfc QcfT QcP QBs QeN Qti Qc9j Q2N.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcC QQf QciK Qas QT Qa3 QaG QbF QaH QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG Qdw QfF QN Qat Qa2 Qt5 QfA Qcp Qcnv QY9 Q7r QciH QVy QH0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcjD QTJ Q3k QpH.
Import QcjL QcjR QcjS Qc9j.
Import QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX QnJ Qcja Qctc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qctd Qco1 QKn QpQ Q1J QfA Qawi Qawe.
Open Scope N_scope.
  Definition kept_address {F}(start:state 64 F)(pl bo a:word 64):=Yf6 pl bo a \/ (Yc1 start a/\w2n a+24<=w2n pl+64).
Definition prepared_kept {F}(start sys:state 64 F)lower pl bo:=forall s t child,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,kept_address start pl bo a ->memory t a=memory s a.
Lemma prepared_kept_early {F}(start sys:state 64 F)lower pl bo:prepared_kept start sys lower pl bo ->Yf0S sys lower pl bo.
Proof. intros K s t child At Act Run Cut a Field;exact(K s t child At Act Run Cut a(or_introl Field)). Qed.
  Definition low_piece(pl b:word 64)(len:N):=2701132496<=w2n b/\24<=len/\w2n b+len<=w2n pl+64.
Import Q5S.
Theorem reserve_clear_area(sys head:S)bs tx arr msg fence first owns(V:word 64->N->Prop):Qd3V.target_clear sys bs tx arr V ->88<=w2n bs ->account_snapshot sys head bs tx ->Yav head ->YbF head msg ->YaV head bs tx msg fence first owns ->YaV head bs tx msg fence first(fun b len=>owns b len \/V b len).
Proof.
intros Clear Low Snap Links(Aa&Ak) (hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|Seg]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_&_&End).
pose proof(YtX head hp r c k(YaQ head hp r R)Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+apply in_app_or in Peer as[J|J].
*assert(Ready:forall z,List.In z old ->YaB head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear))head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhSA _ _ _ _ Tr J)as(spec&Member& (_&Slot) &_).
pose proof(Floor spec(Yo r)Member Slot);left;lia.
+pose proof(Yxf head msg warm W Aa Ak r Hot);left;lia.
- intros b len[Owner|Seg];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L&Size&End);lia.
Qed.
End Qd3k.
Module Qd3l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QN QT QlO QvG QfA QvP.
Open Scope N_scope.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QN QT.
Import QbY Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Q1L.
Import alist.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition call_entry(start u:S)bo arr pl rows n bs c raw stable rcs:=Ylr start u bo arr pl rows n bs c/\ exists rdata rn rcap sdata sn scap,3<=rcap/\3<=scap/\ YKG start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs u/\ forall buf,FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) ->forall b len,YjkP bo raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n buf.
  End Qd3l.
Module Qd3m.
Import Qcrl Qat.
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
Import QZ QT Qag Qah QQ QbF Qac Qai QJ Qnu QY QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qad Qnu Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qgw Qab Qd2r Qd2s Qaw Qd2t QhN Qxs QBb QBc QvG QVz QcG QN Qev Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd30 Qd3Q.
Import Qae Qat Qb5 QLj QQk Qcsz Q7S QcsI QaT QcsE QcsH Qa5 Qcb Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT Qak Qac QA2 QR3 Qaa Q7a QQ QGg QGs Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ Qau.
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
Import Qb5 Qev Qas QeN QT Qai QJ Qab QpH QqH QPv QBj QQj QBs QN Qat QG Qaz QAW QuJ Qae QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO QEc QUQ QTs QWk QaT QWD QVg QH1 Qsj Qhv QqH QtW Qayp Qnx Qag QY QEL QTJ Q5S QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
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
Import QZ QT Qag Qcb Qtp QlG Qqh QQ Qai Qc4 QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import Qlf Qat Qa9 Qau QZ QaQ Qfk QaM QY QJ Qab Qa5 QQ Qac Qak Qad QvP Qh5.
Import QyK.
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
Import QZ QaM QQ QbF Qac QJ Qa5 QN QG Qak QUY.
Open Scope N_scope.
Import Qhv Qsj Qb5 Qaz.
Import QQu QA2 QH1 QmO QpH Qla QlT QqH Qq2 Qyj Qq5 Qev Qnx.
Import Qaw Qah Qti QmH.
Import QEL QRP QGg QFF Qag Qb8 Qcrt QEQ QW3 Qcrr QDX Qaa QGs.
Import QQk Qcs4 QcsL Qcs3 QPI Qd5 QSB Qcsy Qcss QvG QHx QzJ QY QkV.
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
Import QG QN Qai QQ QZ QaM Qb8 Qcb QcJ Qak Qa5 QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QW3 QDX.
Import Qd2o QQk.
Import Qd2p Qd3R Qd3Q Q8z Qd30 Qd2n Q52 Q9D Qd2m Qd3S Qd3T Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QuJ Qc4 QCD Qlf QhN QtW QHx QqB.
  Definition loop_state(start:S)bo arr pl rows n bs c raw stable rcs(s:S):=loop_entry start bo arr pl rows n bs c raw stable rcs s/\ YjjL(Y2I(Yqh s bo)arr)s bs arr/\ exists buf,FLOOKUP(globals s)Ybm=Some(ValWord buf) /\YjkH(Yqh s bo)arr buf.
Lemma Y17(start s:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:YKG start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->YSy s bo raw rdata rn rcap stable sdata sn scap.
Proof. intros(_&hp&_& (H&_&A&B&C&D&_) &_);exists hp;exact(conj H(conj A(conj B(conj C D)))). Qed.
Lemma YpX(s:S)bo raw rdata rn rcap stable sdata sn scap b len:YSy s bo raw rdata rn rcap stable sdata sn scap -> (Yqh s bo b len<->Yii raw rdata rcap stable sdata scap b len).
Proof.
intros B;split.
- intros(r&d&n&c&t&e&m&q&B1&J);destruct(YjkG s bo raw rdata r d rn rcap n c stable sdata t e sn scap m q B B1)as(-> & -> & -> & -> & -> & ->);exact J.
- intro J;exists raw,rdata,rn,rcap,stable,sdata,sn,scap;exact(conj B J).
Qed.
Lemma YjkT(s:S)bs bo arr:w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->Ye3 s bs arr ->Yql s bs bo arr.
Proof.
intros A B R hp items Bind Ready q I b len Seg;pose proof(R hp items Bind Ready q I b len Seg)as G.
unfold YU,Yds in*;lia.
Qed.
Lemma YjkU {F}(s:state 64 F)hp bs bo arr c(V W:word 64->N->Prop):(forall b len,W b len ->V b len) ->YFj s hp bs bo arr c V ->YFj s hp bs bo arr c W.
Proof.
intros Sub(L&R&I&d&p&r&z&b&f&Wt&Cov);split;[intros b0 l0 J;exact(L _ _(Sub _ _ J))|split;[|split]].
- intros h items Bind Ready q J x l y m V1;exact(R h items Bind Ready q J x l y m(Sub _ _ V1)).
- intros q Nm Rd x l y m V1;exact(I q Nm Rd x l y m(Sub _ _ V1)).
- exists d,p,r,z,b,f;split;[exact Wt|intros b0 l0 J;exact(Cov _ _(Sub _ _ J))].
Qed.
  Lemma YjkV(W:word 64->N->Prop)(sys u b:S)bs pl rows n bo bx arr:w2n bo<=w2n bx ->w2n bx+88<=w2n arr ->Yj b=Yj u ->Yjiw(YjkI W bs pl rows n bo bx arr)sys u u bs pl rows n bo bo arr ->Yjiw(YjkD W bs pl rows n bx arr)sys u b bs pl rows n bo bx arr.
Proof.
intros A B Fr Work;refine(Yjiy _ sys u b bs pl rows n bo bx arr Fr _ _).
- intros t buf tx log cell dir floor packet stop msg fence first(I&Each);split;[exact I|].
intros c l Vc;destruct(Each c l Vc)as(E1&E2&E3&E4);split;[exact E1|split;[exact E2|split]].
+exact(Ywg u b bs tx msg fence first _ Fr E3).
+intros Big w q L;exact(E4 Big w q(Yj7Y b u w q(eq_sym Fr)L)).
- intros buf v prev Inner hp0 registry oldRegions private Arch.
destruct(Work buf v prev Inner hp0 registry oldRegions private Arch)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&tailfin&initialX&Body&L1&L2&L3&Fit).
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,tailfin,initialX;split;[|exact Fit].
exact(YjjV bs pl rows n bo bx arr tx log buf msg fence first A B sys u u Inner hp0 registry oldRegions private name dir floor packet stop tailfin initialX L1 L2 L3(YjjX W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Fit))Body).
Qed.
Local Example tail_keeps_ts:keeps_key(strlit "ts")Yipn Yee=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_keeps_buffer:keeps_key Ybm Yht Yae=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjkW input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yhq start lower ->Yfe start(lower+1) ->YkN start bo pl bs cell ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs cell ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->count_state start fin bo arr pl rows n bs cell ->loop_state start bo arr pl rows n bs cell raw stable rcs en ->Yjit en fin rv lower site ls mid val caller z u mark ->reached QG.entry_call start YEk mark ->evaluate(YEk,mark)=(Some(panSem.Return rv),last) ->Yj fin=Yj last -> (YOj en bo bs arr ->YjLn start en caller u bs pl rows n bo arr) ->loop_writes start lower en caller bo arr pl rows n bs cell raw stable rcs ->loop_state start bo arr pl rows n bs cell raw stable rcs fin.
Proof.
intros D start lower U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State StateF(Entry0&Clear0&buf&Kb&Sides)Path ToAfter After Same Scans Writes.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
assert(Fresh:reached QG.entry_call start fresh_tx_call en).
{ change Yae with(Seq fresh_tx_call(Ydv false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start en fresh_tx_call M Base eq_refl Fresh)as(tx&Pt&_&_&Al).
change(Yn en tx)in Pt.
assert(Sides0:YjjM(Yqh en bo)arr)by(intros c l J;exact(proj1(Sides c l J))).
pose proof(YjjO _ en bo bs arr(ex_intro _ tx(conj Pt Al))Sides0(fun c l J=>J)Clear0)as Sel.
destruct(Yjj3 input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark D U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State Entry0 Sel Path(Scans Sel)Writes)as((PlSpot&KeyBo&Order) & (rdata&rn&rcap&sdata&sn&scap&tx1&log1&buf1&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&RCap&SCap&Ready&Ord&World) &CacheU&Watch).
destruct Path as(Trail&Seen&Enter&Body&Time&Name&Visit&End&Tz&Reach&Inc&Tmark&cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound0.
pose proof(Y17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as VecE.
set(V:=Yii raw rdata rcap stable sdata scap)in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
pose proof(path_mapped _ _ _ _ M Root)as Men.
  destruct(YL2 input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(_&Vectors&_).
assert(Heads:w2n bo+88<=w2n raw/\w2n raw+24+128<=w2n arr/\w2n arr+128<=w2n stable).
{ destruct Vectors as(r0&count&logs&ld&st&da& (_&_&_&Fields) &_&S1&S2&S3&S4&S5&_).
destruct(Fields 40 logs ltac:(cbn;tauto))as(_&_&F1);destruct(Fields 72 st ltac:(cbn;tauto))as(_&_&F2).
change(Yl first bo 40=Word logs)in F1;change(Yl first bo 72=Word st)in F2.
rewrite Raw in F1;injection F1 as<-;rewrite St in F2;injection F2 as<-;lia. }
destruct Heads as(HRaw&HArr&HStable).
pose proof VecE as(hE&PE&_&_& (_&_&_&HdR& (EdR&CapE)) & (_&_&_&HdS& (EdS&_))).
assert(hE=tx)by(unfold Yn in PE,Pt;rewrite PE in Pt;now injection Pt);subst hE.
assert(Vtx:forall b len,V b len ->w2n b+len<=w2n tx)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
pose proof World as(ReadyC& (RtC&_) &_&_&_&KbC&_).
pose proof RtC as(topC&_&_&_&_&_&_&_&_&_&_&_&_&TsC&_).
assert(tx1=tx).
{ assert(TsU:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx1)).
{ rewrite(proj2(Yaf _ _(proj1 edit_room_checks)_ _ _ _(proj1 Mc)tail_keeps_ts Reach));exact TsC. }
pose proof(Y9L start en u tx1 M Base Root Route TsU)as P1.
unfold Yn in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx1.
assert(buf1=buf).
{ pose proof(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _(proj1 Men)body_keeps_buffer Visit))as K1.
change Ybm with(strlit "bal_key_buf")in K1,Kb;rewrite KbC,Kb in K1;now injection K1. }
subst buf1.
pose proof Ord as(_&_&_&_&_&ArrBuf&_&BufTx&_).
assert(Heads0:w2n raw+24<=w2n stable)by lia.
assert(BoArr:w2n bo+88<=w2n arr)by lia.
assert(ArrTx:w2n arr+128<=w2n tx)by lia.
  destruct(Sel buf Kb)as(v&prev&Inner&hp0&registry&oldRegions&private&Arch).
destruct(Scans Sel buf v prev Inner hp0 registry oldRegions private Arch)as(tx2&log2&name2&dir2&floor2&packet2&stop2&msg2&fence2&first2&X2&_&Warm2&Data2&_&_&_&_&_&_&_&_&Input2&_&Rt2&_).
pose proof(proj1 Input2)as(top2&_&_&_&_&_&_&BsTx2&TxF2&FM2&MF2&_&_&Ts2&_).
assert(tx2=tx).
{ pose proof(Y9L start en u tx2 M Base Root Route Ts2)as P1.
unfold Yn in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx2.
destruct(vectors_after_prefix input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log2 buf msg2 fence2 first2 private Inner cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ D Cont U P Run ltac:(lia)Frame Data2 Warm2 World RCap SCap Heads0 Vtx BoArr ArrTx Rt2)as(rdata1&rn1&rcap1&sdata1&sn1&scap1&lo&RGrow&SGrow&Cell32&PlR&PlS&New&_&FLo&VLo&_&_).
fold V in VLo;set(V1:=Yii raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(TxLo:w2n tx<=w2n lo)by lia.
set(W:=fun b len=>(V b len \/V1 b len) /\w2n arr+128<=w2n b).
set(bx:=(n2w(w2n arr-88):word 64)).
assert(Bx:w2n bx=w2n arr-88)by(unfold bx;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt arr);lia).
assert(SidesV:YjkH V arr buf)by(intros b len J;exact(Sides b len(proj2(YpX _ _ _ _ _ _ _ _ _ _ b len VecE)J))).
assert(Watched:Yjiw(YjkI W bs pl rows n bo bx arr)en u u bs pl rows n bo bo arr).
{ apply Watch.
exact(YjkJ input ctxt s0 k lower en caller cut u bs pl rows n bo bx arr cell raw rdata rn rcap stable sdata sn scap rcs tx log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held rdata1 rn1 rcap1 sdata1 sn1 scap1 buf D Cont U P Run ltac:(lia)Frame Pt World RCap SCap Heads0 Vtx BoArr ArrTx BufTx Kb SidesV New ltac:(lia)ltac:(lia)). }
assert(ClearW:YjjG W en bs arr).
{ refine(YjjH(Y2I(Yqh en bo)arr)W en bs arr tx Pt _ _(Clear0 tx Pt Al)).
- intros c l([J|J] &Hi).
+left;split;[exact(proj2(YpX _ _ _ _ _ _ _ _ _ _ c l VecE)J)|exact Hi].
+destruct(VLo c l J)as[J1|J1];[left;split;[exact(proj2(YpX _ _ _ _ _ _ _ _ _ _ c l VecE)J1)|exact Hi]|right;lia].
- pose proof State as(((_&_&_&Reads&_) &_) &_);eexists;exact Reads. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&KeyLo&_).
pose proof State as(((((_&_&PlBs&_) &_) &_) &_) &_).
destruct(YjkL start mark YEk M Base after_merge_marked ToAfter)as(top&Ptop&_&CapT&AlT).
change(Yn mark top)in Ptop.
assert(Lim:w2n top<=w2n Yy)by(change(w2n Yy)with scratchStart;exact CapT).
destruct(YjkE W input ctxt s0 k en u mark bs pl rows n bo bx arr cell lower D M Base U P Root Route Inc Tmark(proj1(proj2 PlSpot))Sponge PlBs KeyLo KeyBo Order BoArr ltac:(lia)ltac:(lia)ltac:(lia)State Places(fun b final _ Fr _=>YjkV W en u b bs pl rows n bo bx arr ltac:(lia)ltac:(lia)Fr Watched)CacheU(ex_intro _ top(conj Ptop(conj AlT Lim)))ClearW Sides0(fun c l J=>conj(or_introl(proj1(YpX _ _ _ _ _ _ _ _ _ _ c l VecE)(proj1 J)))(proj2 J)))as(Low&RowsM&Later).
  pose proof(path_mapped _ _ _ _ M ToAfter)as Mm.
destruct(Yjiv mark last _ Mm After)as(Keys&Dom&Byte&Mem).
assert(KeysF:forall key,List.In key(strlit "heap_ptr"::strlit "ws"::Yag true::Yha) ->FLOOKUP(globals fin)key=FLOOKUP(globals mark)key).
{ intros key I;rewrite<-(Keys key I);exact(f_equal(fun s=>FLOOKUP(globals s)key)Same). }
assert(DomF:memaddrs fin=memaddrs mark)by exact(eq_trans(f_equal memaddrs Same)Dom).
assert(ByteF:be fin=be mark)by exact(eq_trans(f_equal be Same)Byte).
assert(MemF:forall a,memory fin a=memory mark a)by(intro a;exact(eq_trans(f_equal(fun s=>memory s a)Same)(Mem a))).
assert(PtF:Yn fin top)by(unfold Yn;rewrite(KeysF _(or_introl eq_refl));exact Ptop).
assert(SameTop:forall h,Yn mark h ->w2n h<=w2n top).
{ intros h H;unfold Yn in H,Ptop;rewrite H in Ptop;injection Ptop as ->;exact(N.le_refl _). }
destruct(Later fin(ex_intro _ top(conj PtF(conj AlT(conj SameTop Lim))))DomF ByteF(fun key I=>KeysF key ltac:(cbn in I|- *;unfold Ybm in I;intuition))MemF)as(ClearF&KeptF&RegionF&CacheF).
destruct New as(topU&PU& (_&Slot40) & (_&Slot72) & ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(YjkM u mark mark(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Route)))Inc eq_refl topU top PU RCapU Ptop)as Rise.
destruct(evaluate_invariants _ _ _ _ Inc)as(DomI&_).
pose proof(w2n_lt arr)as SmallA;pose proof(w2n_lt top)as SmallT.
assert(LowF:forall a:word 64,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bx ->memory fin a=memory u a)by(intros a A B;rewrite MemF;exact(Low a A B)).
assert(StF:forall o,o+8<=24 ->memory fin(stable+n2w o)%w=memory u(stable+n2w o)%w).
{ intros o Lo;refine(KeptF stable 24 _(conj(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))HStable)_).
unfold YD;rewrite Yq by(pose proof(w2n_lt sdata);lia);lia. }
assert(OldDom:memaddrs fin=memaddrs u)by exact(eq_trans DomF DomI).
pose proof ReadyC as(_&hC&_& (_&_& (D40&_) & (D72&_) &_) &_&CellC).
assert(DomC:memaddrs u=memaddrs caller).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dr&_);rewrite<-Dr;exact(f_equal memaddrs(eq_sym Frame)). }
assert(NewF:YSy fin bo raw rdata1 rn1 rcap1 stable sdata1 sn1 scap1).
{ exists top;split;[exact PtF|split;[split|split;[split|split]]].
- rewrite OldDom,DomC;exact D40.
- unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact Slot40.
- rewrite OldDom,DomC;exact D72.
- unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact Slot72.
- split;[|exact(conj RPos(conj RSz(conj RHd(conj(N.le_trans _ _ _ REd Rise)Lim))))].
unfold YeR,Yl in*;rewrite !LowF by(rewrite Yq by lia;lia);auto.
- split;[|exact(conj SPos(conj SSz(conj SHd(conj(N.le_trans _ _ _ SEd Rise)Lim))))].
unfold YeR,Yl in*;rewrite !StF by lia;auto. }
pose proof StateF as(((CatF&CacheFin&_&ReadsF&_) &_) &_).
assert(High88:forall b len,V1 b len ->w2n bo+88<=w2n b/\24<=len)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
assert(SidesN:YjkH V1 arr buf).
{ intros b len J;destruct(VLo b len J)as[J1|J1];[exact(SidesV b len J1)|lia]. }
assert(StateM:count_state start mark bo arr pl rows n bs cell).
{ refine(Yj9t start bo arr pl rows n bs cell Order KeyLo fin mark top top _ PtF Ptop(conj(N.le_refl _)Lim)(fun A=>A)(eq_sym DomF)(eq_sym ByteF)_(fun key I=>eq_sym(KeysF key(or_intror I)))StateF).
- exact(YI _ _ _ _ Tx Men).
- intros a _ _ _;exact(eq_sym(MemF a)). }
assert(RowsF:Yql fin bs bo arr).
{ refine(proj2(Yej0 mark fin bs pl rows n bo arr cell top(Yei1 bo arr)(proj1(proj1(proj1 StateM)))Ptop DomF ByteF(fun a _ _=>MemF a)_)).
exact(YjkT mark bs bo arr ltac:(lia)ltac:(lia)RowsM). }
set(L:=fun b len=>V1 b len/\w2n b+len<=w2n arr+128).
assert(RegF:YFj fin top bs bo arr cell V1).
{ refine(YjkU fin top bs bo arr cell(fun b len=>L b len \/W b len)V1 _(YjkO fin top bo arr bs cell L W(YjkN fin top bo arr pl rows n bs cell L CatF RowsF PtF _) (RegionF top bo cell PtF CatF _))).
- intros b len J;destruct(proj1(SidesN b len J));[left;now split|right;split;[now right|assumption]].
- intros b len(J&E);destruct(High88 b len J);auto.
- intros b len(_&Hi);lia. }
assert(ApartR:YU rdata1(8*rcap1)stable 24).
{ destruct PlR as[(-> & ->)|F];[|unfold YU;lia].
destruct Ready as(_&h9&_& (_&_&_&_&_&_&_&ApR&_) &_);exact ApR. }
split;[|split].
- exists rdata1,rn1,rcap1,sdata1,sn1,scap1;split;[lia|split;[lia|]].
split;[exact CacheFin|exists top;split;[exact Lim|split;[|split;[exact RowsF|]]]].
+destruct NewF as(t9&P9&A40&A72&Fr&Fs).
assert(t9=top)by(unfold Yn in P9,PtF;rewrite P9 in PtF;now injection PtF);subst t9.
refine(conj PtF(conj CatF(conj A40(conj A72(conj Fr(conj Fs(conj _(conj ApartR(conj RegF _))))))))).
*unfold YU;lia.
*intros w q Wt b len Seg Hi p l J;destruct(proj1(SidesN p l J))as[J1|J1];[unfold YU;lia|].
exact(CacheF top PtF w q Wt b len Seg Hi p l(conj(or_intror J)J1)).
+unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);rewrite Cell32;exact CellC.
- intros hf Hf Af.
refine(YjjH W _ fin bs arr hf Hf _(ex_intro(fun area=>Yin fin(Yc0 area))(YhD fin)ReadsF)ClearF).
intros c l(J&Hi);left;exact(conj(or_intror(proj1(YpX _ _ _ _ _ _ _ _ _ _ c l NewF)J))Hi).
- exists buf;split.
+refine(eq_trans(Yao _ _(proj1 builder_key_checks)(Yae,en)(proj1 Men)body_keeps_buffer _ _ Tx)Kb).
+intros b len J;exact(SidesN b len(proj1(YpX _ _ _ _ _ _ _ _ _ _ b len NewF)J)).
Qed.
End Qd3m.
Module Qd3n.
Import QeN Qef QaM Qdc ProtectedGlobal Qhy QaX QhI QeT Qb8 QfS Qbe QmH QlT QJK QCf QlO Qb5 Qgw QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QU.
Import Parameters.
Import QG QaA QQ QY.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL Qev QX6.
Import QYm.
Import QNq QYB QYO QbY Qak Qac QaI QdO Qab QdK Qe8 Qd5 Qlf QaQ QsD QT Qag QU Qcb QlG QQ Qc4 QJ QN Qei QjP QaA QED Qat QiN QZ Qaa Qas QG QY QqB Qa9 Qae Qai QaT Qav Qad Qo3 Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac QY Qai QaI Qak QdK QbY QlG Qc4 Qcb QZ Qae Qad Qav Qh5.
Import QPz Qcb QOO QlY QjP Qc4 QsD QxW Qq2 QY9 QcqI.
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
Import Parameters.
Import QdO Qb5 Qqh QOO QlY QJ Qae Qaa QaI Qai Qab QQ QG QN QT Qac Qad Qag Qaz QlO QvG QvP Qev Qb8 Qqw.
Open Scope N_scope.
Import QZ Qcb.
Import Qh5.
Import Qa9 Qat QaT Qb5 Q3p QCB Q38 Qlf Qgw.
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
Import Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qad Qae.
Import QZ Qag Qaa QbY Qak Qac Qdc QgI QaM Qab QY6.
Import Qgw.
Import Qav QaQ QkC.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qat QCB QDX Q37 QqB.
Import Qas QJs QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY QZ9 Q47 QZ2 Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QkP Qd5 Q1L QjP Qei Qc4 QsD QlG QxW Qvy QLC QIu.
Import alist.
Import QeT QaA QdK Qe8 Qo3 Qq9 QNp QTd QMn QnE.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd3m Qd3R Q52 Q9D Qd2y QDo QvG Qxs QBb QBc Qd2m Qsj Qev QCD Qgw.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Section Walk.
Variables(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64).
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation W s:=(count_state start s bo arr pl rows n bs cell/\loop_state start bo arr pl rows n bs cell raw stable rcs s).
Lemma YjkX s:W s ->exists hp,Yn s hp/\w2n hp<=w2n Yy/\w2n bs+80<=w2n hp/\88<=w2n bs/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs).
Proof. intros(C&_);exact(Yj9u start bo arr pl rows n bs cell BlockLow KeyLo s C). Qed.
  Theorem YjkY s t hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->(aligned 3 top ->aligned 3 hp) ->memaddrs t=memaddrs s ->be t=be s ->YZL s t hp bs -> (forall k,List.In k(strlit "ws"::Yag true::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->W s ->W t.
Proof.
intros M H T Span Al Dom Byte Keep Keys(C&Entry&Clear&buf&Kb&Sides).
assert(Entry1:loop_entry start bo arr pl rows n bs cell raw stable rcs t).
{ refine(YjLD start bo arr pl rows n bs cell raw stable rcs BlockLow s t hp top M H T Span Dom Byte Keep _ Entry).
intros k[E|I];[exact(Keys k(or_introl E))|exact(Keys k(or_intror(or_intror I)))]. }
pose proof Entry as(rdata&rn&rcap&sdata&sn&scap&R1&R2&Ready).
pose proof(Y17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as Vec.
assert(Vec1:YSy t bo raw rdata rn rcap stable sdata sn scap).
{ pose proof Vec as(h&P& (D40&Slot40) & (D72&Slot72) & ((A1&A2&A3) &A4&A5&A6& (A7&A8)) & ((B1&B2&B3) &B4&B5&B6& (B7&B8))).
assert(h=hp)by(unfold Yn in P,H;rewrite P in H;now injection H);subst h.
destruct Ready as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
pose proof(w2n_lt hp)as Small.
destruct(YjkX s(conj C(conj Entry(conj Clear(ex_intro _ buf(conj Kb Sides))))))as(_&_&_&_&BsLow&_).
exists top;split;[exact T|].
assert(E:forall(l:word 64)o,w2n bo<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L1 L2;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yq;lia).
apply Keep;rewrite Eo;[lia|lia|right;lia]. }
split;[split;[rewrite Dom;exact D40|unfold Yl in*;rewrite E by lia;exact Slot40]|].
split;[split;[rewrite Dom;exact D72|unfold Yl in*;rewrite E by lia;exact Slot72]|].
unfold YIW,YeR,Yl in*;rewrite !E by lia;split;repeat split;auto;lia. }
split;[|split;[exact Entry1|split]].
- exact(Yj9t start bo arr pl rows n bs cell BlockLow KeyLo s t hp top M H T Span Al Dom Byte Keep Keys C).
- intros h1 P1 A1.
refine(YjjH(Y2I(Yqh s bo)arr)_ t bs arr h1 P1 _ _(YjjP _ start s t bo arr pl rows n bs cell hp top M H T Span Al KeyLo Dom Byte Keep Keys(proj1 C)Clear h1 P1 A1)).
+intros c k(J&Hi);left;split;[|exact Hi].
exact(proj2(YpX _ _ _ _ _ _ _ _ _ _ c k Vec)(proj1(YpX _ _ _ _ _ _ _ _ _ _ c k Vec1)J)).
+pose proof(Yj9t start bo arr pl rows n bs cell BlockLow KeyLo s t hp top M H T Span Al Dom Byte Keep Keys C)as(((_&_&_&Reads&_) &_) &_).
eexists;exact Reads.
- exists buf;split.
+rewrite<-Kb;apply Keys;unfold Ybm;cbn;tauto.
+intros b len J;exact(Sides b len(proj2(YpX _ _ _ _ _ _ _ _ _ _ b len Vec)(proj1(YpX _ _ _ _ _ _ _ _ _ _ b len Vec1)J))).
Qed.
Lemma YjkZ s t:mapped s ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(strlit "heap_ptr"::strlit "ws"::Yag true::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->W s ->W t.
Proof.
intros M Mem Dom Byte Keys C;destruct(YjkX s C)as(hp&H&Lim&_).
refine(YjkY s t hp hp M H _(conj(N.le_refl _)Lim)(fun A=>A)Dom Byte _ _ C).
- unfold Yn in*;rewrite(Keys(strlit "heap_ptr")(or_introl eq_refl));exact H.
- intros a _ _ _;now rewrite Mem.
- intros k In;exact(Keys k(or_intror In)).
Qed.
Lemma Yjka s t:mapped s ->Yj t=Yj s ->W s ->W t.
Proof.
intros M E;refine(YjkZ s t M(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_).
intros k _;exact(f_equal(fun z=>FLOOKUP(globals z)k)E).
Qed.
Lemma Yjkb s t:mapped s ->evaluate(YpM,s)=(None,t) ->W s ->W t.
Proof.
intros M Run C;destruct(YjkX s C)as(hp&H&Lim&Room&Low&Bs).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YYn en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s)by(apply(proj1(Effects bs ltac:(left;lia)))).
refine(YjkY s(set_locals(locals s)last)hp hp M H _(conj(N.le_refl _)Lim)(fun A=>A)Dom Byte _ _ C).
- unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact H.
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YC QG.entry_call start lower.
Hypothesis Saved:YB QG.entry_call start lower.
Local Example both_fresh_keeps_ws:keeps_key(strlit "ws")YmX Qc4.fresh_tx_call=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yjkc s t:lower<=clock t ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->W s ->W t.
Proof.
intros Cut At Run.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ys3 start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&Ts&_&Dom&Byte&Keep).
destruct(YPJ start s t Mapped Base At Run)as(owner&top&_&_&Tx&Ptr&_&Range&_).
rewrite Ts in Tx;injection Tx as<-.
destruct(fresh_tx_site_heap start s Qc4.fresh_tx_call Mapped Base eq_refl At)as(q&Hq&_&_&Al).
unfold Yn in H,Hq;rewrite H in Hq;injection Hq as<-.
pose proof(path_mapped _ _ _ _ Mapped At)as Ms.
refine(YjkY s t hp top Ms H Ptr ltac:(lia)(fun _=>Al)Dom Byte _ _).
- intros a L E _;exact(Keep a L E).
- intros key[<-|[<-|In]].
+exact(Yao(strlit "ws")YmX(proj1 decoder_keeps_ws)(Qc4.fresh_tx_call,s)(proj1 Ms)both_fresh_keeps_ws _ _ Run).
+exact(Yao _ _(index_names_closed true)(Qc4.fresh_tx_call,s)(proj1 Ms)(proj1 Yj9Y)_ _ Run).
+pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yao _ _ C(Qc4.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
Qed.
Local Example both_decoder_writers:forallb(YaD Ycpt writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yjkd s t v:lower<=clock t ->reached QG.entry_call start Yln s ->evaluate(Yln,s)=(Some(panSem.Return v),t) ->W s ->W t.
Proof.
intros Cut At Run C;destruct(YjkX s C)as(hp&H&Lim&Room&Low&_).
pose proof(path_mapped _ _ _ _ Mapped At)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YCP Ycpt both_decoder_writers decoder_entry_after_entry eq_refl eq_refl eq_refl start s Yln Mapped Base eq_refl At)as(q&Hq&_&_&Al).
unfold Yn in Hq;pose proof H as H1;unfold Yn in H1;rewrite H1 in Hq;injection Hq as<-.
destruct(YeAf start s t lower v hp Mapped Base Paired Saved ltac:(lia)At H ltac:(lia)Run)as(top&Ptr&Grow&Limit&Words&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YjkY s t hp top Ms H Ptr(conj Grow Limit)(fun _=>Al)Dom Byte _ _ C).
- intros a L E _;exact(Words a L E).
- intros key[<-|[<-|In]];[|exact(Yao _ _(index_names_closed true)(Yln,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)|exact(Keys key In)].
exact(Yao(strlit "ws")YmX(proj1 decoder_keeps_ws)(Yln,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run).
Qed.
  Theorem Yjke b en:reached QG.entry_call start YaM b -> (forall h t,reached QG.entry_call start Ygk h ->evaluate(Ygk,h)=(None,t) ->reached QG.entry_call start Yhd t ->lower<=clock t ->W t) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->W u ->W v) ->reached QG.entry_call start Yae en ->lower<=clock en ->W en.
Proof.
intros At After0 Step Ren Time.
pose proof Mapped as M;pose proof Base as B.
destruct(YJp start en M Ren)as(init0&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yas _ _ _ _ ToEn)as Ti.
destruct(YLH start init0 M Seen)as(b1&At1&Path);pose proof(proj1(path_mapped _ _ _ _ M At1))as C.
pose proof(YtS _ _ _ _ _ b1 init0 systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(reached QG.entry_call start YaM b1)in At1.
pose proof(YeT start b b1(proj1 M)At At1)as<-.
change(caller_path Yk8(Seq Yeb Yfs)init0(Seq YjF Yof)b)in Way.
destruct(YvU Yk8 _ init0 b YjF Yof eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_binding Yk8 _ init0 bret(strlit "lasth")One Ycu7(Seq YCB Yja)eq_refl Next)as(val1&Arg&Valid&More).
destruct(YvU Yk8 _ init0 _ YCB Yja eq_refl More)as(h&Hash&History).
change(caller_path Yk8(Seq Yeb Yfs)init0(Seq Ygk Yhd)h)in History.
destruct(YvU Yk8 _ init0 h Ygk Yhd eq_refl History)as(t&Run&Tail).
assert(Rb:reached YlK b Yof bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Bh:reached YlK b Yja h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
pose proof(reached_trans _ _ _ _ _ _ At Bh)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(Cut0:clock init0<=clock t)by(exact(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
destruct history_call_is_system as(args&Args).
assert(Rc:reached QG.entry_call start Ygk h).
{ eapply reached_child;[exact Rh|];change Yja with(Seq Ygk Yhd);apply seq_left_run. }
destruct(YSJ start h M Rc)as(b2&ret&B2&BeaconRun&_&FrameH&Th&_).
pose proof(YeT start b b2(proj1 M)At B2)as<-.
assert(BeaconAt:reached QG.entry_call start YjF b).
{ rewrite(proj1 beacon_call_shape)in At;eapply reached_child;[exact At|apply seq_left_run]. }
pose proof(YI _ _ _ _ BeaconRun(path_mapped _ _ _ _ M BeaconAt))as Mret.
pose proof(evaluate_clock _ _ _ _ Run)as Trun.
assert(Rt:reached QG.entry_call start Yhd t).
{ eapply reached_child;[exact Rh|];change Yja with(Seq Ygk Yhd);apply seq_right_run;exact Run. }
assert(It:W t)by(exact(After0 h t Rc Run Rt ltac:(lia))).
set(inv:=fun u:S=>mapped u/\W u).
assert(Same:forall u v,inv u ->Yj v=Yj u ->inv v).
{ intros u v(Mu&Cu)E;split;[change(mapped(Yj v));now rewrite E|exact(Yjka u v Mu E Cu)]. }
assert(First:inv init0).
{ pose proof(path_mapped _ _ _ _ M Rt)as Mt.
destruct(YvU Yk8 _ init0 _ panLang.Skip _ eq_refl Tail)as(u0&Sk&Tail1).
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R1:reached QG.entry_call start(Seq fresh_tx_call(Seq YpM YtN))t).
{ eapply reached_child;[exact Rt|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YvU Yk8 _ init0 _ fresh_tx_call(Seq YpM YtN)eq_refl Tail1)as(v&Fresh&Tail2).
assert(FreshAt:reached QG.entry_call start fresh_tx_call t)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail2))as Tv.
pose proof(Yjkc _ v ltac:(lia)FreshAt Fresh It)as Cv.
assert(R2:reached QG.entry_call start(Seq YpM YtN)v)by(eapply reached_child;[exact R1|apply seq_right_run;exact Fresh]).
pose proof(path_mapped _ _ _ _ M R2)as Mv.
destruct(YvU Yk8 _ init0 v YpM YtN eq_refl Tail2)as(w&Anc&Tail3).
pose proof(Yjkb v w Mv Anc Cv)as Cw.
pose proof(YI _ _ _ _ Anc Mv)as Mw.
change(YtN)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs)))in Tail3.
destruct(open_binding Yk8 _ init0 w _ _ _ _ eq_refl Tail3)as(v1&_&_&Tail4).
destruct(open_binding Yk8 _ init0 _ _ _ _ _ eq_refl Tail4)as(v2&_&_&Tail5).
assert(E:init0=set_var(strlit "i")v2(set_var(strlit "ptxs")v1 w)).
{ inversion Tail5;subst;first[reflexivity|match goal with H:Yk8 _=false|- _=>vm_compute in H;discriminate H end]. }
exact(Same w init0(conj Mw Cw)(f_equal Yj E)). }
refine(proj2(Yefj start lower inv(fun u v E I0=>Same u v I0 E)_ _ en M Ren Time _)).
- intros u v r Site Ev Tv(Mu&Cu);split;[exact(YI _ _ _ _ Ev Mu)|exact(Yjkd u v r Tv Site Ev Cu)].
- intros u v r Site Ev Tv(Mu&Cu);split;[exact(YI _ _ _ _ Ev Mu)|].
pose proof(evaluate_clock _ _ _ _ Ev).
exact(Step u v r Site Ev Tv Cu).
- intros i Ri;pose proof(Yewa start init0 i M Seen Ri)as<-;exact First.
Qed.
End Walk.
End Qd3n.
Module Qd3o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QQ QG QN QT QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import Qcb.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QG QQ QN QT.
Import QbG QbY Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QO9 Q1L.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QO9 QcIL Q5P QuY Qsj Qq2 Qb8 Qe8 QaX Qcb QQ.
      Definition history_mark(p:prog 64):=match p with|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "history_storage_address") |_=>false end.
Example history_site_route:unique_route[seq_second;declaration_tail;seq_second;seq_first]history_mark YaM Ygk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yjkf(start s:S):mapped start ->reached QG.entry_call start Ygk s ->exists b,reached QG.entry_call start YaM b/\reached YaM b Yja s.
Proof.
intros M At.
destruct(YeX _ _ _ _ _ _ history_site_route(proj1 M)At)as(b&B&Path).
destruct Path as(q&a& [= <-] &E1&q2&b0& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(Last:t=c).
{ change(child_run(Seq Ygk Yhd)c Ygk t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_&Eq)|(Bad&_)];[exact Eq|discriminate Bad]. }
subst t;exists b;split;[exact B|].
eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3].
Qed.
Lemma Yjkg(s:S)bo arr pl rows n bs c bo0 arr0 rows0 n0 bs0 c0:YbR s bo arr pl rows n bs c ->YbR s bo0 arr0 pl rows0 n0 bs0 c0 ->bo0=bo/\arr0=arr/\rows0=rows/\n0=n/\bs0=bs.
Proof.
intros A B;destruct(Yiqa s bo arr pl rows n bs c bo0 arr0 pl rows0 n0 bs0 c0 A B)as(E1&E2).
pose proof A as((_&_&_&_&_&R&N) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (O&_) &_) &_).
pose proof B as((_&_&_&_&_&R0&N0) & (idx0&h0&key0&log0&hdr0&tab0&_&_&_&_&_&_&_&_& (O0&_) &_) &_).
rewrite R in R0;injection R0 as ER;rewrite N in N0;injection N0 as EN;rewrite O in O0;injection O0 as EO.
repeat split;now symmetry.
Qed.
  End Qd3o.
Module Qd3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qaw Qai Qab QQ QG QN QT Qaf Qac QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import QZ Qcb.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38 Qlf.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai.
Import QZ QbY Qak Qac Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37 QqB.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY QZ9 Q47 QZ2 Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Q1L.
Import alist.
Import QdK Qe8 QNp QMn.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6 QqB.
Open Scope N_scope.
Import QuY QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QNp QdK QkP QSB QbL QMn QcIL Q5P QuY Qsj Qq2 Qe8 Qcb Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY Qak Qac QdO Qab QdK Qe8 Qlf QaQ QT QU Qcb QQ Qaf QJ QN QED Qat QiN QZ Qas QG QY QqB Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai Qak QdK QbY Qcb QZ Qh5.
Import QPz Qcb Qq2 QY9 QcqI.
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
Import Parameters.
Import QdO Qqh QJ Qaw Qai Qab QQ QG QN QT Qaf Qac QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import QZ Qcb.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38 Qlf.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai.
Import QZ QbY Qak Qac Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37 QqB.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY QZ9 Q47 QZ2 Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Q1L.
Import alist.
Import QdK Qe8 QNp QMn.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Q52 Q9D Qd2y QvG Qxs QBb QBc.
Import QkV Qd3n Qd3m Qd2p Qd2m Qd3o QDo QCD QcvZ Qhv Qsj QTi QHx QcJ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition Yjkh(start:S)(lower:N):=forall bo arr pl rows n bs c raw stable rcs first h t,YkN start bo pl bs c ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs c ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached QG.entry_call start Ygk h ->evaluate(Ygk,h)=(None,t) ->reached QG.entry_call start Yhd t ->lower<=clock t ->loop_state start bo arr pl rows n bs c raw stable rcs t.
  Definition Y43(start:S)(lower:N):=forall bo arr pl rows n bs c raw stable rcs en fin rv site ls mid val caller z u mark,YHx start bo arr pl rows n bs c ->reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stable rcs en ->Yjit en fin rv lower site ls mid val caller z u mark ->YOj en bo bs arr ->YjLn start en caller u bs pl rows n bo arr.
  Definition Yjki(start:S)(lower:N):=forall bo arr pl rows n bs c raw stable rcs en fin rv site ls mid val caller z u mark,YHx start bo arr pl rows n bs c ->reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stable rcs en ->Yjit en fin rv lower site ls mid val caller z u mark ->loop_writes start lower en caller bo arr pl rows n bs c raw stable rcs.
  Lemma Yjkj input ctxt s0 k lower first h t bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ymw start lower ->YkN start bo pl bs cell ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs cell ->reached QG.entry_call start Ygk h ->evaluate(Ygk,h)=(None,t) ->lower<=clock t ->count_state start t bo arr pl rows n bs cell.
Proof.
intros D start U P Systems Places Rb Cat Rh Run Tt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof Places as(b0&Rb0&Pl&Ws&Bs&Sw&Low&Sp&KeyLo&BoLo).
pose proof(YeT start b0 first(proj1 M)Rb0 Rb)as ->.
destruct(YSJ start h M Rh)as(b2&ret&B2&BeaconRun&Site&FrameH&Th&_).
pose proof(YeT start first b2(proj1 M)Rb B2)as<-.
destruct history_call_is_system as(args&Args).
pose proof(evaluate_clock _ _ _ _ Run)as Trun.
pose proof Run as Run1;rewrite Args in Run1.
destruct(Y1P h t args(proj1(path_mapped _ _ _ _ M Rh))Run1)as(ls&rv&fin&Done&Et&At&Entry).
assert(Tf:clock t=clock fin)by(rewrite Et;reflexivity).
pose proof(evaluate_clock _ _ _ _ Done)as Tb.
set(sys:=set_locals ls(dec_clock h))in*.
assert(Root:reached QG.entry_call start body sys).
{ eapply reached_trans;[exact Rh|rewrite Args;exact At]. }
assert(Site1:reached YaM first Yja h).
{ destruct(Yjkf start h M Rh)as(b3&B3&R3).
pose proof(YeT start first b3(proj1 M)Rb B3)as<-;exact R3. }
assert(Origin:QUh.history_cache_origin first h args)by(split;[exact Site1|split;[exact Args|exists ret;exact(conj BeaconRun(conj Th FrameH))]]).
destruct(YjAV input ctxt s0 k first h args sys lower D U P Rb Origin Entry Root ltac:(lia) (YTr sys fin rv(YN _ _(proj1 M)_ _ Root)Done))as(bo0&arr0&pl0&rows0&n0&bs0&c0&Pl0&Ws0&_&_&_&_&_&Sponge&Cat0& (St&Zero)).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(c0=cell)by(rewrite Ws in Ws0;injection Ws0 as E;exact(eq_sym E));subst c0.
destruct(Yjkg first bo arr pl rows n bs cell bo0 arr0 rows0 n0 bs0 cell Cat Cat0)as(-> & -> & -> & -> & ->).
destruct(Systems bo arr pl rows n bs cell sys fin rv Places Root Done ltac:(lia)St)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj9M input ctxt s0 k first sys fin rv lower bs pl rows n bo arr cell D U P Rb Pl Root Done ltac:(lia)Sponge Low KeyLo Early Join Mark Link(proj1(proj1 St))Refresh Passed(proj2(proj2 St)))as(Smid&Zmid).
assert(Mm:mapped fin)by exact(YI _ _ _ _ Done(path_mapped _ _ _ _ M Root)).
rewrite Et;split;[exact(request_state_frame start fin(set_locals(locals h)fin)bo arr pl rows n bs cell KeyLo Mm eq_refl Smid)|exact(eq_trans Zmid Zero)].
Qed.
  Theorem Yjkk input ctxt s0 k high first en bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yhq start(high+1) ->Yfe start(high+1) ->Yjkh start(high+1) ->Y43 start(high+1) ->Yjki start(high+1) ->YkN start bo pl bs c ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs c ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached QG.entry_call start Yae en ->high+1<=clock en ->count_state start en bo arr pl rows n bs c/\loop_state start bo arr pl rows n bs c raw stable rcs en.
Proof.
intros D start U P Seeds Prior Txs Leave Scans Writes Places Rb Cat Praw Pstable Prcs Ren Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(Yvd input ctxt s0 k high D U P Seeds)as Systems.
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YHx start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
refine(Yjke start bo arr pl rows n bs c raw stable rcs BoLo KeyLo(high+1)M Base U1 P1 first en Rb _ _ Ren Time).
- intros h t Rh Run Rt Tt;split.
+exact(Yjkj input ctxt s0 k(high+1)first h t bo arr pl rows n bs c D U1 P1 Systems Places Rb Cat Rh Run Tt).
+exact(Leave bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt).
- intros u v rv Ru Run Tv(Cu&Lu).
pose proof(Txs bo arr pl rows n bs c u v rv Tplaces Ru Run Tv Cu)as Cv;split;[exact Cv|].
destruct(Yjiu start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&last&Path&ToAfter&After&Same).
refine(YjkW input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark last D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu Lu Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu Lu Path).
Qed.
End Qd3p.
Module Qd3q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QQ QG QN QT Qaz QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import QZ Qcb.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Q1L.
Import alist.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QSB QcIL Q5P QuY Qsj Qq2 Qcb QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz.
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
Import QG QQ.
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY QdO Qab QaQ QT Qcb QQ QJ QN QED Qat QiN QZ Qas QG Qa9 QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QQ QbY Qcb QZ Qh5.
Import QPz Qcb Qq2 QY9 QcqI.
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
Import Parameters.
Import QdO Qqh QJ Qab QQ QG QN QT Qaz QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import QZ Qcb.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Q1L.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Q52 Q9D Qd2y QvG Qxs QBb QBc.
Import QkV Qd3n Qd3m Qd2p Qd2m Qd3o QDo QCD QcvZ Qhv Qsj QTi QHx QcJ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qd3p.
    Definition Yjkl(start:S)(lower:N):=forall bo arr pl rows n bs c raw stable rcs first sys fin rv,YkN start bo pl bs c ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs c ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached YaM first body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start sys bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stable rcs sys ->loop_state start bo arr pl rows n bs c raw stable rcs fin.
  Lemma Yjkm start bo arr pl rows n bs c raw stable rcs s t:w2n bs+80<=w2n bo ->w2n bs+80<=w2n(YE bs) ->mapped s ->Yj t=Yj s ->count_state start s bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stable rcs s ->loop_state start bo arr pl rows n bs c raw stable rcs t.
Proof. intros A B M E C L;exact(proj2(Yjka start bo arr pl rows n bs c raw stable rcs A B s t M E(conj C L))). Qed.
End Qd3q.
Module Qd3r.
Import QJ9 QtP QlC QB0 QcP Qzj Qau.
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
Import QBZ.
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QVt QWD Q7m.
Import QB0 Q9B.
Import QcP.
Import Qa9.
Import Qtx QH0 QaR QaD QcD Qzj Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QPv QBj QGa QQj Qu9 QKQ QBs QCc Qn9 Qlq QN Qau QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 Qag Qaf QY Qah QQ QaT QDm QeF QTJ Q2B Q2O Qti QdO QXk Q0C QciA QtP QM1 Qcj6 QlC Qwm Qat Qcng Qad Qac Qo3 Qe5 Qcnr Qcno QTs Qq5 Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N Qht QKs Qla QlT Q4x.
Import QB0 Q9B.
Import QcP Q0C Qa9.
Import Qtx QH0 QaR QaD QcD Qzj Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QPv QBj QGa QQj Qu9 QKQ QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 Qti Qe5 Qbb QUd QtP QhN Qq5.
Import QB0 Q9B.
Import QcP Q0C Qa9.
Import Qtx QH0 QaR QaD QcD Qzj Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa QQj Qu9 QKQ QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qwv Qcnv Qcnw.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Import QES.
Import QSw Qcb Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT Qbk Qac QA2 QR3 Qtx QH0 QfA Q7a Qe5 QQ QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QlC QB0 QcP Qzj Qau.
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
Import Qag Qaf QY QH0 QBZ.
Import QUQ QWk.
Import QmO QdO QEc QtP QcP.
Import Qb9 Qc1 QbR QpH Qd3 QQj Qu9 QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD Qn9 QlO QVm QUK QBs QqH Qlq QAW Qb5 Qzj QdB QV2 Qa9 QJ9 Qla QKs QTs QB0 QlC QaD Qev Qas QVt QeN QT Qb3 Qan QH9 Qht QzC Qba Qai QJ Qab QGa QaR QN Qau QG Qaz QfA QdZ Qat QaT QU Qae QWD.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QJ9 QlC QB0 Qau QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QPv QBj QGa QQj Qu9 QKQ QBs QCc Qn9 Qlq QN Qat QG Qaz QAW QuJ Qcv QbU Qae QdB QdZ QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QWD Qsj Qhv Qe5 QqH Qag Qaf QY Qcox Qab QaR Qae Qb5 Qlq Qwv QeF QH1 QVg QEL Qat Qad Qd3J Q52 Q9D QCD.
Import QG2 QHj Qyp QaX.
  Import Qd3P Qd2n QBb Qxs Qcb.
  Import Qd3Q Qd30 QY9 Qd2v Qd3N Qd3O Qco1.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem Yjkn(V:word 64->N->Prop)input ctxt s0 fuel sys out en mark bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Yec en ->Ya en(strlit "out")packet ->evaluate(YaY,en)=(None,mark) ->YdM start sys bs arr ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->let Q:=Yn1 z0 h0 bs prior in Yh7 z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,YxA bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->YtT z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycf Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\Ydp en dir(Yij c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final/\Ye3 b bs arr/\Yb7 b tx/\ YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev(fun c l=>Q c l \/V c l)) -> (forall b q c len,Yj b=Yj en ->target_clear sys bs tx arr q ->YV q c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) -> (forall c l,V c l ->24<=l/\w2n arr+128<=w2n c/\YU c l buf 64/\w2n c+l<=w2n tx) -> (forall c l,V c l ->Ydp en dir(Yij c l)) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall p k,YV ix p k ->forall c l,V c l ->YU c l p k) -> (forall p k,YV prev p k ->forall c l,V c l ->YU c l p k) -> (forall p k,Q p k ->forall c l,V c l ->YU c l p k) -> (forall b c l,Yj b=Yj en ->V c l ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=l))) -> (forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory en a) /\ exists h,Yn mark h/\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs mark ->be t=be mark ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals mark)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals mark)(Yag flag)) ->FLOOKUP(globals t)Ybm=FLOOKUP(globals mark)Ybm -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory mark a) ->YjjG V t bs arr/\Ycf V en t/\ (forall top bo0 cat,Yn t top ->YbR t bo0 arr pl rows n bs cat ->(forall c k,V c k ->w2n bo0+88<=w2n c) ->YFj t top bs bo0 arr cat V) /\ (forall top,Yn t top ->YSA t top arr V).
Proof.
intros owns D start Base Root To Seen Output Inc Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key Time InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0 Vband Vreads Vindex Vcache Vold Vtabs.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys YaY en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(YXM en mark(YN _ _ Code _ _ Seen)Inc)as(b&final&s&z&ret&Build&Run&Frame&Site&Fe&Done&Exit&Clock).
destruct(Builder b final Build Frame Run)as(Cut&Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YNr z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l)).
{ intros c l J;exact(YWH en b dir(Yij c l)Frame(proj1(proj2(QSeg c l J)))). }
set(R0:=fun c l=>Q c l \/V c l)in*.
assert(Span:forall c l,Q c l ->w2n buf+64<=w2n c/\24<=l/\w2n c+l<=w2n tx).
{ intros c l J;destruct(QClear c l J)as(Lo&q&Cl&Seg);destruct(proj1 Cl c l Seg)as(_&Wd&Ed);exact(conj Lo(conj Wd Ed)). }
assert(Each:forall c l,R0 c l ->24<=l/\YLK arr buf tx packet msg c l).
{ intros c l[J|J].
- destruct(Span c l J)as(S1&S2&S3);split;[exact S2|apply YjjA;[lia|exact S1|exact S3]].
- destruct(Vband c l J)as(S1&S2&S3&S4);split;[exact S1|exact(conj S2(conj S3(or_introl S4)))]. }
assert(ReadsR:forall c l,R0 c l ->Ydp b dir(Yij c l)).
{ intros c l[J|J];[exact(ReadsB c l J)|exact(YWH en b dir(Yij c l)Frame(Vreads c l J))]. }
assert(ReadsAll:Ydp b dir(Ymo R0)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones R0 Cat ReadsR). }
assert(EndR:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,R0 p0 k0 ->YU p0 k0 c k)).
{ intros h ix Ptr Nm Rd c k Piece p0 k0[J|J];[exact(proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece)|exact(Vindex h ix Ptr Nm Rd c k Piece p0 k0 J)]. }
assert(CarryR:forall c len,R0 c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c l J;refine(YUJ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs _(ReadsR c l J)).
destruct J as[J|J];[destruct(QClear c l J)as(_&q&Cl&Seg);exact(Owned0 b q c l Frame Cl Seg)|exact(Vtabs b c l Frame J)]. }
assert(ItemR:Yau R0 item).
{ intros p k z1 l J Z;destruct(proj2(Each p k J))as(Lo&_&_).
assert(Hb:24<=k/\w2n p+k<=w2n tx)by(destruct J as[J|J];[destruct(Span p k J)as(_&S2&S3)|destruct(Vband p k J)as(S2&_&_&S3)];exact(conj S2 S3)).
refine(Move v prev ws item OldCache LiveEntry p k ltac:(lia)ltac:(lia) (proj2 Hb)_ z1 l Z).
intros x m X0;destruct J as[J|J];[|exact(Vcache x m X0 p k J)].
destruct(QClear p k J)as(_&q&Cl&Seg);destruct(proj1(proj2(proj2 Cl)))as(w&old0&Live0&Gap).
destruct(live_cache_unique sys v prev w old0 OldCache Live0)as(_& ->).
destruct(Gap x m p k X0 Seg);[now right|now left]. }
assert(SeedR:exists seed,YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\ forall p k,seed p k ->YdL(Ydx arr)item p k \/forall c len,R0 c len ->YU c len p k).
{ assert(Free:YjjW(fun _ _=>False)(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first).
{ destruct Iterator as(x1&x2&x3&x4&x5&x6&x7&Rest);exists x1,x2,x3,x4,x5,x6,x7;split;[intros p k[]|exact Rest]. }
destruct(YjjY _ item _ tailfin en bs pl rows n bo arr tx log buf msg fence first Free)as(seed&Seed&Gap).
exists seed;split;[exact Seed|];intros p k J;destruct(Gap p k J)as[H1|(Lo1&_)];[now left|right].
intros c len J1;assert(E1:w2n c+len<=w2n tx)by(destruct J1 as[J1|J1];[exact(proj2(proj2(Span c len J1)))|exact(proj2(proj2(proj2(Vband c len J1))))]).
unfold YU;lia. }
pose proof(Yjk2 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))item R0(proj1(Yjk4 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX R0 D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words Each ItemR SeedR ReadsAll EndR CarryR)))as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yej z0 en b bs tx Frame(Ych z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycf Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
assert(LowWords:forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory en a).
{ assert(Scan:YiyU b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))Q)by(refine(YjkB b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws _ Q R0 ltac:(lia)_ Finished);intros c l J;exact(conj(or_introl J)(proj1(QSeg c l J)))).
destruct(Yj0J start b final s z z0 ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Scan Fe Rs Top Low88 H0 Inners(eq_trans(YbH _ _ _ _ SysS)Dom0)(eq_trans(QUd.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))Done)as(_&GapKeep&_).
pose proof Scan as(mid&last&rv&hp9&outer&sources&_&_&_&_&_&_&_&ExitL&_&_&_&_&KeptL).
pose proof KeptL as(((X&_&_&_&_&_&_&_&_& (_&_&CarryL&_) &_) &_) &_).
pose proof(w2n_lt arr).
intros a A1 A2;transitivity(memory z a);[exact(f_equal(fun u=>memory u a)Exit)|].
rewrite(GapKeep _ _ a(conj eq_refl eq_refl));[|unfold YD,Yds;lia].
transitivity(memory last a);[exact(f_equal(fun u=>memory u a)(eq_trans Fe ExitL))|].
rewrite(CarryL a);[exact(f_equal(fun u=>memory u a)Frame)|unfold YD;lia|lia|exact A1]. }
destruct(YjkA V R0 start b final s z z0 ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbH _ _ _ _ SysS)Dom0)(eq_trans(QUd.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J)) (fun c l J=>or_introl J)(fun c k J=>or_intror J)(fun c k J=>proj1(proj2(Vband c k J))) (fun c l J p k Vp=>Vold c l J p k Vp)Done)as(item1&h&_&Hz&Refresh).
destruct merge_keeps_names as(Cws&Cba&Cbk&Cix).
pose proof(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cws _ _ Done)as Kws.
pose proof(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cba _ _ Done)as Kba.
pose proof(Yao _ _(proj1 builder_key_checks)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cbk _ _ Done)as Kbk.
assert(Kix:forall flag,FLOOKUP(globals z)(Yag flag)=FLOOKUP(globals s)(Yag flag)).
{ intros flag;exact(Yao _ _(index_names_closed flag)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms) (Cix flag)_ _ Done). }
cbn[snd]in Kws,Kba,Kbk.
assert(Gz:globals mark=globals z)by exact(f_equal(@globals 64 HostMemory.HostMemory)Exit).
assert(Gs:globals s=globals final)by exact(f_equal(@globals 64 HostMemory.HostMemory)Fe).
assert(BufF:FLOOKUP(globals final)Ybm=Some(ValWord buf)).
{ rewrite(Yao _ _(proj1 builder_key_checks)(Ybb,b)(proj1(path_mapped _ _ _ _ M0 Rb0))builder_keeps_buffer _ _ Run);cbn[snd];now rewrite G. }
split;[exact LowWords|].
exists h;split;[change(Yn(Yj mark)h);rewrite Exit;exact Hz|].
intros t Heap DomT ByteT WsT BalT IdxT KeyT Mark.
enough(Done1:YjjG V t bs arr/\Ycf V b t/\ (forall top bo0 cat,Yn t top ->YbR t bo0 arr pl rows n bs cat ->(forall c k,V c k ->w2n bo0+88<=w2n c) ->YFj t top bs bo0 arr cat V) /\(forall top,Yn t top ->YSA t top arr V)).
{ destruct Done1 as(M1&M2&M3);refine(conj M1(conj _ M3)).
intros c k a J Cw;rewrite(M2 c k a J Cw);exact(f_equal(fun u=>memory u a)Frame). }
apply(Refresh t Heap).
- exact(eq_trans DomT(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)).
- exact(eq_trans ByteT(f_equal(@be 64 HostMemory.HostMemory)Exit)).
- now rewrite WsT,Gz,Kws,Gs.
- now rewrite BalT,Gz,Kba,Gs.
- intros flag;now rewrite IdxT,Gz,Kix,Gs.
- now rewrite KeyT,Gz,Kbk,Gs.
- intros a Cap Ne;exact(eq_trans(Mark a Cap Ne)(f_equal(fun u=>memory u a)Exit)).
Qed.
End Qd3r.
Module Qd3s.
Import QaR Qae Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 QH0 Q7a QGg QGs Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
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
Import QaD Qas QeN QT Qb3 QJ Qab QpH Qd3 QqH QPv QBj QQj Qu9 QBs QN Qat QAW Qyq Qae QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO QEc QUQ QTs QWk QaT QWD QVg QH1 Qsj QqH QtW QaR QEL QTJ Q5S QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QcM Qc2 QbO Qu9 QhJ QaD Qcox QaR Qyq Qd2n.
  Import QJ9 QtP Qau.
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
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QWD Q7m.
Import Qa9.
Import QH0 QaR QaD Qas QeN QT Qb3 QJ Qab QpH Qd3 QqH QPv QBj QQj Qu9 QBs QN Qau QAW Qyq Qae Q69 QaT QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 Qat Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QKs QlT Q4x.
Import Q0C Qa9.
Import QH0 QaR QaD Qas QeN QT Qb3 QJ Qab QpH Qd3 QqH QPv QBj QQj Qu9 QBs QN Qau Qat QAW Qyq Qae Q69 QaT QM1 Qti QtP Qq5.
Import Q0C Qa9.
Import QH0 QaR QaD Qas QeN QT Qb3 QJ Qab QpH Qd3 QqH QBj QQj Qu9 QBs QN Qau Qat QAW Qyq Qae Q69 QaT QM1 QtP QPv QUQ QKs QTs Qcnv Qcnw.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Import Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 QH0 Q7a QGg QGs Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qau.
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
Import QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import QpH Qd3 QQj Qu9 QWc QPv QmH QBj QlO QVm QUK QBs QqH QAW QV2 Qyq Qa9 QJ9 QKs QTs QaD Qas QeN QT Qb3 QJ Qab QaR QN Qau Qat QaT Qae QWD.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Import QJ9 Qau QaD Qas QeN QT Qb3 QJ Qab QpH Qd3 QqH QPv QBj QQj Qu9 QBs QN Qat QAW Qyq Qae QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO.
Import QEc QUQ QTs QWk QaT QWD Qsj QqH QtW Qcox Qab QaR Qae QH1 QVg QEL Qat Qd3J Q52 Q9D QCD.
Import QG2 QHj QaX.
  Import Qd3P Qd2n QBb Qxs.
  Import Qd3Q QY9 Qd3N Qd3O Qco1.
Import Q8z Qd3r.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section Shift.
Context(bs pl rows n bo bx arr tx log buf msg fence first:word 64).
Hypothesis Above:w2n bo<=w2n bx.
Hypothesis Below:w2n bx+88<=w2n arr.
Lemma Yjko(en:S):Y7 en bs tx msg fence first(low_region bo arr) ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yj1 en bs pl rows n bx arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros LowE(ws&item&Gaps&Placed&Live&Rt);exists ws,item;refine(conj Gaps(conj Placed(conj Live _))).
refine(YjjS bs bo bx arr tx msg fence first Above Below en _ _ LowE Rt _).
intros c l[J|J];[destruct(YjjQ bs pl rows n bo bx arr tx log buf fence first c l J)as[K|K];[left;now left|now right]|left;now right].
Qed.
Lemma Yjkp(packet stop c:word 64)l:Yai(YS bs pl rows n bx arr tx log(BuilderKeyBuffer buf)fence first)packet stop c l ->Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop c l \/(c=bx/\l=72).
Proof. intros[J|J];[destruct(YjjQ bs pl rows n bo bx arr tx log buf fence first c l J)as[K|K];[left;now left|now right]|left;now right]. Qed.
Lemma Yjkq(t before:S)packet stop:Y7 t bs tx msg fence first(low_region bo arr) ->Ylu t before bs pl rows n bo arr tx log buf msg fence first packet stop ->Ylu t before bs pl rows n bx arr tx log buf msg fence first packet stop.
Proof.
intros LowT(Rt&Rest);refine(conj _ Rest).
exact(YjjS bs bo bx arr tx msg fence first Above Below t _ _ LowT Rt(Yjkp packet stop)).
Qed.
Lemma Yjkr(low:N)(t before:S):w2n arr+128<=low ->Y7 t bs tx msg fence first(low_region bo arr) ->YpN low t before bs pl rows n bo arr tx log buf msg fence first ->YpN low t before bs pl rows n bx arr tx log buf msg fence first.
Proof.
intros Room LowT(h&outer&src&hp&old&fresh&warm&Ptr&Dir&Ready&Clear&Pos&Sep&Lay&Each).
destruct Lay as(Pt&Al&Lim&O1&O2&O3&O4&O5&Nb&Nt&Bo&Bf&Bw& (G&Peers) &Nd&Span).
destruct(YjjR bs bo bx arr tx msg fence first Above Below t LowT)as(h1&os&fs&ws&H&_&_&_&_&_&_&_&_&_&O&R&W& (G2&_) &_&Fit).
assert(Eo:old=os).
{ refine(YtW t hp h1 bs _ old os Bo O _ _);intros q I.
- exact(proj1(G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:fresh=fs).
{ refine(YtW t hp h1 tx _ fresh fs Bf R _ _);intros q I.
- exact(proj1(G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ew:warm=ws).
{ refine(YtW t hp h1 msg _ warm ws Bw W _ _);intros q I.
- exact(proj1(G q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(G2 q(in_or_app _ _ _(or_intror I)))). }
subst os fs ws.
assert(h1=hp)by(unfold Yn in H,Pt;rewrite H in Pt;now injection Pt);subst h1.
exists h,outer,src,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Ready(conj Clear(conj Pos(conj Sep(conj _ _))))))).
- refine(conj Pt(conj Al(conj Lim(conj O1(conj O2(conj O3(conj O4(conj O5(conj Nb(conj Nt(conj Bo(conj Bf(conj Bw(conj(conj _ Peers)(conj Nd _))))))))))))))).
+intros q I;destruct(G q I)as(Rd&Gap);split;[exact Rd|].
intros b len c k J Seg;destruct(YjjQ bs pl rows n bo bx arr tx log buf fence first b len J)as[J0|J0];[exact(Gap b len c k J0 Seg)|].
exact(proj2(G2 q I)b len c k J0 Seg).
+intros b len J;destruct(YjjQ bs pl rows n bo bx arr tx log buf fence first b len J)as[J0|J0];[exact(Span b len J0)|exact(Fit b len J0)].
- intros row I Wd;destruct(Each row I Wd)as(Lo&Gap);split;[exact Lo|].
intros b len c k[J|J]Seg;[|exact(Gap b len c k(or_intror J)Seg)].
destruct(YjjQ bs pl rows n bo bx arr tx log buf fence first b len J)as[J0|(-> & ->)];[exact(Gap b len c k(or_introl J0)Seg)|].
pose proof(Ymk t h row c k(proj1(Ready row I Wd))Seg);unfold YU;lia.
Qed.
Lemma Yjks(sys b:S)cell dir floor packet stop prev Q:Y7 b bs tx msg fence first(low_region bo arr) ->YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q ->YRH sys b bs pl rows n bx arr tx log buf cell dir floor packet stop msg fence first prev Q.
Proof.
intros LowB(initialX&A&Warm&Pair&Orig&Index&Work&Input).
exists initialX;refine(conj A(conj Warm(conj Pair(conj Orig(conj Index(conj _ _)))))).
- destruct Work as(A1&A2&A3&A4&A5).
exact(conj A1(conj A2(conj A3(conj A4(YjjU bs tx msg fence first b _ _ initialX(proj1 Input)A5))))).
- destruct Input as(Rt&hp&parts&records&zones&old&fresh&ix&Ptr&Cat&Bo&Bf&Grp&Rest).
split;[exact(YjjS bs bo bx arr tx msg fence first Above Below b _ _ LowB Rt(Yjkp packet stop))|].
exists hp,parts,records,zones,old,fresh,ix.
refine(conj Ptr(conj Cat(conj Bo(conj Bf(conj _ Rest))))).
refine(YjjT bs bo bx arr tx msg fence first Above Below b hp old fresh _ _ LowB Ptr Bo Bf Grp _).
intros c l[J|J];[|left;now right].
unfold YbE,journal_output_regions,YLt,YdP in*;tauto.
Qed.
End Shift.
End Qd3s.
Module Qd3t.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T Qla QlT QdB Qazg QaT QciE QaP Q5S QaR QgQ Qek Qjx Qbp QtP QlC Qat QciI QciJ Qcfd Qcfc QcfT Qac QcP QBs QZ QeN Qti Qc9j Q2N.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb8 Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qba Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa Q9P QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA Qcv QcI4 QbU Qae Qcnv QY9 Q7r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QcjD QIe QTJ Q3k QpH.
Import QcjL QcjR QcjS Qcj.
Import QcjW QcjM QcjP QcjJ Q9P QBj Qae Qcjd Qcjc QR3 Qyp Qe5 Qgo QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta QhN Qctb QaX Qb9 Qb8 Qbw Qb6T QnJ QkS Qcja Qctc.
  Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T Qla QlT QdB Qazg QaT QciE QaP Q5S QaR QgQ Qek Qjx Qbp QtP QlC Qat QciI QciJ Qcfd Qcfc QcfT Qac QcP QBs QZ QeN Qti Qc9j Q2N.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb8 Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qba Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa Q9P QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA Qcv QcI4 QbU Qae Qcnv QY9 Q7r QciH QeK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcjD QIe QTJ Q3k QpH.
Import QcjL QcjR QcjS Qc9j Qcj.
Import QcjW QcjM QcjP QcjJ QtP Q9P Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qe5 QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta QhN Qctb QaX Qb9 Qb8 Qbw Qb6T QnJ QkS Qcja Qctc Qctd Qco1 QKn Qgo Q1J QfA Qawi Qawe QY.
Open Scope N_scope.
  Import Qd3j Q5S Qd3k QaR Qae Qat Qb5 QkS QQk Qcsz Q7S QcsI QdB QaT Qan QcsE QcsH QSw Qcb QaI Qcn3 Q8k QIe Qcn2 Qla Qcn4 QmO QlT Qac QA2 QR3 Qaa QfA QSq Q7a Qe5 QQ QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QcP QtP QVQ QJ9 QlC QZ Qau.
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
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qgo QzC Qba QnJ Qc1 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG Qaz QAW Qcv QbU Qae QdB QG2 QHj Qyp QaX Qb6T.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QcC QKs QBZ QdO QEc QUQ QTs QWk QeK QVt QaT QWD QVg QH1 Qsj Qhv Qe5 QqH Qaf QY QaR QEL QTJ Q5S Q9P QkM QlC QA2 QtP Qq5 Q4l Qgo Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QaD Qb5 Qcox QaR QhN Qd2n.
  Import QJ9 QtP QlC QcP QZ Qaa Qau.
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
Import QBZ.
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QcC QJ9.
Import QVt QWD QeK Q7m.
Import Q9B.
Import QcP Qaa.
Import Qa9.
Import QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qgo QzC Qba QnJ Qc1 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qau QG Qaz QAW QfA Qcv QbU Qae QdB Q69 Qaf QY Qah QQ QZ QaT QDm QeF QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 QIe QlC Qat Qcng Qad Qac Qe5 Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QKs Qla QlT Q4x.
Import Q9B.
Import QcP Qaa Q0C Qa9.
Import QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qgo QzC Qba QnJ Qc1 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qau Qat QG Qaz QAW QfA Qcv QbU Qae QdB Q69 Qaf QY Qah QQ QZ QlC QaT QDm QeF QM1 Qti Qe5 QtP QhN Qq5.
Import Q9B.
Import QcP Qaa Q0C Qa9.
Import QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qgo QzC Qba QnJ Qc1 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qau Qat QG Qaz QAW QfA Qcv QbU Qae QdB Q69 Qaf QY Qah QQ QZ QlC QaT QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qcnv Qcnw.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Import QSw Qcb QaI Qcn3 Q8k QIe Qcn2 Qla Qcn4 QmO QlT Qac QA2 QR3 QfA QSq Q7a Qe5 QQ QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QlC QcP QZ Qaa Qau.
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
Import Qaf QY QBZ.
Import QUQ QWk.
Import QmO QdO QEc QtP QcP.
Import Qaa Qb9 Qc1 QpH QQj Qcv QbU QWc QPv QmH QBj QcD QlO QVm QUK QBs QqH QAW Qb5 QdB QV2 Qa9 QcC QJ9 Qla QKs QTs QlC QaD Qev Qas QVt QeN QT Qb3 Qan QH9 Qgo QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QfA Qat QZ QaT QU Qae QWD QeK QSq.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Import QJ9 QlC QZ Qau QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qgo QzC Qba QnJ Qc1 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG Qaz QAW Qcv QbU Qae QdB QG2 QHj Qyp QaX Qb6T.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QcC QKs QBZ QdO.
Import QEc QUQ QTs QWk QeK QVt QaT QWD Qsj Qhv Qe5 QqH Qaf QY Qcox Qab QaR Qae Qb5 QkS QeF QH1 QVg QEL Qat Qad Qd3J Q9D QCD.
Import QG2 QHj Qyp QaX Qb6T.
  Import Qd3P Qd2n QBb Qxs Qcb.
  Import Qd3Q QY9 Qd3N Qd3O Qco1.
Import Qd3s Q8z Qd3r Q52.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem Yjkt(W0:word 64->N->Prop)input ctxt s0 k beacon sys fin high bs pl rows n bo(bx:word 64)arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) ->YjjG W0 sys bs arr ->let V:=fun b len=>W0 b len \/low_region bo arr b len in(forall tx,Yn sys tx ->Qd3V.target_clear sys bs tx arr V) -> (forall b len,W0 b len ->w2n arr+128<=w2n b/\forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->YU b len key 64) ->w2n bo<=w2n bx ->w2n bx+88<=w2n arr ->exists before mark packet h,reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark) /\Yn mark h/\ (forall hp,Yn sys hp ->w2n hp<=w2n packet) /\Ycf V sys before/\ (forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bx ->memory mark a=memory before a) /\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs mark ->be t=be mark ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals mark)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals mark)(Yag flag)) ->FLOOKUP(globals t)Ybm=FLOOKUP(globals mark)Ybm -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory mark a) ->YjjG W0 t bs arr/\Ycf W0 before t/\ (forall top bo0 cat,Yn t top ->YbR t bo0 arr pl rows n bs cat ->(forall c k,W0 c k ->w2n bo0+88<=w2n c) ->YFj t top bs bo0 arr cat W0) /\ (forall top,Yn t top ->YSA t top arr W0).
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder ClearArch V ClearV Wband AB BB.
assert(AboveV:forall b len,V b len ->w2n bo<=w2n b).
{ intros b len[J|(-> &_)];[pose proof(proj1(Wband b len J));lia|lia]. }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yis9 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(YisB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
destruct(Qd3h.later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(_&AreaRows).
pose proof(proj2(AreaRows tx HP)V(ClearV tx HP))as PreArea.
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geometry0.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct ClearArch as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearR&PiecesW&RegW).
assert(ClearA:forall top,Yn sys top ->Y2U sys bs top arr(Ynj last hp0 oldDir registry regions oldX)).
{ intros top H;pose proof Saved as(w&p&m&_&Ac&_);exact(YiwW _ _ _ _ _ _ _ _ _ _ _ Ac(ClearR top H)). }
assert(Registry:YHe sys bs arr(YxA bs itemA)(Yixe sys arr bufA(Ynj last hp0 oldDir registry regions oldX))).
{ refine(Yixi sys bs arr _ _ _ _(fun _ _ J=>J)_ RegW).
intros q((A&B&C) &_);exact(conj A(conj(fun p k c l J Seg=>B p k c l(or_introl J)Seg)C)). }
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtX sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhbE sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(wider:=fun b len=>owns b len \/V b len).
set(protected:=Yyo sys bs tx arr wider).
pose proof(YSe sys head bs tx arr msg fence first wider ltac:(lia)SeedRows Caller WarmHead(reserve_clear_area sys head bs tx arr msg fence first owns V(ClearV tx HP)ltac:(lia)SeedRows Caller WarmHead Tables))as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl(or_introl O))InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjkS input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor V D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds PLName Digit Nib Sponge Low(fun b len R=>or_introl(or_introl(Sub b len R)))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl(or_introl Own))Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun b len I=>conj(or_introl(or_intror I))(conj(AboveV b len I)(proj2(proj1(ClearV tx HP)b len I))))ltac:(intros vv it Lv b len c q I Seg;pose proof(ClearV tx HP)as(_&_& (w1&p1&L1&Ap1) &_);destruct(live_cache_unique sys vv it w1 p1 Lv L1)as(_& ->);exact(Ap1 c q b len Seg I)) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl(or_introl R)))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl(or_introl R))) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl(or_introl R))))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound&LinkBefore&EarlyX).
pose proof Group as(_&_&_&_&_&_&_&_&TxLow&FenceLow&_).
set(protected0:=Yyo sys bs tx arr owns).
assert(HeapX:YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first protected0 reservation bytes).
{ split;[|exact(proj2(proj1(proj1 LiveX)))].
refine(YeA x bs tx msg fence first _ _(proj1(proj1(proj1 LiveX)))_).
intros p k0[J|J];[left;left;exact J|right;exact J]. }
assert(Held:forall b c len,Yj b=Yj before ->V c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))).
{ intros b c len Eq Seg;pose proof Source as(_&Db&Bb&WriteB&KeysB).
refine(YirV x tailfin before b bs pl rows n bo arr tx log buf msg fence first reservation stop V c len _ PassX Db Bb WriteB KeysB Eq Room Size Seg).
refine(YeA x bs tx msg fence first _ _(proj1(proj1(proj1 LiveX)))_).
intros p k0 R0;left;exact R0. }
assert(LowX:V bo(Yds bo arr))by exact(or_intror(conj eq_refl eq_refl)).
assert(LowAt:forall b,Yj b=Yj before ->Y7 b bs tx msg fence first(low_region bo arr)).
{ intros b Eq;exact(YeA b bs tx msg fence first _ _(Held b bo _ Eq LowX)(fun p k0 J=>or_intror J)). }
assert(LowTail:Y7 tailfin bs tx msg fence first(low_region bo arr)).
{ refine(YeA tailfin bs tx msg fence first _ _(PassX _(proj1(proj1(proj1 LiveX))))_).
intros p k0 J;left;right;right;exact J. }
assert(Kept0:Ycf V sys before).
{ intros c len a Seg Inside.
destruct(proj1(ClearV tx HP)c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(EarlyX c len a Seg Inside)(eq_trans(HeadKeep c len a ltac:(lia)SizeC EndC Inside)(PreArea c len a Seg Inside))))).
pose proof Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirZ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YvY sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached YaY before Ybb b ->Yj b=Yj before ->YinQ sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\ forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,Ynj last hp0 oldDir registry regions oldX c0 l0 ->YU p0 k0 c0 l0) ->YRH sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(Yizo sys before b last prior Yec bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia) (YN _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjMN sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0 oldDir prev oldPacket registry regions records zones oldX HeapX PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear(YjMO sys before b Yec bs pl rows n bo arr tx v prev dSys(YN _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)ltac:(change(YbF(Yj b)msg);now rewrite Frame) (proj2(YgR before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns Frame(conj(proj1(Yith sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation stop(Ynj last hp0 oldDir registry regions oldX)HeapX PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))PacketBefore))))as remaining.
pose proof(Yiti sys x tailfin before b Yec Yce bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YA6(Ynj last hp0 oldDir registry regions oldX))protected0 HP(YN _ _(proj1 Map)_ _ Root)Seen(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head(Yck head x PrefixX))))Frame ThroughWords ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);intros c len Piece d k0 Part;exact(proj2(proj2(proj2(YTw oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))c len(Cov c len Piece)))ltac:(lia)ltac:(lia)Size HeapX OldSegment Source(Yej sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))ltac:(refine(Yic tailfin b tx TxFields _);intros spec In;pose proof(YMI spec In)as Small;change(Yl(Yj b)tx(record_offset spec)=Yl tailfin tx(record_offset spec));rewrite Frame;unfold Yl;refine(proj2(proj2 Published)tx 72 _ _ _); [left;lia|unfold YD;rewrite Yq by(pose proof(w2n_lt stop);lia);lia])AtArea ltac:(intros ix KeyI ReadyI;pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);exact(Yj7r last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))Limits Room remaining)as obligations.
exact(YitM sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YA6(Ynj last hp0 oldDir registry regions oldX))registry regions(Yj7p last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
clear Registry;rename RegW into Registry.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&EachW).
pose proof(fun q I W R0 T=>match proj1(EachW q I W R0 T)with conj A0(conj B0 C0)=>conj A0(conj(fun p k c l J Seg=>B0 p k c l(or_introl J)Seg)C0)end)as Each.
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YTu z0 sys bs tx h0 previous RowsZ ReadyZ Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yh guestFn_process_unchecked_system_transaction)sys YaY before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
set(regionX:=Yai(YS bs pl rows n bx arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(WordsX:forall a,Yf6 pl bx a ->Yew regionX lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bx+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bx arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rg&Wd).
assert(Cover:exists p len,regionX p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rg|exact Wd]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct(Yjkn W0 input ctxt s0 k sys out before mark bs pl rows n bx arr tx log buf cell dir floor reservation stop msg fence first lower nib tailfin prev v z0 h0 previous peers oldOwn oldTx D Base Out To Seen Output Inc Cache KeyDir DirBuf Ord ltac:(lia)PL ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)KB Nibble L ltac:(lia)ltac:(lia)ltac:(lia)BufEnd Align U P BB BufStart CatalogFloor ltac:(lia)ltac:(lia)Size(Yjko bs pl rows n bo bx arr tx log buf msg fence first AB BB before(LowAt before eq_refl)Entry)Bands Layout(Yjkq bs pl rows n bo bx arr tx log buf msg fence first AB BB tailfin before reservation stop LowTail Source)Limits Published(Yjkr bs pl rows n bo bx arr tx log buf msg fence first AB BB(w2n reservation+96)tailfin before ltac:(lia)LowTail Iterator)OldCache Move Limit OldIndex PLName Fit BufKey ltac:(rewrite Run;exact Cut)Nib Sponge ltac:(lia)WordsX Top Low88 More H0(Inners tx H0)Dom0 Byte0 ZSys(Ych sys tailfin before bs tx DriverRows Pub))as(LowW&hm&Hm&Refresh).
- intros c l a(q&Iq&Wq&Rq&Tq&Seg)Inside.
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&_).
destruct(Parts c l Seg)as(HighC&_&_).
pose proof(YNr z0 sys h0 oldOwn bs oldTx arr previous peers tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq)as ClearQ.
exact(eq_trans(ThroughWords q ClearQ c l Seg HighC a Inside)(Kept q(in_or_app _ _ _(or_intror Iq))Rq c l a Seg Inside)).
- intros c l(q&Iq&Wq&Rq&Tq&Seg).
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&Index).
destruct(Parts c l Seg)as(_&BufLow&SeedC).
split;[exact BufLow|split;[exact(BuilderBound(Yij c l)SeedC)|]].
intros hh ix Ptr0 Name0 Ready0 p l0 Piece.
destruct(Index hh ix Ptr0 Name0 Ready0 p l0 c l Piece Seg)as[Z|Z];[now right|now left].
- intros b final Site Frame Eval;split.
2:{ split.
2:{ split.
- refine(Yic tailfin b tx TxFields _).
intros spec In;pose proof(YMI spec In)as Small.
change(Yl(Yj b)tx(record_offset spec)=Yl tailfin tx(record_offset spec)).
rewrite Frame;unfold Yl.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YD;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
- refine(Yjks bs pl rows n bo bx arr tx log buf msg fence first AB BB sys b cell dir floor reservation stop prev _(LowAt b Frame) (proj2(AtBuilder b Site Frame)_ _)).
intros p0 k0[(q&Iq&Wq&Rq&Tq&Seg)|Wp]c0 l0 Piece;[|exact(proj1(PiecesW p0 k0 Wp)c0 l0(or_introl Piece))].
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YQV sys b bs tx arr _ _ RegistryB Arr(Yej sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))). }
exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Path Site)Run Eval)).
- intros b q c len Eq Clear0 Seg.
pose proof Source as(_&Db&Bb&WriteB&KeysB).
refine(YjjS bs bo bx arr tx msg fence first AB BB b _ _(LowAt b Eq) (YirV x tailfin before b bs pl rows n bo arr tx log buf msg fence first reservation stop(fun p k=>exists r,target_clear sys bs tx arr r/\YV r p k)c len(proj1 HeapX)PassX Db Bb WriteB KeysB Eq Room Size(ex_intro _ q(conj Clear0 Seg)))_).
intros c1 l1[J|J];[destruct(Yjkp bs pl rows n bo bx arr tx log buf fence first reservation stop c1 l1 J)as[K1|K1];[left;now left|now right]|left;now right].
- intros c l Wp;destruct(Wband c l Wp)as(Lo1&Gap);destruct(proj1(ClearV tx HP)c l(or_introl Wp))as(_&Wd&Ed).
exact(conj Wd(conj Lo1(conj(Gap buf BufKey)Ed))).
- intros c l Wp;exact(BuilderBound(Yij c l) (proj1(proj2(PiecesW c l Wp)))).
- intros hh ix Ptr0 Name0 Ready0 p l0 Piece c l Wp.
exact(proj1(proj2(proj2(PiecesW c l Wp)))hh ix Ptr0 Name0 Ready0 p l0 Piece).
- intros p l0 Piece c l Wp;exact(proj2(proj2(proj2(PiecesW c l Wp)))v prev OldCache p l0 Piece).
- intros p l0(q&Iq&Wq&Rq&Tq&Seg)c l Wp.
exact(proj2(EachW q Iq Wq Rq Tq)c l p l0 Wp Seg).
- intros b c l Eq Wp.
refine(YjjS bs bo bx arr tx msg fence first AB BB b _ _(LowAt b Eq) (Held b c l Eq(or_introl Wp))_).
intros c1 l1[J|J];[destruct(Yjkp bs pl rows n bo bx arr tx log buf fence first reservation stop c1 l1 J)as[K1|K1];[left;now left|now right]|left;now right].
- exists before,mark,reservation,hm.
refine(conj Seen(conj Output(conj Inc(conj Hm(conj _(conj Kept0(conj LowW Refresh))))))).
intros hq Hq;pose proof(Limit hq Hq);lia.
Qed.
End Qd3t.
Module Qd3u.
Import Q2B Q0C Qti Qc9j Q2N QpH Q7R QcF QcC QmH.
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
Import QZ QT Qag QU QqB Qan Qaa Qex Q4c QKn QaY QQ Qai Qaf QJ QaU Qab QY Qau Qat QG Qo3 Qc39 QaCw QbU Qae Qa9 QcC.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qb5.
Local Opaque evaluate guestAst.
Import QDm Qev QES QQ Qad Qq5 QY9 Qcpr.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw Qai Qab Qan QQ QG QN QT Qaf Qad Qag QeP Qaz QlO QvG QfA QvP Qev Qb8 QgC.
Open Scope N_scope.
Import Qau QZ.
Import Qh5 QxA.
Import Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qdc QgI QaM Qab QY6.
Import Qgw.
Import QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy QaU Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8 Qo3.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QQL Qcd QC6 QqB.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl QcF Qat QcC.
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
Import QZ QT Qag QU Qan Qah QQ QbF Qai Qaf QJ Qnu QY QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qcd QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qad Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 QaU Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qgw Qab Qd2r Qd2s Qaw Qd2t QhN Qxs QBb QBc QvG QVz QcG QN Qev Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q.
Import Qae Qat Qb5 QQk Qcsz Q7S QcsI QaT Qan QcsE QcsH QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qaa QfA Q7a QQ QGg QGs QaU QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ Qau.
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
Import Qb5 Qev Qas QeN QT QU Qan QH9 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG Qaz QAW QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QcC QKs QBZ QdO QcF QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qag Qaf QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc Qan QcsE QcsH.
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
Import QZ QT Qag QU Qan Qtp QlG Qqh QQ Qai Qaf QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import Qlf Qat Qa9 Qau QZ QaQ QaM QaU QY QJ Qab QbU QQ Qad QvP Qh5.
Import QyK Qaf.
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
Import QZ QaM QQ QbF QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj Qb5 Qaz.
Import QQu QA2 QH1 QmO QpH Qla QlT QqH Qq2 Qyj Qq5 Qev QC6.
Import Qaw Qah Qti QmH.
Import QEL QRP QGg QFF QkP Qcd Qag Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp Qaa QqO QGs.
Import QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QbL QY QkV.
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
Import QG QN Qai QQ QZ QaM Qb8 QqO QcJ QJ Qab QbU QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX.
Import Qd2o QQk.
Import Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD Qlf QhN QHx QqB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw Qai Qab Qan QQ QG QN QT Qaf Qad Qag QeP Qaz QlO QvG QfA QvP Qev Qb8 QgC QbU.
Open Scope N_scope.
Import Qau QZ.
Import Qh5 QxA.
Import Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qdc QgI QaM Qab QY6.
Import Qgw.
Import QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy QaU Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8 Qo3.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QQL Qcd QC6 QqB.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QkP QSB Qev QbL QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 QQ.
Import QbU QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qex Qbe QmH QlT QJK QCf QlO Qb5 Qgw QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU.
Import Parameters.
Import QG QQ QaY QY.
Import SourceSemantics.
Import Qah.
Import lemmas.
Import Qaw QZ Qan QeP Qcd.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL Qev QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY QaU QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QhN QaQ QT Qag QU Qan QlG QQ Qaf QJ QN QED Qat Qau QcC QiN QZ Qaa Qas QG QY QqB Qa9 Qae Qai QaT Qad Qo3 Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QWZ QcC Qla QmO QcF QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QdK QbY Qp1 QlG QtR QAV QZ Qae Qad QeV QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw Qai Qab Qan QQ QG QN QT Qaf Qad Qag QeP Qaz QlO QvG QfA QvP Qev Qb8 QgC.
Open Scope N_scope.
Import Qau QZ.
Import Qh5 QxA.
Import Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qdc QgI QaM Qab QY6.
Import Qgw.
Import QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy QaU Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8 Qo3.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc Qev Qgw.
Import QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem Yjku(start sys fin:S)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YNZ sys fin rv bs pl rows n bo arr cell ->forall u v out h,reached body sys Yec u ->Ya u(strlit "out")out ->evaluate(YaY,u)=(None,v) ->Yn v h -> (exists top,Yn fin top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) /\ memaddrs fin=memaddrs v/\be fin=be v/\ FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals v)(strlit "ws") /\ FLOOKUP(globals fin)(strlit "bal_accounts")=FLOOKUP(globals v)(strlit "bal_accounts") /\ (forall flag,FLOOKUP(globals fin)(Yag flag)=FLOOKUP(globals v)(Yag flag)) /\ FLOOKUP(globals fin)Ybm=FLOOKUP(globals v)Ybm/\ (forall a,w2n a+8<=w2n h ->a<>(out+n2w 40)%w ->memory fin a=memory v a) /\ w2n out+96<=w2n h.
Proof.
intros M Base U P Root Run Cut Sponge Merge u v out h Ru Out Ev Hv.
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YCf sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys Yn5 mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Site.
pose proof Gr as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_).
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhQO start mark last lower packet hp rv M Base U P Site OutM H Valid Mark ltac:(lia))as(top&Top&AlTop&Span&Dom&Byte&_&Write).
assert(hp=h)by(unfold Yn in H,Hv;rewrite H in Hv;now injection Hv);subst hp.
pose proof(YN _ _(proj1 M)_ _ Site)as Code.
destruct Yj9K as(Cws&Cba&Cbk&Cix).
assert(G:globals fin=globals last)by exact(f_equal(@globals 64 HostMemory.HostMemory)RetFrame).
split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]].
- exists top;split;[change(Yn(Yj fin)top);rewrite RetFrame;exact Top|split;[exact AlTop|exact Span]].
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)RetFrame)Dom).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)RetFrame)Byte).
- rewrite G;exact(Yao _ _(proj1 decoder_keeps_ws)(Yn5,mark)Code Cws _ _ Mark).
- rewrite G;exact(Yao _ _(proj1 accounts_key_preserved)(Yn5,mark)Code Cba _ _ Mark).
- intros flag;rewrite G;exact(Yao _ _(index_names_closed flag)(Yn5,mark)Code(Cix flag)_ _ Mark).
- rewrite G;exact(Yao _ _(proj1 builder_key_checks)(Yn5,mark)Code Cbk _ _ Mark).
- intros a Small Ne;exact(eq_trans(f_equal(fun u=>memory u a)RetFrame)(Write a Small Ne)).
- pose proof Gr as(h9&os9&fs9&ws9&H9&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(h9=h)by(unfold Yn in H9,Hv;rewrite H9 in Hv;now injection Hv);subst h9.
pose proof(proj2(proj2(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia.
Qed.
  Theorem Yjkv input ctxt s0 k(sys:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->w2n bs+80<=w2n(YE bs) ->3<=rcap ->3<=scap ->YKG start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs sys ->let X:=fun b len=>Yii raw rdata rcap stable sdata scap b len \/low_region bo arr b len in forall tx,Yn sys tx ->target_clear sys bs tx arr X.
Proof.
intros D start Root BsKey R3 S3(Cache&hp&Lim&At&Rows&_)X.
set(V:=Yii raw rdata rcap stable sdata scap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
pose proof(fun b len=>YjJ5 sys hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap b len At)as Fit.
pose proof At as(H&Cat&_&_&_&_&_&_& (Low&VRows&_&_) &Clear).
fold V in Low,VRows,Clear,Fit.
pose proof Cat as((Bs&_) & (idx&ho&key&log&b0&tab&_&Sk&_&_&KeyLow&KeyEnd&LogEnd&BoArr&_) & (hi&lg&ob&old&fr&Hi0&_&_&_&_&_&Bind&Grp&_) &_).
assert(hi=hp)by(unfold Yn in H,Hi0;rewrite H in Hi0;now injection Hi0);subst hi.
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
pose proof(w2n_lt hp)as HpFit.
assert(ArrHp:w2n arr+128<=w2n hp).
{ pose proof Cat as(_&_&_&hq&d0&p0&r0&z0&kb&fl&Dir&_&_&Span&_).
pose proof(proj1 Dir)as Hq;unfold Yn in H,Hq;rewrite H in Hq;injection Hq as<-;lia. }
assert(Spot:forall b len,X b len ->w2n bo<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[|unfold Yds;lia].
pose proof(Low b len I);pose proof(Fit b len I).
split;[lia|split;[|assumption]].
destruct I as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
intros tx Ht;assert(tx=hp)by(unfold Yn in H,Ht;rewrite H in Ht;now injection Ht);subst tx.
split;[|split;[|split]].
- intros b len I;pose proof(Spot b len I);lia.
- intros b len I;pose proof(Spot b len I);unfold YU;lia.
- destruct(YCe start sys bs arr M Base Root Cache)as(w&prev&Live);exists w,prev;split;[exact Live|].
destruct Cache as(h1&world&item&H1&_&Wc&_&Gap).
pose proof Live as(h2&H2&_&_&_&W2).
assert(h1=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h1.
assert(h2=hp)by(unfold Yn in H,H2;rewrite H in H2;now injection H2);subst h2.
assert(prev=item).
{ pose proof Wc as(N1& (_&F1) &_&_&R1);pose proof W2 as(N2& (_&F2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite F1 in F2;injection F2 as E.
exact(Yba sys hp hp prev item(YaQ _ _ _ R2)(YaQ _ _ _ R1)(eq_sym E)). }
subst prev;intros b l c0 len Piece I.
destruct(Gap b l Piece)as[Early|(Late&_)].
+pose proof(Spot c0 len I);unfold YU;lia.
+destruct I as[I|(-> & ->)];[|unfold YU,Yds;lia].
pose proof(Clear world item Wc b l Piece Late c0 len I)as Z;unfold YU in*;lia.
- assert(ReadyOld:forall r,List.In r old ->YaB sys hp r)by(intros r I;exact(proj1(proj1 Grp r I))).
intros u Step h1 items O R r J b l c0 len Piece I.
pose proof(Spot c0 len I).
destruct(N.lt_ge_cases(w2n b)(w2n hp))as[Early|Late];[|unfold YU;lia].
destruct(Y6T sys u bs hp hp old Bind ReadyOld Step h1 items O R r J b l Piece Early)as(r0&I0&P0).
destruct I as[I|(-> & ->)].
+pose proof(VRows hp old Bind ReadyOld r0 I0 c0 len b l I P0)as Z;unfold YU in*;lia.
+pose proof(Rows hp old Bind ReadyOld r0 I0 b l P0)as Z;unfold YU,Yds in*;lia.
Qed.
  Theorem Yjkw input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yjkl start(high+1).
Proof.
intros D start U P Seeds bo arr pl rows n bs c raw stable rcs first sys fin rv Places Rb Catf Praw Pst Prcs Path Run Cut StateS(Entry0&ClearS&buf&Kb&SidesS).
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof Places as(b&Rb1&Pl1&Ws&Bs&Sw&Low&Sp&KeyLo&BoLo).
pose proof(YeT start b first(proj1 M)Rb1 Rb)as ->.
pose proof Entry0 as(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Ready).
pose proof StateS as(St&Zero).
pose proof St as((Cat&Cache&Link&Read&Order) &Archive&Addr).
pose proof(YjMz input ctxt s0 k high D U P)as Operands.
pose proof(Operands bo arr pl rows n bs c sys fin rv Places Root Run Cut St)as Miss.
pose proof(Yvd input ctxt s0 k high D U P Seeds)as Systems.
pose proof(evaluate_clock _ _ _ _ Run)as TRun.
destruct(Systems bo arr pl rows n bs c sys fin rv Places Root Run Cut St)as(Early&Join&Mark&LinkF&Refresh&Passed).
assert(SpBs:w2n YG<=w2n bs)by(pose proof(proj1 Cat)as(_&_&Q&_);lia).
destruct(Yj9M input ctxt s0 k first sys fin rv(high+1)bs pl rows n bo arr c D U1 P1 Rb Pl1 Root Run Cut SpBs Low KeyLo Early Join Mark LinkF Cat Refresh Passed Addr)as(StF&_).
pose proof StF as((CatF&CacheF&_&ReadF&_) &_).
pose proof(Yjkv input ctxt s0 k sys bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs D Root KeyLo RCap SCap Ready)as Clear.
set(V:=Yii raw rdata rcap stable sdata scap)in*.
destruct(YCe start sys bs arr M Base Root Cache)as(w0&q0& (h0&H0&Al0&_)).
pose proof(Y17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as VecS.
pose proof Ready as(_&hp&Lim&At&Rows&Rcs).
pose proof At as(Hp&_&SlotR&SlotS&FitR&FitS&HeadGap&DataGap&RegS&_).
assert(h0=hp)by(unfold Yn in H0,Hp;rewrite H0 in Hp;now injection Hp);subst h0.
assert(SidesV:YjkH V arr buf)by(intros b0 len J;exact(SidesS b0 len(proj2(YpX _ _ _ _ _ _ _ _ _ _ b0 len VecS)J))).
pose proof(proj1 RegS)as LowV.
assert(HeadR:V raw 24)by(left;split;reflexivity).
assert(HeadS:V stable 24)by(right;right;left;split;reflexivity).
  set(W0:=fun b0 len=>V b0 len/\w2n arr+128<=w2n b0).
assert(ClearW:YjjG W0 sys bs arr).
{ refine(YjjH(Y2I(Yqh sys bo)arr)W0 sys bs arr hp Hp _(ex_intro(fun area=>Yin sys(Yc0 area))_ Read) (ClearS hp Hp Al0)).
intros b0 len(J&Hi);left;exact(conj(proj2(YpX _ _ _ _ _ _ _ _ _ _ b0 len VecS)J)Hi). }
pose proof Cat as(_& (idx&ho&key&log&b1&tab&_&Sk&_&_&KeyLow&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr0).
rewrite(proj1(proj1 Cat))in Bs0;injection Bs0 as<-;rewrite Addr0 in Sk;injection Sk as<-.
pose proof(w2n_lt arr)as ArrFit;pose proof(w2n_lt hp)as HpFit.
set(bx:=(n2w(w2n arr-88):word 64)).
assert(Bx:w2n bx=w2n arr-88)by(unfold bx;rewrite w2n_n2w;apply N.mod_small;lia).
  assert(Heads:w2n bo+88<=w2n raw/\w2n raw+24+128<=w2n arr/\w2n arr+128<=w2n stable).
{ pose proof(proj1(YjLC input ctxt s0 k sys(high+1)first bs pl rows n bo arr c D U1 P1 Rb Path ltac:(lia)Catf Ws))as Vec.
destruct Vec as(r0&count&logs&ld&st&da& (_&_&_&Fields) &_&S1&S2&S3&S4&S5&_).
destruct(Fields 40 logs ltac:(cbn;tauto))as(_&_&F1);destruct(Fields 72 st ltac:(cbn;tauto))as(_&_&F2).
change(Yl first bo 40=Word logs)in F1;change(Yl first bo 72=Word st)in F2.
rewrite Praw in F1;injection F1 as<-;rewrite Pst in F2;injection F2 as<-;lia. }
destruct Heads as(HRaw&HArr&HStable).
assert(ClearT:forall tx,Yn sys tx ->target_clear sys bs tx arr(fun b0 len=>W0 b0 len \/low_region bo arr b0 len)).
{ intros tx Ht;destruct(Clear tx Ht)as(C1&C2& (w&p&Lw&C3) &C4).
assert(Sub:forall b0 len,W0 b0 len \/low_region bo arr b0 len ->V b0 len \/low_region bo arr b0 len)by(intros b0 len[J|J];[left;exact(proj1 J)|now right]).
split;[intros c0 l J;exact(C1 c0 l(Sub _ _ J))|split;[intros c0 l J;exact(C2 c0 l(Sub _ _ J))|split]].
- exists w,p;split;[exact Lw|intros b0 k0 c0 l Seg J;exact(C3 b0 k0 c0 l Seg(Sub _ _ J))].
- intros u Au h1 old B0 R0 r I0 b0 k0 c0 l Seg J;exact(C4 u Au h1 old B0 R0 r I0 b0 k0 c0 l Seg(Sub _ _ J)). }
assert(ArrHp:w2n arr+128<=w2n hp).
{ pose proof(proj2(proj2(proj1(ClearT hp Hp)bo _(or_intror(conj eq_refl eq_refl)))))as E;unfold Yds in E;lia. }
assert(Band:forall b0 len,W0 b0 len ->w2n arr+128<=w2n b0/\forall key0,FLOOKUP(globals sys)Ybm=Some(ValWord key0) ->YU b0 len key0 64).
{ intros b0 len(J&Hi);split;[exact Hi|].
intros key0 K0;rewrite Kb in K0;injection K0 as<-.
destruct(SidesV b0 len J);unfold YU;lia. }
destruct(Yjkt W0 input ctxt s0 k first sys fin high bs pl rows n bo bx arr c rv D Rb Pl1 Path U P Cut Run Cat Cache KeyLo Low Miss Seeds Link Read Order ClearW ClearT Band ltac:(lia)ltac:(lia))as(before&mark&packet&h&Seen&Out&Inc&Hh&Past&KeepB&LowM&Later).
destruct(Yjku start sys fin rv(high+1)bs pl rows n bo arr c M Base U1 P1 Root Run Cut SpBs Join before mark packet h Seen Out Inc Hh)as(HeapF&DomM&ByteM&Kws&Kba&Kix&Kbk&MemF&PkEnd).
destruct(Later fin HeapF DomM ByteM Kws Kba Kix Kbk MemF)as(ClearF&KeptF&RegionF&CacheC).
destruct HeapF as(top&Ptop&AlT&HTop&Lim2).
pose proof(Past hp Hp)as PkLow.
assert(PkFit:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(LowF:forall a:word 64,w2n bo<=w2n a ->w2n a+8<=w2n bx ->memory fin a=memory sys a).
{ intros a A1 A2.
refine(eq_trans(MemF a ltac:(lia)_)(eq_trans(LowM a ltac:(lia)A2)(KeepB bo _ a(or_intror(conj eq_refl eq_refl))_))).
- intros E;apply(f_equal w2n)in E;lia.
- unfold YD,Yds;lia. }
assert(StW:forall o,o+8<=24 ->memory fin(stable+n2w o)%w=memory sys(stable+n2w o)%w).
{ intros o Lo;pose proof FitS as(_&_&_&HdS&EdS).
assert(Cw:YD stable 24(stable+n2w o)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt sdata);lia);lia).
exact(eq_trans(KeptF stable 24 _(conj HeadS HStable)Cw)(KeepB stable 24 _(or_introl(conj HeadS HStable))Cw)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof FitR as((R1&R2&R3) &RPos&RSz&RHd& (REd&_)).
pose proof FitS as((T1&T2&T3) &SPos&SSz&SHd& (SEd&_)).
assert(NewF:YSy fin bo raw rdata rn rcap stable sdata sn scap).
{ exists top;split;[exact Ptop|split;[split|split;[split|split]]].
- rewrite Dom;exact(proj1 SlotR).
- pose proof(proj2 SlotR)as E;unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact E.
- rewrite Dom;exact(proj1 SlotS).
- pose proof(proj2 SlotS)as E;unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact E.
- split;[|exact(conj RPos(conj RSz(conj RHd(conj(ltac:(lia):w2n rdata+8*rcap<=w2n top)Lim2))))].
unfold YeR,Yl in*;rewrite !LowF by(rewrite Yq by lia;lia);auto.
- split;[|exact(conj SPos(conj SSz(conj SHd(conj(ltac:(lia):w2n sdata+8*scap<=w2n top)Lim2))))].
unfold YeR,Yl in*;rewrite !StW by lia;auto. }
assert(High88:forall b0 len,V b0 len ->w2n bo+88<=w2n b0/\24<=len).
{ intros b0 len J;split;[exact(LowV b0 len J)|destruct J as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia]. }
destruct(YhVM input ctxt s0 k first sys fin rv(high+1)bs pl rows n bo arr c D Rb Pl1 Root Run Cut U1 P1 Low Early Join Cat)as(_&_&BaseF&_).
assert(RowsF:Yql fin bs bo arr)by exact(YjkT fin bs bo arr ltac:(lia)ltac:(lia)BaseF).
set(L:=fun b0 len=>V b0 len/\w2n b0+len<=w2n arr+128).
assert(RegF:YFj fin top bs bo arr c V).
{ refine(YjkU fin top bs bo arr c(fun b0 len=>L b0 len \/W0 b0 len)V _(YjkO fin top bo arr bs c L W0(YjkN fin top bo arr pl rows n bs c L CatF RowsF Ptop _) (RegionF top bo c Ptop CatF _))).
- intros b0 len J;destruct(proj1(SidesV b0 len J));[left;now split|right;split;assumption].
- intros b0 len(J&E);destruct(High88 b0 len J);auto.
- intros b0 len(J&_);exact(LowV b0 len J). }
split;[|split].
- exists rdata,rn,rcap,sdata,sn,scap;split;[exact RCap|split;[exact SCap|]].
split;[exact CacheF|exists top;split;[exact Lim2|split;[|split;[exact RowsF|]]]].
+destruct NewF as(t9&P9&A40&A72&Fr&Fs).
assert(t9=top)by(unfold Yn in P9,Ptop;rewrite P9 in Ptop;now injection Ptop);subst t9.
refine(conj Ptop(conj CatF(conj A40(conj A72(conj Fr(conj Fs(conj HeadGap(conj DataGap(conj RegF _))))))))).
intros w q Wt b0 len Seg Hi p l J;destruct(proj1(SidesV p l J))as[J1|J1];[unfold YU;lia|].
exact(CacheC top Ptop w q Wt b0 len Seg Hi p l(conj J J1)).
+unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact Rcs.
- intros hf Hf Af.
refine(YjjH W0 _ fin bs arr hf Hf _(ex_intro(fun area=>Yin fin(Yc0 area))_ ReadF)ClearF).
intros b0 l(J&Hi);left;exact(conj(proj1(YpX _ _ _ _ _ _ _ _ _ _ b0 l NewF)J)Hi).
- exists buf;split.
+refine(eq_trans(Yao _ _(proj1 builder_key_checks)(body,sys)(YN _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Run)Kb).
+intros b0 len J;exact(SidesV b0 len(proj1(YpX _ _ _ _ _ _ _ _ _ _ b0 len NewF)J)).
Qed.
End Qd3u.
Module Qd3v.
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
Import QN Qau QmH QBj QcD QlO Qat Qae QJ Qab QVm QUK QBs QqH QAW Qb5 QGa QcF QmO QdO Qla QoW QcC QEc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qas QoW.
  Import QKs QCf QaT QtP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qp9 Qqh QcM QJ Qae Qai Qab Qan QQ QG QN QT Qac QlO QvG QfA QvP Qb8 QgC Q5B QLd.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5.
Import Qa9 Qat QbO QaT Qb5 Q3p QcC QcF QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT QY Qai Qae.
Import QZ Qan QbY Qac Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qau Qat QCB QDX Q37.
Import Qas QJs QkM QlS QbF Qby Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QcD Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Q6i Qgg QgT Qcd QkP QbO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QTs Q7Y Q52 Q1L Qd3W Qxs Q6i Qb5T Qcn2 QlT QoW.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem Yjkx input ctxt s0 k sys lower b bs pl rows n bo arr ws raw rdata stable sdata:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->lower<=clock sys ->YbR b bo arr pl rows n bs ws ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->Yl b bo 40=Word raw ->Yl b bo 72=Word stable ->Yl b raw 0=Word rdata ->Yl b stable 0=Word sdata ->forall c l,Yii raw rdata 16 stable sdata 16 c l ->YjjF sys(fun _ _=>False)c l.
Proof.
intros D start U P At Site Frame Cut Cat Wn Praw0 Pst0 Pr0 Ps0 c l V.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Sys.
pose proof(Yhnw input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as Seed.
pose proof Seed as(rcs&count&raw1&rdata1&stable1&sdata1&F&I&Space&Size&Head&End&Stable&Data&Lw&Sw&_).
destruct(proj2(proj2(proj2 F))40 raw1 ltac:(cbn;tauto))as(_&Praw).
destruct(proj2(proj2(proj2 F))72 stable1 ltac:(cbn;tauto))as(_&Pstable).
pose proof(proj2 Praw)as E1;rewrite Praw0 in E1;injection E1 as<-.
pose proof(proj2 Pstable)as E2;rewrite Pst0 in E2;injection E2 as<-.
pose proof(proj1 Lw)as E3;pose proof(proj1 Sw)as E4.
change(Yl b raw 0=Word rdata1)in E3;change(Yl b stable 0=Word sdata1)in E4.
rewrite Pr0 in E3;injection E3 as<-;rewrite Ps0 in E4;injection E4 as<-.
destruct(Y9u input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as(Base&Tables&KeyBo).
assert(VLow:w2n bo+88<=w2n c/\24<=l/\w2n c+l<=w2n sdata+128)by(destruct V as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b1&first&hdr&bo1&arr1&pl1&rows1&n1&bs1&At1&Body1&Frame1&_&J&W&KeyEnd&Low&Group&Builder).
pose proof(YeT start b b1(evaluate_decls_functions _ guestAst s0 D)At At1)as<-.
change(YE9(Yj first)bo1 arr1(n2w 0))in J;rewrite Frame1 in J;change(YE9 b bo1 arr1(n2w 0))in J.
change(YsL(Yj first)bs1)in Group;rewrite Frame1 in Group;change(YsL b bs1)in Group.
change(YVT(Yj first)(w2n arr1+128))in Builder;rewrite Frame1 in Builder;change(YVT b(w2n arr1+128))in Builder.
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ At Body1)(reached_root _ _))as Key.
change(installed_key_address(Yj first))in Key;rewrite Frame1 in Key;change(installed_key_address b)in Key.
pose proof(Ycy5 b b hdr bs1 pl1 rows1 n1 bo1 arr1 eq_refl W Group KeyEnd Low Key J Builder)as Prepared.
pose proof(proj1(proj2 W))as EB;pose proof(proj1(proj1 Cat))as EB1;rewrite EB1 in EB;injection EB as<-.
pose proof J as(h&key&log&hdr0&tab&_&_&_&_&_&_&_&After& (Bo&_&_&F0) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr1(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 arr ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
destruct(YjLA b bs pl1 rows1 n1 bo arr(w2n sdata+128)ltac:(lia)Gap ltac:(lia)Prepared I)as(hp&dir&last&buf&Dir&Floor&Range&Fit&Buf&Views&Block&Buffer&Scratch&Cells&Reads&Protect).
pose proof(proj1 Dir)as H;pose proof(proj1(proj2 Dir))as DirN.
pose proof(f_equal globals Frame:globals sys=globals b)as Gs.
assert(Mb:mapped b).
{ refine(path_mapped _ _ _ _ _ At);exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)). }
split;[intros p k0[]|].
split.
{ assert(SeedB:Yin b(Yc0(Yij c l))).
{ intros top d Ht Hd.
assert(top=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst top.
assert(d=dir)by(rewrite DirN in Hd;now injection Hd);subst d.
destruct(YeDm b hp dir _ _ _(w2n hp)Dir(N.le_refl _))as(Pb&Ib).
exists hp,(Y9V dir last hp),(fun _=>False),(fun _ _ _ _=>False).
split;[exact Dir|split;[|split]].
- intros q len Pc;split;[exact(Pb q len Pc)|].
pose proof(Reads q len Pc);unfold Yij,YU;lia.
- intros item N R q len Seg;split;[exact(Ib item N R q len Seg)|].
pose proof(proj2(YjL9 b _ I dir(Yo item)DirN N))as Lo.
pose proof(YuG b hp item R q len Seg);unfold Yij,YU;lia.
- intros ad[]. }
intros top d Ht Hd.
assert(top=hp)by(unfold Yn in Ht,H;rewrite Gs,H in Ht;now injection Ht);subst top.
assert(d=dir)by(rewrite Gs,DirN in Hd;now injection Hd);subst d.
refine(proj2(YZr b sys dir hp hp _ Mb Ht _(N.le_refl _) (f_equal memaddrs Frame) (f_equal be Frame))_ SeedB).
- destruct I as(lo&bf&stop&Lo&Q&_& (Bs1&_) &_&Tab).
destruct(Yet9 b lo bf stop ltac:(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia)Bs1 Tab)as(ix&st&cut&Na&_&_&_&Ra&_).
assert(stop=hp)by(unfold Yn in Q,H;rewrite H in Q;now injection Q);subst stop.
exists hp,(Y9V dir last hp),(fun _=>False),(fun _ _ _ _=>False),ix.
refine(conj Dir(conj Na(conj Ra(conj _(conj _ _)))));[now rewrite Gs|now rewrite Gs|].
intros q len _ a _;exact(f_equal(fun u=>memory u a)Frame).
- intros h1 P1;unfold Yn in P1,H;rewrite H in P1;injection P1 as<-;lia. }
enough(Done:(forall h ix,Yn b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) ->YaB b h ix ->forall p k0,YV ix p k0 ->YU c l p k0) /\ forall w q,Yay b w q ->forall p k0,YV q p k0 ->YU c l p k0).
{ change((forall h ix,Yn(Yj sys)h ->FLOOKUP(globals(Yj sys))(Yag true)=Some(ValWord(Yo ix)) ->YaB(Yj sys)h ix ->forall p k0,YV ix p k0 ->YU c l p k0) /\ forall w q,Yay(Yj sys)w q ->forall p k0,YV q p k0 ->YU c l p k0).
rewrite Frame;exact Done. }
split.
- intros h1 ix P1 Nm Ready p k0 Seg.
assert(h1=hp)by(unfold Yn in P1,H;rewrite H in P1;now injection P1);subst h1.
destruct I as(lo&bf&stop&Lo&Q&_&_&_&Tab).
destruct Tab as(s1&_&R1&_&s2&_&R2&_&s3&N3&_).
change(FLOOKUP(globals b)(Yag true)=Some(ValWord s2))in N3.
rewrite N3 in Nm;injection Nm as Nm.
pose proof(YuG b hp ix Ready p k0 Seg)as Z;rewrite<-Nm in Z.
unfold YU;lia.
- destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)as(b0&hq&world&base&bo0&item&At0&_&Hq&_&Name&Early&Work&Cache&_&_&Place&_).
pose proof(YeT start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as<-.
rewrite(proj1(proj1 Cat))in Name;injection Name as<-.
unfold Yn in Hq;rewrite H in Hq;injection Hq as<-.
intros w it(h1&L0&_&_&_&L1& (_&L2) &_&_&L3)p k0 Sg.
destruct Cache as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yl in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Yba b h1 hp it item(YaQ b h1 it L3)(YaQ b hp item N3)(eq_sym E))as ->.
pose proof(Early p k0 Sg);unfold YU;lia.
Qed.
End Qd3v.
Module Qd3w.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T Qla QlT QaT QciE QaP Q5S QaR QgQ Qek Qjx Qbp QtP QlC Qat QciI Qcfd Qcfc QcfT Qac QcP QBs QeN Qti Qc9j Q2N.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QQf Q3L QciK Q2M QaD QcD Qb8 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 QaG Qah QaI QzC Qyo Qcd QQ QbF QaH Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA QcI4 QbU Qae Qcnv QY9 Q7r QciH Q4c QeK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcjD QTJ Q3k QpH.
Import QcjL QcjR QcjS Qc9j.
Import QcjW QcjM QcjP QcjJ QtP Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qe5 Qgo QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qbw Qb6T Qcja Qctc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qctd Qco1 QKn Qgo QpQ Q1J QfA Qawi Qawe QY.
Open Scope N_scope.
  Definition kept_address {F}(start:state 64 F)(pl bo a:word 64):=Yf6 pl bo a \/ (Yc1 start a/\w2n a+24<=w2n pl+64).
Definition prepared_kept {F}(start sys:state 64 F)lower pl bo:=forall s t child,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,kept_address start pl bo a ->memory t a=memory s a.
Import Qd3j Q5S Qd3k.
  Theorem Yjky input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret(V:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) -> (forall tx,Yn sys tx ->Qd3V.target_clear sys bs tx arr V) -> (forall b len,V b len ->w2n bo<=w2n b) ->forall before,reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before ->Ycf V sys before/\ forall c len,V c len ->exists tx msg fence first,Yn sys tx/\ Y7 before bs tx msg fence first(fun p k=>p=c/\k=len).
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder ClearV AboveV bf0 SeenV.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yis9 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(YisB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
destruct(Qd3h.later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(_&AreaRows).
pose proof(proj2(AreaRows tx HP)V(ClearV tx HP))as PreArea.
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geometry0.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(wider:=fun b len=>owns b len \/V b len).
set(protected:=Yyo sys bs tx arr wider).
pose proof(YSe sys head bs tx arr msg fence first wider ltac:(lia)SeedRows Caller WarmHead(reserve_clear_area sys head bs tx arr msg fence first owns V(ClearV tx HP)ltac:(lia)SeedRows Caller WarmHead Tables))as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl(or_introl O))InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjkS input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor V D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds PLName Digit Nib Sponge Low(fun b len R=>or_introl(or_introl(Sub b len R)))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl(or_introl Own))Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun b len I=>conj(or_introl(or_intror I))(conj(AboveV b len I)(proj2(proj1(ClearV tx HP)b len I))))ltac:(intros vv it Lv b len c q I Seg;pose proof(ClearV tx HP)as(_&_& (w1&p1&L1&Ap1) &_);destruct(live_cache_unique sys vv it w1 p1 Lv L1)as(_& ->);exact(Ap1 c q b len Seg I)) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl(or_introl R)))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl(or_introl R))) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl(or_introl R))))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound&LinkBefore&EarlyX).
assert(bf0=before)by exact(YCf sys bf0 before(YN _ _(proj1 Map)_ _ Root)SeenV Seen);subst bf0.
pose proof Group as(_&_&_&_&_&_&_&_&TxLow&FenceLow&_).
split.
2:{ intros c len Seg;exists tx,msg,fence,first;split;[exact HP|].
destruct Source as(_&Db&Bb&WriteB&KeysB).
refine(YeA before bs tx msg fence first _ _(YirV x tailfin before before bs pl rows n bo arr tx log buf msg fence first reservation stop V c len _ PassX Db Bb WriteB KeysB eq_refl Room Size Seg)_).
- refine(YeA x bs tx msg fence first _ _(proj1(proj1(proj1 LiveX)))_).
intros p k0 R;left;exact R.
- intros p k0 R;now right. }
intros c len a Seg Inside.
destruct(proj1(ClearV tx HP)c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(EarlyX c len a Seg Inside)(eq_trans(HeadKeep c len a ltac:(lia)SizeC EndC Inside)(PreArea c len a Seg Inside))))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qd3w.
Module Qd3x.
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
Import QLd Qb8 QT Qcb Qai QJ QeF QY QN QG QkP.
Import words.
Import QaiF QkP Qby QaH Qaz Qai Qaa.
Import QN QT QJ Qaf QaM Qag Qdc QbU QU ProtectedGlobal.
Import QG QQ QY QgW Qhy QaX Qae Qad Qac Qah QaT QaL Qaw QZ Qan QeV QhI QaI Qcw Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qab Qcb Qat Qcd QfS Qa9 Qau QbX QtT QtV QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qcb Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import QaRo QaRt QaYT Qac5 Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas QZ QQf Qcb QeF Qau Qat Qaz Qby QcC QcD Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qan Qab Qcd QbX QtT QtV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz Qcd QaI QNI Qb1F QZ QaL QQ QaH Qgk Qac QJ Qab QfF QY QN Qae Qby.
Import Base.
Import Qaw Qas QZ Qan QaM Qgk Qaf QfF Qat Qaz Qad QU Qby QiB QcYc QcYd QT Qaa Qah QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO QLd QkP QdK.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz QcF Q6T QtP QcC QM1 Qcfd Qcfc Qcfb QcfT QcP Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj Qev QpH QmH Q8h Qas Qcb QeF Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QbL QfF QbU Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qla Qoi QnK QhK QhO QcZT QqH QcD QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import Q6h Q9Z Qaz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QzE QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import QsO Qdm Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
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
Import Qaf QG2 QHj QG Qd5 Qb8 QaH QT QU Qaa Qap QN QQ QaL QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qad Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC Qgw.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbU Qai Qow QOD Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X Qaz QhV QaT Qk2 Qdx QpI QSu QyS Qas QaL Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qaf Qa3 QaP Qab QU.
Import Qap Qaa FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Qae Qad Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc Qcw.
Import RunInvCont.
Import QbU Qdc QLM QhA QaI QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS Qaz QLA Qcd QFD QdO QEC QMa QaM QgW Qhy QeV QhI Qi7 QiW QbY Qi5 Qb8 QeP QiE QjQ QjT QjC QgC Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QcF QEH Qau QaL.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 QCQ Qs9 Qk2 Qf9.
Import QzE QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Qaw.
Import Q7l Qae QbRy Qac Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb Qaf QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qaa Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai Qdm QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qdm Qaf Qng Qpd Qgs QaI Qaz QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY QmW Qkh QZ Qaa Qab Qac QfW Qfp Ql5 Qae Qan Qa2 QoP Qbp QaP Qjv Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import Qb8 QsO QZ Qgr Qcb QdK Qsm Qe8 QaM Qgs QoX Qae QmN QcIP QS7 QkV Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import Qaw.
Import Qas QU Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qdm Qqt QhK Qn6 QqK Qi4 QcG QN QG Qaz.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QbL QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp Qcd QfI QcG QkP Qgo Q4Z Q7Y QWZ QaH Qb8 Q4B.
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
Import QbYN QcCt Qc3z Qd5 QSB Qb8 Q9n QbY QT Qag QU Qcb QdK Qaw QH7 QJc QqO QuY Qan Qah QaI QxA Qe8 Qcd QcII QQ Qac Qai Qaf QJ Qab QXX QY QN QG Qaz QcIL QcIP QkP Q6K QSa Q1J QKn Qc3y QkV QZ Qh5 QeF QbL Q5j Q5d QcD6 QUh QDm.
Import panSem.
Import QxA Qyj Qsj.
Import panSem.
Import Qq2 Qcpy Qq5 QciK.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qcqh.
  Import Q2B Q0C Qti Qc9j Q2N QpH Q7R QcF QcC QmH.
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
Import QcD QZ QT Qag QU QqB Qan Qaa QKn QQ Qai Qaf QJ Qab QeF QY Qau Qat QG QbU Qae Qa9 QcC.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac Qb5.
Local Opaque evaluate guestAst.
Import QDm QeF Qev QQ Qad Qq5 QY9 Qcpr.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw QaI Qai Qab Qan QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG Qcw QfA QvP Qev Qb8 QgC QLd.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5 QxA.
Import QoV Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qac Qdc QgI QaM Qab QY6.
Import Qgw.
Import QaL QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QeF QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL QcD Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QeF QcD QcP QQL Qcd QC6 QqB.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl QcF Qat QcC.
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
Import QcD QZ QT Qag QU Qan Qah QQ QbF Qac Qai Qaf QJ Qnu QY QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QeF Qcd QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qad Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcw Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr QaL Qgw Qab Qd2r Qd2s Qaw Qd2t QhN Qxs QBb QBc QvG QVz QcG QN Qev Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q.
Import Qae Qat Qb5 QQk Qcsz Q7S QcsI QaT Qan QcsE QcsH QSw Qcb QaI Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT Qac QA2 QR3 Qaa QfA Q7a QQ QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QcP QtP QVQ QJ9 QlC QZ Qau.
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
Import QcD Qb5 Qev Qas QeN QT QU Qan QH9 Qgo Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG Qaz QAW QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QcC QKs QBZ QdO QcF QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qag Qaf QY QEL QTJ Q5S QkM QlC QA2 QtP Qq5 Q4l Qgo Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc Qan QcsE QcsH.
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
Import QcD QZ QT Qag QU Qcb Qan Qtp QlG Qqh QQ Qai Qaf QJ QeF QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1.
Import Qlf QaL Qat Qa9 Qau QZ QaQ QaM QY QJ Qab QbU QQ Qac Qad QvP Qh5.
Import QyK Qaf.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj Qb5 Qaz.
Import QQu QA2 QH1 QmO QpH Qla QlT QqH QcD Qq2 Qyj Qq5 Qev QC6.
Import Qgo Qaw Qah Qti QmH.
Import QEL QRP QGg QFF QkP Qcd Qag Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp Qaa QqO QGs.
Import QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QbL QaI QY QkV.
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
Import QG QN Qai QQ QZ QaM Qb8 Qcb QqO QcJ QJ Qab QbU QeF QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX.
Import Qd2o QQk.
Import Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD Qlf QhN QHx QqB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw QaI Qai Qab Qan QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG Qcw QfA QvP Qev Qb8 QgC QLd QbU QlC.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5 QxA.
Import QoV Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qac Qdc QgI QaM Qab QY6.
Import Qgw.
Import QaL QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QeF QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL QcD Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QeF QcD QcP QQL Qcd QC6 QqB.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq Qcw QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QkP QSB Qev QbL QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qcb Qac QQ.
Import QbU QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qcw Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qb5 Qgw QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan QeP Qcd.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL Qev QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QhN QaQ QT Qag QU Qcb Qan QlG QQ Qaf QJ QN QED Qat Qau QcC QaL QiN QZ Qaa Qas QG QY QeF QqB Qa9 Qae Qai QaT QH7 QcD Qad Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QWZ QcC Qla QmO QcF QYJ QUL Qgo QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U QeF QcD Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaI QdK QbY Qp1 QlG Qcb QtR QAV QoV QZ Qae Qad QeV QxA Qh5 QcqL QcqM.
Import QPz Qcb QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw QaI Qai Qab Qan QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG Qcw QfA QvP Qev Qb8 QgC QLd.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5 QxA.
Import QoV Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qac Qdc QgI QaM Qab QY6.
Import Qgw.
Import QaL QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QeF QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL QcD Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc Qev Qgw.
Import QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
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
Import QN Qau QmH QBj QcD QlO Qat Qae QJ Qab QVm QUK QBs QqH QAW Qb5 QGa QcF QmO QdO Qla QcC QEc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qas.
  Import QKs QCf Qad QaT QtP QlC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qb5 Qqh QJ Qae Qaa Qaw QaI Qai Qab Qan QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG Qcw QfA QvP Qev Qb8 QgC QLd.
Open Scope N_scope.
Import Qau QZ Qcb.
Import Qh5 QxA.
Import QoV Qa9 Qat QaT Qb5 Q3p QcC QcF QCB QIB Q38 QhN Qlf Qgw.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qan Qag Qaa QbY Qac Qdc QgI QaM Qab QY6.
Import Qgw.
Import QaL QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Qag.
Import Q2Y Q4k Qau Qat QeF QCB QDX Q37 QqB.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y Q3F QcG QkY Q3K Q1Z QFq QUm QZ9 Q47 QZ2 Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL QcD Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qcd QkP Qd5.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QTs Qcn2 QlT.
Import Qd3u Qd3v Qd3w Q52 Q7Y Q4B Qd3U Q1L Qd3W Qxs Qcw QcI4 Q5j QcvZ Q7r Qd3d Qd3V.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem Yjkz input ctxt s0 k(r9 sys:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body r9 ->Yj r9=Yj sys ->w2n bs+80<=w2n(YE bs) ->3<=rcap ->3<=scap ->YKG start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs sys ->let X:=fun b len=>Yii raw rdata rcap stable sdata scap b len \/low_region bo arr b len in forall tx,Yn sys tx ->target_clear sys bs tx arr X.
Proof.
intros D start Root Eq BsKey R3 S3(Cache&hp&Lim&At&Rows&_)X.
set(V:=Yii raw rdata rcap stable sdata scap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
pose proof(fun b len=>YjJ5 sys hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap b len At)as Fit.
pose proof At as(H&Cat&_&_&_&_&_&_& (Low&VRows&_&_) &Clear).
fold V in Low,VRows,Clear,Fit.
pose proof Cat as((Bs&_) & (idx&ho&key&log&b0&tab&_&Sk&_&_&KeyLow&KeyEnd&LogEnd&BoArr&_) & (hi&lg&ob&old&fr&Hi0&_&_&_&_&_&Bind&Grp&_) &_).
assert(hi=hp)by(unfold Yn in H,Hi0;rewrite H in Hi0;now injection Hi0);subst hi.
destruct(Ym5 input ctxt s0 k r9 _ r9 D Root(reached_root _ _))as(bs0&Bs0&Addr).
pose proof(f_equal globals Eq:globals r9=globals sys)as Gr;rewrite Gr in Bs0,Addr.
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
pose proof(w2n_lt hp)as HpFit.
assert(ArrHp:w2n arr+128<=w2n hp).
{ pose proof Cat as(_&_&_&hq&d0&p0&r0&z0&kb&fl&Dir&_&_&Span&_).
pose proof(proj1 Dir)as Hq;unfold Yn in H,Hq;rewrite H in Hq;injection Hq as<-;lia. }
assert(Spot:forall b len,X b len ->w2n bo<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[|unfold Yds;lia].
pose proof(Low b len I);pose proof(Fit b len I).
split;[lia|split;[|assumption]].
destruct I as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
intros tx Ht;assert(tx=hp)by(unfold Yn in H,Ht;rewrite H in Ht;now injection Ht);subst tx.
split;[|split;[|split]].
- intros b len I;pose proof(Spot b len I);lia.
- intros b len I;pose proof(Spot b len I);unfold YU;lia.
- assert(CacheR:YdM start r9 bs arr)by(change(YdM start(Yj r9)bs arr);rewrite Eq;exact Cache).
destruct(YCe start r9 bs arr M Base Root CacheR)as(w&prev&LiveR).
assert(Live:Yay sys w prev)by(change(Yay(Yj r9)w prev)in LiveR;rewrite Eq in LiveR;exact LiveR);exists w,prev;split;[exact Live|].
destruct Cache as(h1&world&item&H1&_&Wc&_&Gap).
pose proof Live as(h2&H2&_&_&_&W2).
assert(h1=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h1.
assert(h2=hp)by(unfold Yn in H,H2;rewrite H in H2;now injection H2);subst h2.
assert(prev=item).
{ pose proof Wc as(N1& (_&F1) &_&_&R1);pose proof W2 as(N2& (_&F2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite F1 in F2;injection F2 as E.
exact(Yba sys hp hp prev item(YaQ _ _ _ R2)(YaQ _ _ _ R1)(eq_sym E)). }
subst prev;intros b l c0 len Piece I.
destruct(Gap b l Piece)as[Early|(Late&_)].
+pose proof(Spot c0 len I);unfold YU;lia.
+destruct I as[I|(-> & ->)];[|unfold YU,Yds;lia].
pose proof(Clear world item Wc b l Piece Late c0 len I)as Z;unfold YU in*;lia.
- assert(ReadyOld:forall r,List.In r old ->YaB sys hp r)by(intros r I;exact(proj1(proj1 Grp r I))).
intros u Step h1 items O R r J b l c0 len Piece I.
pose proof(Spot c0 len I).
destruct(N.lt_ge_cases(w2n b)(w2n hp))as[Early|Late];[|unfold YU;lia].
destruct(Y6T sys u bs hp hp old Bind ReadyOld Step h1 items O R r J b l Piece Early)as(r0&I0&P0).
destruct I as[I|(-> & ->)].
+pose proof(VRows hp old Bind ReadyOld r0 I0 c0 len b l I P0)as Z;unfold YU in*;lia.
+pose proof(Rows hp old Bind ReadyOld r0 I0 b l P0)as Z;unfold YU,Yds in*;lia.
Qed.
  Theorem Yjl0 input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->Yvc Yk2 b sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->lower<=clock b ->YbR b bo arr pl rows n bs ws ->w2n YG<=w2n ws ->w2n ws+8<=w2n bs ->YLu b bo arr(n2w 0) ->w2n bs+80<=w2n bo ->Yf0S sys lower pl bo/\YNZ sys fin rv bs pl rows n bo arr ws.
Proof.
intros D start U P Rb Pl Entry0 Root0 Run Cut Tb Cat Sw Low Js BsBo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D:base_addr start=n2w sourceBase)as B.
destruct(YYp start b lower M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(Js)as(hx&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof(YhS9 input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB)as RoomB.
pose proof(YgPg Yk2 sys input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB Entry0 Root0)as Band.
destruct(Yhgt input ctxt s0 k b sys fin lower bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry0 Root0 U P Cut Run Cat Sw Low Band RoomB(fun j=>Yhgc Yk2 sys j input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB Entry0 Root0))as(Early& (_&Join&_) &_).
exact(conj Early Join).
Qed.
  Definition Yjl1(start:S)(lower:N)bo arr pl rows n bs c raw rdata stable sdata first sys(fin before mark:S)packet:=YkN start bo pl bs c/\reached QG.entry_call start YaM first/\ YbR first bo arr pl rows n bs c/\ Yl first bo 40=Word raw/\Yl first bo 72=Word stable/\Yl first raw 0=Word rdata/\Yl first stable 0=Word sdata/\ reached YaM first body sys/\Yj sys=Yj first/\ (exists rv,evaluate(body,sys)=(Some(panSem.Return rv),fin)) /\lower<=clock fin/\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark).
Definition Yjl2(arr raw rdata stable sdata:word 64)(b:word 64)(len:N):=Yii raw rdata 16 stable sdata 16 b len/\w2n arr+128<=w2n b.
  Definition Yjl3(start:S)(lower:N):=forall bo arr pl rows n bs c raw rdata stable sdata first sys fin before mark packet,Yjl1 start lower bo arr pl rows n bs c raw rdata stable sdata first sys fin before mark packet ->let V:=Yjl2 arr raw rdata stable sdata in(forall tx,Yn sys tx ->target_clear sys bs tx arr(fun b len=>V b len \/low_region bo arr b len)) -> (forall a:word 64,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n arr-88 ->memory mark a=memory before a) /\ exists h,Yn mark h/\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs mark ->be t=be mark ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals mark)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals mark)(Yag flag)) ->FLOOKUP(globals t)Ybm=FLOOKUP(globals mark)Ybm -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory mark a) ->YjjG V t bs arr/\Ycf V before t/\ (forall top bo0 cat,Yn t top ->YbR t bo0 arr pl rows n bs cat ->(forall c k,V c k ->w2n bo0+88<=w2n c) ->YFj t top bs bo0 arr cat V) /\ (forall top,Yn t top ->YSA t top arr V).
  Definition Yjl4(start:S)(lower:N):=forall bo arr pl rows n bs c raw stable rcs first sys fin rv,YkN start bo pl bs c ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs c ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached YaM first body sys ->Yvc Yk2 first sys ->Yj sys=Yj first ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start fin bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stable rcs fin.
Theorem Yjl5 input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yjl3 start(high+1) ->Yjl4 start(high+1).
Proof.
intros D start U P Seeds Archive bo arr pl rows n bs c raw stable rcs first sys fin rv Places Rb Catf Praw Pst Prcs Path EntryB Frame Run Cut StateF.
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof Places as(b&Rb1&Pl1&Ws&Bs&Sw&Low&Sp&KeyLo&BoLo).
pose proof(YeT start b first(proj1 M)Rb1 Rb)as ->.
pose proof(evaluate_clock _ _ _ _ Run)as TRun.
pose proof(Yas _ _ _ _ Path)as TPath.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
destruct(YjLC input ctxt s0 k sys(high+1)first bs pl rows n bo arr c D U1 P1 Rb Path ltac:(lia)Catf Ws)as(Vec&raw1&rdata&st1&sdata&rcs1&E1&E2&E3&HStable&HArr&Ready).
rewrite Praw in E1;injection E1 as<-;rewrite Pst in E2;injection E2 as<-;rewrite Prcs in E3;injection E3 as<-.
pose proof Ready as(EntryF&hp&Lim&At&Rows&Rcs0).
pose proof At as(Hp&_&SlotR0&SlotS0&FitR0&FitS0&HeadGap&DataGap&RegS&_).
pose proof(proj1 RegS)as LowV.
set(V:=Yii raw rdata 16 stable sdata 16)in*.
assert(HeadS:V stable 24)by(right;right;left;split;reflexivity).
pose proof Catf as(_& (idx&ho&key&log&b1&tab&Js&Sk&_&_&KeyLow&KeyEnd&LogEnd&BoArr&_) &_& (h9&dir9&ps9&rs9&zs9&buf&fl9&_&_&_&_&Buf&_)).
pose proof(f_equal globals Frame:globals sys=globals first)as Gs.
pose proof(f_equal memory Frame:memory sys=memory first)as Ms.
assert(HpS:Yn sys hp)by(unfold Yn in*;rewrite Gs;exact Hp).
assert(Kb:FLOOKUP(globals sys)Ybm=Some(ValWord buf))by(rewrite Gs;exact Buf).
assert(CatS:YbR sys bo arr pl rows n bs c)by exact(Yx6 first sys bo arr pl rows n bs c Mb Frame Catf).
assert(EntryS:YdM start sys bs arr)by(change(YdM start(Yj sys)bs arr);rewrite Frame;exact EntryF).
assert(SlotR:Yan sys bo 40 raw)by(change(Yan(Yj sys)bo 40 raw);rewrite Frame;exact SlotR0).
assert(SlotS:Yan sys bo 72 stable)by(change(Yan(Yj sys)bo 72 stable);rewrite Frame;exact SlotS0).
assert(FitR:YIW sys raw rdata 0 16 hp)by(change(YIW(Yj sys)raw rdata 0 16 hp);rewrite Frame;exact FitR0).
assert(FitS:YIW sys stable sdata 0 16 hp)by(change(YIW(Yj sys)stable sdata 0 16 hp);rewrite Frame;exact FitS0).
assert(Rcs:Yl sys bo 32=Word rcs)by(unfold Yl in*;rewrite Ms;exact Rcs0).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr0).
rewrite Gs,Bs in Bs0;injection Bs0 as<-;rewrite Gs,Sk in Addr0;injection Addr0 as Key0.
rewrite Key0 in KeyEnd.
pose proof(w2n_lt arr)as ArrFit;pose proof(w2n_lt hp)as HpFit.
pose proof FitR as((R1&R2&R3) &RPos&RSz&RHd& (REd&_)).
pose proof FitS as((T1&T2&T3) &SPos&SSz&SHd& (SEd&_)).
destruct(YjkQ first bs pl rows n bo arr c raw stable rdata sdata 0 0 16 16 Vec Praw Pst ltac:(lia) (proj1 FitR0) (proj1 FitS0)eq_refl eq_refl)as(_&_&Under).
specialize(Under buf Buf).
pose proof(LowV raw 24(or_introl(conj eq_refl eq_refl)))as HRaw.
assert(SidesV:YjkH V arr buf).
{ intros b0 len J;split;[|left;exact(Under b0 len(or_introl J))].
destruct J as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
set(W0:=Yjl2 arr raw rdata stable sdata).
assert(ClearT:forall tx,Yn sys tx ->target_clear sys bs tx arr(fun b0 len=>W0 b0 len \/low_region bo arr b0 len)).
{ intros tx Ht.
assert(Full:target_clear sys bs tx arr(fun b0 len=>V b0 len \/low_region bo arr b0 len)).
{ assert(Full0:target_clear first bs tx arr(fun b0 len=>V b0 len \/low_region bo arr b0 len)).
{ refine(Yjkz input ctxt s0 k sys first bo arr pl rows n bs c raw rdata 0 16 stable sdata 0 16 rcs D Root Frame KeyLo ltac:(lia)ltac:(lia)Ready tx _).
unfold Yn in*;rewrite<-Gs;exact Ht. }
destruct Full0 as(F1&F2& (w&p&Lw&F3) &F4).
refine(conj F1(conj F2(conj(ex_intro _ w(ex_intro _ p(conj _ F3)))_))).
- change(Yay(Yj sys)w p);rewrite Frame;exact Lw.
- intros u Au;refine(F4 u(Ych first sys u bs tx _ Au)).
exact(unchanged_account_snapshot first sys bs tx Ms(f_equal memaddrs Frame)(f_equal be Frame)). }
destruct Full as(C1&C2& (w&p&Lw&C3) &C4).
assert(Sub:forall b0 len,W0 b0 len \/low_region bo arr b0 len ->V b0 len \/low_region bo arr b0 len)by(intros b0 len[J|J];[left;exact(proj1 J)|now right]).
split;[intros c0 l J;exact(C1 c0 l(Sub _ _ J))|split;[intros c0 l J;exact(C2 c0 l(Sub _ _ J))|split]].
- exists w,p;split;[exact Lw|intros b0 k0 c0 l Seg J;exact(C3 b0 k0 c0 l Seg(Sub _ _ J))].
- intros u Au h1 old B0 R0 r I0 b0 k0 c0 l Seg J;exact(C4 u Au h1 old B0 R0 r I0 b0 k0 c0 l Seg(Sub _ _ J)). }
  assert(Miss:Yzl sys).
{ intros target Ht launch Rl Keep.
destruct(YU1 input ctxt s0 k sys(high+1)target D Root Ht ltac:(lia)U1 P1)as(b2&Rb2&_&Far).
pose proof(YeT start first b2(proj1 M)Rb Rb2)as<-.
refine(Far _ launch(reached_trans _ _ _ _ _ _ Root Rl)_);rewrite Keep,Ms;reflexivity. }
assert(Link:YcB sys bs).
{ refine(Yj6m input ctxt s0 k first sys(high+1)bs D U1 P1 Rb Path Frame ltac:(lia)_);rewrite Gs;exact Bs. }
assert(Read:Yin sys(Yc0(YhD sys))).
{ intros h0 d0 Hh0 Hd0.
exact(Yj6c input ctxt s0 k first sys(high+1)d0 D U1 P1 Rb Path Frame ltac:(lia)Hd0 h0 d0 Hh0 Hd0). }
assert(Order:forall key0,FLOOKUP(globals sys)Ybm=Some(ValWord key0) ->forall w q,Yay sys w q ->YhB bs key0 q).
{ intros key0 _ w q Lq p l Seg;left.
destruct(placed_cache_at_beacon input ctxt s0 k sys(high+1)D Root ltac:(lia)U1 P1)as(b0&hq&world&base&bo0&item&At0&_&Hq&_&Name&Early0&_&CacheB&_).
pose proof(YeT start first b0(proj1 M)Rb At0)as<-.
rewrite Bs in Name;injection Name as<-.
assert(LB:Yay first w q)by(change(Yay(Yj sys)w q)in Lq;rewrite Frame in Lq;exact Lq).
destruct LB as(h1&_&_&_&_&L1& (_&L2) &_&_&L3);destruct CacheB as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yl in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Yba first h1 hq q item(YaQ first h1 q L3)(YaQ first hq item N3)(eq_sym E))as ->.
exact(Early0 p l Seg). }
assert(SpBs:w2n YG<=w2n bs)by lia.
assert(Jz:YLu first bo arr(n2w 0)).
{ pose proof Vec as(rc&ct&lg&ld&s1&d1& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(cbn;tauto))as(_&_&Zero).
exact(YPv first bo arr pl rows n bs c _ Catf Zero). }
destruct(Yjl0 input ctxt s0 k first sys fin rv(high+1)bs pl rows n bo arr c D U1 P1 Rb Pl1 EntryB Root Run Cut ltac:(lia)Catf Sw Low Jz BoLo)as(Early&Join).
pose proof Join as(before&mark&last&packet&tx9&lg9&bf9&d9&f9&m9&fc9&tb9&stop9&Seen&Out&Inc&_&_&_&_&ArrPk&_).
destruct(Yjky input ctxt s0 k first sys fin high bs pl rows n bo arr c rv(fun b0 len=>W0 b0 len \/low_region bo arr b0 len)D Rb Pl1 Path U P Cut Run CatS EntryS KeyLo Low Miss Seeds Link Read Order ClearT ltac:(intros b0 len[J|(-> &_)];[pose proof(proj2 J);lia|lia])before Seen)as(KeepB&_).
assert(Visit:Yjl1 start(high+1)bo arr pl rows n bs c raw rdata stable sdata first sys fin before mark packet).
{ pose proof(proj1(proj1 FitR0))as W1;pose proof(proj1(proj1 FitS0))as W2.
exact(conj Places(conj Rb(conj Catf(conj Praw(conj Pst(conj W1(conj W2(conj Path(conj Frame(conj(ex_intro _ rv Run)(conj Cut(conj Seen(conj Out Inc))))))))))))). }
destruct(Archive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Visit ClearT)as(LowM&h&Hh&Later).
destruct(Yjku start sys fin rv(high+1)bs pl rows n bo arr c M Base U1 P1 Root Run Cut SpBs Join before mark packet h Seen Out Inc Hh)as(HeapF&DomM&ByteM&Kws&Kba&Kix&Kbk&MemF&PkEnd).
destruct(Later fin HeapF DomM ByteM Kws Kba Kix Kbk MemF)as(ClearF&KeptF&RegionF&CacheC).
destruct HeapF as(top&Ptop&AlT&HTop&Lim2).
assert(HpTop:w2n hp<=w2n top).
{ destruct(Yie body sys fin(w2n hp)rv(YN _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj HpS(conj(N.le_refl _)Lim)))Run)as(top1&Q1&Hi1).
unfold Yn in Ptop;change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord top))in Ptop;rewrite Ptop in Q1;injection Q1 as<-;exact(proj1 Hi1). }
assert(RCap:3<=16)by lia;pose proof RCap as SCap.
pose proof StateF as(((CatF&CacheF&_&ReadF&_) &_) &_).
assert(PkFit:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(LowF:forall a:word 64,w2n bo<=w2n a ->w2n a+8<=(w2n arr-88) ->memory fin a=memory sys a).
{ intros a A1 A2.
refine(eq_trans(MemF a ltac:(lia)_)(eq_trans(LowM a ltac:(lia)A2)(KeepB bo _ a(or_intror(conj eq_refl eq_refl))_))).
- intros E;apply(f_equal w2n)in E;lia.
- unfold YD,Yds;lia. }
assert(StW:forall o,o+8<=24 ->memory fin(stable+n2w o)%w=memory sys(stable+n2w o)%w).
{ intros o Lo;pose proof FitS as(_&_&_&HdS&EdS).
assert(Cw:YD stable 24(stable+n2w o)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt sdata);lia);lia).
exact(eq_trans(KeptF stable 24 _(conj HeadS HStable)Cw)(KeepB stable 24 _(or_introl(conj HeadS HStable))Cw)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(NewF:YSy fin bo raw rdata 0 16 stable sdata 0 16).
{ exists top;split;[exact Ptop|split;[split|split;[split|split]]].
- rewrite Dom;exact(proj1 SlotR).
- pose proof(proj2 SlotR)as E;unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact E.
- rewrite Dom;exact(proj1 SlotS).
- pose proof(proj2 SlotS)as E;unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact E.
- split;[|exact(conj RPos(conj RSz(conj RHd(conj(ltac:(lia):w2n rdata+8*16<=w2n top)Lim2))))].
unfold YeR,Yl in*;rewrite !LowF by(rewrite Yq by lia;lia);auto.
- split;[|exact(conj SPos(conj SSz(conj SHd(conj(ltac:(lia):w2n sdata+8*16<=w2n top)Lim2))))].
unfold YeR,Yl in*;rewrite !StW by lia;auto. }
assert(High88:forall b0 len,V b0 len ->w2n bo+88<=w2n b0/\24<=len).
{ intros b0 len J;split;[exact(LowV b0 len J)|destruct J as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia]. }
destruct(YhVM input ctxt s0 k first sys fin rv(high+1)bs pl rows n bo arr c D Rb Pl1 Root Run Cut U1 P1 Low Early Join CatS)as(_&_&BaseF&_).
assert(RowsF:Yql fin bs bo arr)by exact(YjkT fin bs bo arr ltac:(lia)ltac:(lia)BaseF).
set(L:=fun b0 len=>V b0 len/\w2n b0+len<=w2n arr+128).
assert(RegF:YFj fin top bs bo arr c V).
{ refine(YjkU fin top bs bo arr c(fun b0 len=>L b0 len \/W0 b0 len)V _(YjkO fin top bo arr bs c L W0(YjkN fin top bo arr pl rows n bs c L CatF RowsF Ptop _) (RegionF top bo c Ptop CatF _))).
- intros b0 len J;destruct(proj1(SidesV b0 len J));[left;now split|right;split;assumption].
- intros b0 len(J&E);destruct(High88 b0 len J);auto.
- intros b0 len(J&_);exact(LowV b0 len J). }
split;[|split].
- exists rdata,0,16,sdata,0,16;split;[exact RCap|split;[exact SCap|]].
split;[exact CacheF|exists top;split;[exact Lim2|split;[|split;[exact RowsF|]]]].
+destruct NewF as(t9&P9&A40&A72&Fr&Fs).
assert(t9=top)by(unfold Yn in P9,Ptop;rewrite P9 in Ptop;now injection Ptop);subst t9.
refine(conj Ptop(conj CatF(conj A40(conj A72(conj Fr(conj Fs(conj HeadGap(conj DataGap(conj RegF _))))))))).
intros w q Wt b0 len Seg Hi p l J;destruct(proj1(SidesV p l J))as[J1|J1];[unfold YU;lia|].
exact(CacheC top Ptop w q Wt b0 len Seg Hi p l(conj J J1)).
+unfold Yl in*;rewrite LowF by(rewrite Yq by lia;lia);exact Rcs.
- intros hf Hf Af.
refine(YjjH W0 _ fin bs arr hf Hf _(ex_intro(fun area=>Yin fin(Yc0 area))_ ReadF)ClearF).
intros b0 l(J&Hi);left;exact(conj(proj1(YpX _ _ _ _ _ _ _ _ _ _ b0 l NewF)J)Hi).
- exists buf;split.
+refine(eq_trans(Yao _ _(proj1 builder_key_checks)(body,sys)(YN _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Run)Kb).
+intros b0 len J;exact(SidesV b0 len(proj1(YpX _ _ _ _ _ _ _ _ _ _ b0 len NewF)J)).
Qed.
End Qd3x.
Module Qd3y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qai Qab QQ QG QN QT Qaf Qac QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QbY Qac Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Qd5 Q1L.
Import alist.
Import QdK Qe8 QNp QMn.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QNp QdK QkP QSB QbL QMn QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY Qac QdO Qab QdK Qe8 Qd5 QaQ QT QU QQ Qaf QJ QN QED Qat QiN Qas QG QY Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac QY Qah Qaf Qai QdK QbY Qh5.
Import QPz Qq2 QY9 QcqI.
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
Import Parameters.
Import QdO Qqh QJ Qai Qab QQ QG QN QT Qaf Qac QlO QvG QfA QvP Qb8.
Open Scope N_scope.
Import Qh5.
Import Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QbY Qac Qdc QgI QaM Qab QY6.
Import QIB QaQ.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Qas QJs QkM QbF Qby Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QcG QkY Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 QFu Q5V Q2F Q5s QXz Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Qd5 Q1L.
Import alist.
Import QdK Qe8 QNp QMn.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Q52 Q9D Qd2y QvG Qxs QBb QBc.
Import QkV Qd3n Qd3m Qd2p Qd2m Qd3o QDo QCD QcvZ Qhv Qsj QTi QHx QcJ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qd3q Qd3u Qd3x Qd3p QcvZ.
  Theorem Yjl6 input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yjl3 start(high+1) ->Yjkh start(high+1).
Proof.
intros D start U0 P0 Seeds Clear.
pose proof(Yjl5 input ctxt s0 k high D U0 P0 Seeds Clear)as Beacon.
pose proof(Yjkw input ctxt s0 k high D U0 P0 Seeds)as History.
pose proof(Yvd input ctxt s0 k high D U0 P0 Seeds)as Systems.
destruct(Ycd _ _ _ U0 P0)as(U&P).
set(lower:=high+1)in*.
intros bo arr pl rows n bs cell raw stable rcs first h t Places Rb Cat Praw Pst Prcs Rh Run Rt Tt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yjkj input ctxt s0 k lower first h t bo arr pl rows n bs cell D U P Systems Places Rb Cat Rh Run Tt)as Ct.
pose proof Places as(b0&Rb0&Pl&Ws&Bs&Sw&Low&Sp&KeyLo&BoLo).
pose proof(YeT start b0 first(proj1 M)Rb0 Rb)as ->.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
destruct(YSJ start h M Rh)as(b2&ret&B2&BeaconRun&Site&FrameH&Th&_).
pose proof(YeT start first b2(proj1 M)Rb B2)as<-.
destruct beacon_call_shape as(ShapeB&CallB).
pose proof(evaluate_clock _ _ _ _ Run)as Trun.
  assert(Rcall:reached QG.entry_call start YjF first).
{ rewrite ShapeB in Rb;eapply reached_child;[exact Rb|apply seq_left_run]. }
pose proof(YI _ _ _ _ BeaconRun(path_mapped _ _ _ _ M Rcall))as Mret.
assert(First:exists fin1,ret=set_locals(locals first)fin1/\(count_state start fin1 bo arr pl rows n bs cell ->loop_state start bo arr pl rows n bs cell raw stable rcs fin1)).
{ rewrite CallB in BeaconRun.
destruct(Y1P first ret Yk2(proj1 Mb)BeaconRun)as(ls&rv&fin1&Done& -> &At&EntryB).
exists fin1;split;[reflexivity|intros C1].
refine(Beacon bo arr pl rows n bs cell raw stable rcs first(set_locals ls(dec_clock first))fin1 rv Places Rb Cat Praw Pst Prcs _ EntryB eq_refl Done _ C1).
- rewrite ShapeB,CallB;eapply reached_trans;[|exact At];eapply reached_child;[apply reached_root|apply seq_left_run].
- change(clock(set_locals(locals first)fin1))with(clock fin1)in Th;lia. }
destruct First as(fin1&Eret&L1).
  destruct history_call_is_system as(args&Args).
pose proof Run as Run1;rewrite Args in Run1.
destruct(Y1P h t args(proj1(path_mapped _ _ _ _ M Rh))Run1)as(ls&rv&fin&Done&Et&At&Entry).
assert(Tf:clock t=clock fin)by(rewrite Et;reflexivity).
pose proof(evaluate_clock _ _ _ _ Done)as Tb.
set(sys:=set_locals ls(dec_clock h))in*.
assert(Root:reached QG.entry_call start body sys).
{ eapply reached_trans;[exact Rh|rewrite Args;exact At]. }
pose proof(path_mapped _ _ _ _ M Root)as Msys.
assert(Site1:reached YaM first Yja h).
{ destruct(Yjkf start h M Rh)as(b3&B3&R3).
pose proof(YeT start first b3(proj1 M)Rb B3)as<-;exact R3. }
assert(AtSite:reached YaM first body sys).
{ refine(reached_trans _ _ _ _ _ _ Site1 _);change Yja with(Seq Ygk Yhd);rewrite Args.
eapply reached_trans;[|exact At];eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Origin:QUh.history_cache_origin first h args)by(split;[exact Site1|split;[exact Args|exists ret;exact(conj BeaconRun(conj Th FrameH))]]).
destruct(YjAV input ctxt s0 k first h args sys lower D U P Rb Origin Entry Root ltac:(lia) (YTr sys fin rv(YN _ _(proj1 M)_ _ Root)Done))as(bo0&arr0&pl0&rows0&n0&bs0&c0&Pl0&Ws0&_&_&_&_&_&_&Cat0&StateS).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(c0=cell)by(rewrite Ws in Ws0;injection Ws0 as E;exact(eq_sym E));subst c0.
destruct(Yjkg first bo arr pl rows n bs cell bo0 arr0 rows0 n0 bs0 cell Cat Cat0)as(-> & -> & -> & -> & ->).
change(count_state start sys bo arr pl rows n bs cell)in StateS.
assert(F1:Yj sys=Yj fin1).
{ transitivity(Yj ret);[exact FrameH|rewrite Eret;reflexivity]. }
assert(Mf1:mapped fin1)by(change(mapped(Yj fin1));rewrite<-F1;exact Msys).
assert(C1:count_state start fin1 bo arr pl rows n bs cell)by exact(count_frame start bo arr pl rows n bs cell BoLo KeyLo sys fin1 Msys(eq_sym F1)StateS).
pose proof(Yjkm start bo arr pl rows n bs cell raw stable rcs fin1 sys BoLo KeyLo Mf1 F1 C1(L1 C1))as Ls.
pose proof(History bo arr pl rows n bs cell raw stable rcs first sys fin rv Places Rb Cat Praw Pst Prcs AtSite Done ltac:(lia)StateS Ls)as Lf.
assert(Mfin:mapped fin)by exact(YI _ _ _ _ Done Msys).
assert(Ft:Yj t=Yj fin)by(rewrite Et;reflexivity).
assert(Cf:count_state start fin bo arr pl rows n bs cell).
{ refine(count_frame start bo arr pl rows n bs cell BoLo KeyLo t fin _(eq_sym Ft)Ct).
change(mapped(Yj t));rewrite Ft;exact Mfin. }
exact(Yjkm start bo arr pl rows n bs cell raw stable rcs fin t BoLo KeyLo Mfin Ft Cf Lf).
Qed.
End Qd3y.
Module Qd3z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe QbR Qab QcF QN Qau Qat Qae QcC.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QeF QaJ QaR.
Import QU QnL ProtectedGlobal QQ.
Import pan_commonProps.
Import Qcay.
Import list.
Import Qcaz Qcb0 Qbh QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Class clear_area:=area_piece:word 64->N->Prop.
Definition Yjl7 {ClearZone:clear_area} (bs arr tx:word 64) (item:table_instance):=YihO bs arr item/\ forall p len,area_piece p len ->(88<=w2n p/\16<=len/\w2n p+len<=w2n tx+72) /\ forall c k,YV item c k ->YU p len c k.
Section ClearArea.
Context {ClearZone:clear_area}.
Definition process_cache_exit(start s:S)bs arr tx msg fence first packet:=exists world item(owns:word 64->N->Prop)bytes,owns fence(w2n first-w2n fence) /\ (forall b len,YV item b len ->YU msg 176 b len) /\ owns packet bytes/\96<=bytes/\ Ya1 start world/\Ycm s world bs/\ Yay s world item/\Yjl7 bs arr tx item/\ (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) /\ Y7 s bs tx msg fence first owns.
  Definition Yjl8(tx:word 64) (s:S):= (forall p len,area_piece p len ->88<=w2n p/\16<=len/\w2n p+len<=w2n tx+72) /\ forall w q,Yay s w q ->forall p len,area_piece p len ->forall c k,YV q c k ->YU p len c k.
Lemma Yjl9(start s:S)bs arr tx msg fence first packet:process_cache_exit start s bs arr tx msg fence first packet ->QAm.process_cache_exit start s bs arr tx msg fence first packet.
Proof.
intros(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
exists world,item,owns,bytes;exact(conj Region(conj MsgGap(conj Own(conj End(conj Work(conj Place(conj Live(conj(proj1 Gap)(conj Apart Tables))))))))).
Qed.
  Lemma YjlA(start s:S)bs arr tx msg fence first packet w q:process_cache_exit start s bs arr tx msg fence first packet ->Yay s w q ->forall p len,area_piece p len ->forall c k,YV q c k ->YU p len c k.
Proof.
intros(world&item&owns&bytes&_&_&_&_&_&_&Live& (_&Gap) &_)Other p len Piece.
destruct Live as(h&H&_&_&_&N1& (_&A1) &_&_&R1);destruct Other as(h' &H' &_&_&_&N2& (_&A2) &_&_&R2).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
rewrite N1 in N2;injection N2 as<-;rewrite A1 in A2;injection A2 as Addr.
assert(E:item=q)by exact(Yba s h h item q(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr).
subst q;exact(proj2(Gap p len Piece)).
Qed.
Lemma process_exit_frame(start x y:S)bs arr tx msg fence first packet:Yj y=Yj x ->process_cache_exit start x bs arr tx msg fence first packet ->process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(Ycm(Yj y)world bs);rewrite Frame;exact Place.
- exact(Ypm x y world item Live(f_equal(fun s=>(memory s,globals s))Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
assert(G:Ydn y h owns((os++fs)++ws)).
{ refine(YlZ x y h h _ _ Group0(N.le_refl _) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)_).
intros;exact(f_equal(fun z=>memory z _)Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yj y));rewrite Frame;assumption end end.
Qed.
Theorem process_exit_to_wrapper(start mid post last ret:S)bs arr tx msg fence first packet:mapped post ->Yj post=Yj mid ->Ya post(strlit "out")packet ->evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),last) ->Yj ret=Yj last ->w2n msg+176<=w2n packet ->process_cache_exit start mid bs arr tx msg fence first packet ->YdM start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)as(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
apply(YihX start last ret bs arr Final).
exact(YihS start post last bs arr tx msg fence first world item owns packet bytes _ M Out Room Own End Work Place Live(proj1 Gap)Apart Tables Run).
Qed.
End ClearArea.
End Qd3z.
Module Qd40.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QqA QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QaR.
Import QnY Qa4 QU QnL ProtectedGlobal QavX QQ QZ.
Import pan_commonProps.
Import Qcay QMz Qava.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd3z Qb4b QC3 QbQ.
Local Example collision_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)Yt7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packet_cache_writes(start s t:S)bs arr tx msg fence first packet p rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet -> (p=Ylp \/ (p=Yt7/\empty_word s)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run(world&item&owns&bytes&Guard&MsgGap&Owned&End&Work&Place&Live&Gap&Apart&Tables).
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(YbU k _(YbM k 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(YbU _ _(YbM _ 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[apply YihQ;auto|exact collision_ws]. }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[->Empty]].
{ intros a Bound;refine(YeE1 s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YZQ ->scalar_field[]e).
{ intros d e I;cbn[YZQ List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSJ YZQ s t packet rv Out Empty Fields Run)as(_&Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YZQ List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yq in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:Y7 t bs tx msg fence first owns).
{ refine(YeDq s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h&H&A&Cap&Low&Cache).
all:(pose proof Cache as(_& (_&Slot) &_&Room&Ready);destruct Place as(lo&hi&Min&Forest);pose proof Forest as(tab&_&_&_&_&Eq&Limit&_);unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(Yjd s t h h world item Cache(N.le_refl _)Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YD in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(proj1 Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YU in Sep;lia.
Qed.
End ClearArea.
End Qd40.
Module Qd41.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QcF QN Qau Qat Qae QcC.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD Qml QeF QaR.
Import ProtectedGlobal.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd3z QsP Q4d QZx QaD Qas Qdw Qb3 Qby.
Lemma allocation_active(s:S)bs tx msg fence first(small owns:word 64->N->Prop):YaV s bs tx msg fence first owns -> (forall b len,small b len ->owns b len) ->YaV s bs tx msg fence first small.
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds)Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.
  Theorem packet_cache_seed(start s en:S)bs pl rows n bo arr tx log buf msg fence first packet stop owns:Yow s bs pl rows n bo arr tx log buf msg fence first ->YdM start s bs arr ->Yjl8 tx s ->YaV s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start en bs arr tx msg fence first packet/\ Yow en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(world&item&Gaps&Place&Live&Journal&Group) (h&w&q&Hw&Work&W&_&Gap) (Bounded&Beside)Tables Cover Heap Span Key.
pose proof Live as Entry.
destruct Live as(hp&H&A&Cap&Low&Ready).
pose proof Ready as(Name& (_&Slot) &_&_&R).
destruct W as(Name0& (_&Slot0) &_&_&R0).
rewrite Name in Name0;injection Name0 as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Yba s hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q.
pose proof(YicY s bs pl rows n bo arr tx log _ msg fence first _(allocation_active s bs tx msg fence first _ owns Tables Cover)Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold Yn in Before,H;rewrite Before in H;injection H as<-.
pose proof Tables as(top&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in Ptr;rewrite Before in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap(N.le_refl _)Key Ready Place ltac:(lia))as(_&NewPlace).
assert(NewLive:Yay en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yjd s en packet stop world item Ready(proj1 Bounds)Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(Yl7 s packet world item Low Ready b len Reg);unfold YD in Cell;lia. }
set(base:=YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(Ycyh s en bs tx msg fence first packet stop base Protected Before After Align ltac:(lia)Bs Ts D B Keep)as More.
split.
- exists world,item,(Yai base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj(or_intror(conj eq_refl eq_refl))(conj _(conj Work(conj NewPlace(conj NewLive(conj _(conj _(Yzj en bs tx msg fence first _ More)))))))).
+lia.
+split;[intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto|].
intros p len Piece;split;[exact(Bounded p len Piece)|].
exact(Beside world item Entry p len Piece).
+intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(Yl7 s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply Yzj.
exact(allocation_active en bs tx msg fence first base _ More(fun b len Own=>or_introl Own)).
Qed.
Import QYW.
Lemma creation_cache_frame(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yj y=Yj x ->Yow x bs pl rows n bo arr tx log buf msg fence first ->Yow y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame(world&item&Gaps&Place&Live&Journal&Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal(YhE x y bs tx msg fence first _ Frame Group))))).
- change(Ycm(Yj y)world bs);rewrite Frame;exact Place.
- exact(Ypm x y world item Live(f_equal(fun s=>(memory s,globals s))Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
Qed.
Lemma allocation_heap_frame(s x y:S)packet stop:table_heap_frame s x packet stop ->Yj y=Yj x ->table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yj y));rewrite E;assumption end end.
Qed.
End ClearArea.
End Qd41.
Module Qd42.
Import QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qas QZ QU Qdv Qb3 Qmv QQ Qel QbB QvP Qac QJ QkY QN QG Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR.
Import alignment.
Import HostMemory.
Import QZR QeF QyK QsP Qd3z Qd40.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU QbB QvP Qb3r QaR Qb3 Qel Qas Qt5 Qk3 QaQ Qby QJ QZ Qh5 QaH QaU QQ Qac QkS Qb5.
Open Scope N_scope.
Import Qcho Qd3z Qcb0 QavW QcbJ QBI Qxd Qd41.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) -> (forall p z,reached Ycq en p z ->YbC z log) ->wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->Yow en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->process_cache_exit start mid bs arr tx msg fence first packet.
Definition creation_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall route last packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Yd9 route msg packet ->reached QG.entry_call start Yd9 route ->evaluate(Yd9,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) -> (forall key,List.In key Yr3 ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybk entry Yd9 route ->registered route ->Yow route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Definition wrapper_cache_children site ls ret val:=Yir0 start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yow site bs pl rows n bo arr tx log buf msg fence first ->YdM start entry bs arr ->Yjl8 tx entry -> (sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\ (ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).
  Definition YjlB site ls ret val:=Yir0 start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yow site bs pl rows n bo arr tx log buf msg fence first ->YdM start entry bs arr ->Yjl8 tx entry ->exists packet,val=ValWord packet/\process_cache_exit start ret bs arr tx msg fence first packet).
Theorem wrapper_children_cache site ls ret val:mapped start ->wrapper_cache_children site ls ret val ->YjlB site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache Ready.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache Ready)as(Process&Create).
destruct Layout as(Named&Region&Cell&Low&_&_&_&_&Cat).
assert(Visit:reached QG.entry_call start Ybk s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YzA s ret val(proj1 Ms)Run)as(packet& -> &Hp&_).
assert(Origin:forall p en,reached Ybk s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(Yihx s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Heap&Keys&Globals&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cache Ready Tables(fun b len Own=>or_introl(or_introl Own))Heap Span(Globals(strlit "ws")ltac:(unfold Yr3;cbn;tauto)))as(Placed&ColdCache).
exists packet;split;[reflexivity|].
destruct Low as[->|Low].
- apply(process_exit_frame start last ret bs arr tx msg fence first packet Frame).
exact(Create eq_refl route last packet stop(Origin _ _ To)AtRoute End ltac:(lia)Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(YeDy route last packet msg(proj1 Mr)Out Msg(YczF route last msg ptr _ Msg Target Low End)End)as(en&mid&frame&post&Inside&Body&EnFrame&Message&ResultAt&Post&Bind&Result).
pose proof(YaP _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
apply(process_exit_frame start last ret bs arr tx msg fence first packet Frame).
refine(packet_cache_writes start post last bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr ResultAt)Bind Room(or_introl eq_refl)Result(process_exit_frame start mid post bs arr tx msg fence first packet Post _)).
assert(Names:forall p z,reached Ycq en p z ->YbC z log).
{ intros p z R.
exact(Yl8 Ybk s _ z log(proj1 Ms)ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(Yj en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _(or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names(Origin _ _(reached_trans _ _ _ _ _ _ To Inside)) (reached_trans _ _ _ _ _ _ AtRoute Inside)Body ltac:(lia)Message Room Span(allocation_heap_frame s route en packet stop Heap EnFrame)_(YgR route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init) (creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache) (process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(Yj en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End ClearArea.
End Qd42.
Module Qd43.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QeR Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcXM Qlb QcZw Qas Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QTb QcD Qml QsP Qd3z QnY Qhe QQF.
Import Parameters.
Section Interval.
Variables(s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses(H:Yn s hp) (End:Yn t top) (Al:aligned 3 top) (Grow:w2n hp<=w2n top<=w2n Yy) (Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yay s world item ->Ycm s world bs ->w2n bs<=w2n hp ->Yay t world item/\Ycm t world bs.
Proof.
intros W Keep(h&Ptr&A&Cap&Low&Ready) (lo&hi&Min&Forest)Bound.
pose proof(Ydo s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low(YA4 s t hp top world item Ready(proj1 Grow)Dom Byte W Keep))))).
- pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Ready as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Variables(pl rows n bo arr log buf:word 64).
Hypotheses(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")) (TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")) (Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Lemma owning_interval(owns:word 64->N->Prop)world item:Y7 s bs tx msg fence first(YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&Layout)(q&os&fs&ws&Target).
pose proof(Ydo s hp h H(proj1 Layout))as ->.
pose proof(Ydo s hp q H(proj1 Target))as ->.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&B&T&W&G&_).
pose proof Target as(_&_&_&_&_&_&_&_&_&_&B' &T' &W' &G' &_).
assert(E:old=os/\fresh=fs/\warm=ws).
{ split;[|split].
- refine(Yxk s hp hp bs _ _ _ B B' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(Yxk s hp hp tx _ _ _ T T' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(Yxk s hp hp msg _ _ _ W W' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YKF s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C) (YuH s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(YiZd s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.
Import Qe5.
Theorem packet_interval(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop)world:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 s bs tx msg fence first other ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Y7 t bs tx msg fence first other/\ Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More(w&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&_&Slot& (_&Eq) &_&Room&_).
rewrite Name in Slot;injection Slot as<-.
pose proof Group as(h0&_&_&_&Ptr0&_&_&BT&TF&FM&MF&FH&_).
pose proof(Ydo s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New&P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ world item Group Tables)))))))).
Qed.
End ClearArea.
End Qd43.
Module Qd44.
Import QcaS QcZw Qev Qb5 QcG Qra.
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
Import QCi QbfL Qxd QDs QbnU Qas Qci Qag Qca Qaw QcK Qan Qap QaG Qah Qce QhB QQ Qf5 QXv QdI Qaf Qaq QJ Qfb QoQ QY QN QG Qj9 Qra.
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
Import QCi Qxd QbfG QDs QbfI Qas QT Qag Qca QcK Qil Qap QiK QaG Qah QQ Qac QjF QdI Qaf Qaq QJ Qfb Qsv QoQ QY QN QG Qj9.
Open Scope N_scope.
Import QkF QiM Qat Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qd43 QZ Qb43 Qw2 Qml Qas Qb5 Q0T Qd3z QsP Qk3 QaR QcG.
Section Dispatch.
Variables(bo arr pl rows n bs cell msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache(start:S) (s:S):= (Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\ Yow s bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start s bs arr tx msg fence first packet.
Theorem dispatch_cache_writer input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=live_child_cache start in reached QG.entry_call start prologue p ->YF p child ->YH child ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YWO Reg p lower(strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(ws&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:YgZ en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yaa _ _ _ D)as Base.
assert(Pure:Yg8 Yia=true)by(vm_compute;reflexivity).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Yia,en)Hit Pure _ _ Run(Y3f r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(Ygy4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws Ptr End Align Span Dom Byte(All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto)) (All(strlit "ws")ltac:(cbn;tauto))W Mem Tables Cold Cache)as(Group&New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0&q0&_&_&_&_&Own).
refine(proj2(Yeoh en y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp top(w2n ws) (YnU w0 q0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) (or_introl(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)) (path_mapped _ _ _ _ M Hit) (conj Own Registered)Ptr End Align Span Le ltac:(lia)ltac:(lia)_ Dom Byte Mem)).
intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(Yao(strlit "bal_accounts")Yht _(Yia,en)C _ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Yia,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End ClearArea.
End Qd44.
Module Qd45.
Import Qad QaQ.
Import alignment.
Import Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qaa Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY ProtectedGlobal QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd3z QsP Qas Qby.
Import QcHl QnY QcD Qaa QZ.
Lemma live_placed_message_write(s t:S)bs hp top world item msg i:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) -> (forall b len,YV item b len ->YU msg 176 b len) ->Yay s world item ->Ycm s world bs ->Yay t world item/\Ycm t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap(h&Ptr&_&_&Low&Ready) (lo&hi&Min&Forest).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Ready as(_& (_&Slot) &_&Earlier&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yjd s t hp top world item Ready(proj1 Span)W D B _).
intros b len a Reg Cell;apply Keep.
+pose proof(Yl7 s hp world item Low Ready b len Reg);unfold YD in Cell;lia.
+intros E;apply(f_equal w2n)in E;unfold YD in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.
Theorem packet_cache_message_write(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet i:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->i<=168 ->i<>152 ->i<>160 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep(world&item&Gaps&Place&Live&Journal&Group) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep(fun b len Seg=>proj2(proj2(Gaps b len Seg)))Live Place)as(New&P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep MsgGap L Placed)as(NewQ&PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(Yhpo s t bs tx msg fence first _ hp top i Off AA AK Group(or_introl(or_intror(conj eq_refl eq_refl)))H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Yhpo s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End ClearArea.
End Qd45.
Module Qd46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import ProtectedGlobal.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd3z QsP QZx Qas Qby.
Import Qx7.
Lemma live_placed_at_open(s t:S)bs hp top world item:table_heap_frame s t hp top ->w2n bs<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yay s world item ->Ycm s world bs ->Yay t world item/\Ycm t world bs.
Proof.
intros Frame Bound W(h&Ptr&A&Cap&Low&Ready)Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s t hp top hp bs world item Frame(N.le_refl _)W Ready Place Bound)as(New&Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yjd s t hp top world item Ready(proj1 Bounds)W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(Yl7 s hp world item Low Ready b len Reg);unfold YD in Cell;lia.
Qed.
Theorem packet_cache_open(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W(world&item&Gaps&Place&Live&Journal&Group) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia)W Live Place)as(New&P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(YuI s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(YuI s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End ClearArea.
End Qd46.
Module Qd47.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qp9 Qau QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QaE QiN QdO QcG Qab QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ QcD Qml QnY Qhe Qhr Qd44 Qd3z Qe5 Qcw Qag Qdv QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t -> ((p=commit/\YbC s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Ycg 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
assert(Q:Ycg 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YD b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
assert(Sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YD b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\ YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\ forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(Yfr6 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(Yie p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yn in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yjd s t h top w item Ready Grow(Yao _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YuG s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YD in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg);lia. }
split;[split;[exact(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End ClearArea.
End Qd47.
Module Qd48.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QQ QN QT Qap.
Open Scope N_scope.
Import QcG Qaj QbN4 Qab QaU Qaq QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YhpX:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeU(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Import Qcb6 Qd46 Qd44 Q0T Qd3z Qca QdI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd47 QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\ exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\ Ycg 20 owns sender/\Ycg 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet -> (forall s,reached move en commit s ->YbC s log) ->YbW bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YRq u v bs tx msg fence first _ h top Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\YbC u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower b u v key value D Start U P(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yihg en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 YhpX)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 YhpX)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet -> (forall s,reached prologue p commit s ->YbC s log) ->YbW bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YWO Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(reached_trans _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(reached_trans _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End ClearArea.
End Qd48.
Module Qd49.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qas QZ QT QcK Qil Qaa Qap QiK Qbk QaG QQ Qac Qbr Qek Q44 QJ QcHd Qab Qcb4 Q7P QcG QkY QcHe QcHf QN Qae Qby.
Open Scope N_scope.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qd44 Qd48 Qw2 QbM2 Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Definition transfer_fields(s:S)msg tx fence frame owns:=commit_rows s tx fence/\Yl s frame 112=Word msg/\ (exists src,Yl s msg 16=Word src/\Ycg 20 owns src) /\ (exists dst,Yl s msg 32=Word dst/\Ycg 20 owns dst).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma transfer_fields_move(p:S)child lower:mapped p ->YF p child ->YH child ->Live p ->transfer_fields p msg tx fence child owns ->move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr(RegP& (world&item&_&_&_&_&Tables) &_) (Rows&LinkP& (src&From&QS) &dst&Dst&QD)site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycr p child 112 Mp Fr ltac:(lia)eq_refl)).
destruct(Yhpa p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(_&Sender&Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(Ydb4 p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(YRq p en bs tx msg fence first _ h h Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))F Rows).
Qed.
Lemma transfer_fields_launch(post launch p:S)hp child:Live post ->table_heap_frame post launch hp hp ->Yj p=Yj launch ->Yl p child 112=Yl post child 112 ->transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros(_& (world&item&_&_&_&_&Tables) &_)HF Eq Link(Rows&Msg& (src&From&QS) &dst&Dst&QD).
pose proof Tables as(h&_&_&_&Ptr&_&_&_&_&_&MF&FH&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(Yj p)tx fence);rewrite Eq.
exact(YRq post launch bs tx msg fence first _ hp hp Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->Yl p msg off=Yl post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>Yl z msg off)Eq:Yl p msg off=Yl launch msg off).
unfold Yl;apply(table_older_words _ _ _ _ HF);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End ClearArea.
End Qd49.
Module Qd4A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QsQ QcK Qaa Qap QaG Qht QaV QQ QaH Qdg Qgk QAi Qac Qaq QJ QaU QbK QtS QfO QkY QfF QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDG Qd45 Qcb9 Qd49 QsP Qd3z Qd44.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Definition depth_data(s:S):= (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA s msg) /\ (Yow s bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start s bs arr tx msg fence first packet) /\ transfer_fields s msg tx fence ev addresses.
Lemma depth_data_live(s:S):depth_data s ->live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s/\ transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX) &_) &Cache&Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
Lemma depth_data_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(proj1 Gr)as(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros;apply Keep;[assumption|lia]).
split.
- exact(YIH s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Ms Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl)Dom Byte W).
- split.
+refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+refine(YwO s t bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold Yl;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite Yq in E by lia;lia|rewrite Yq by lia;lia].
Qed.
Theorem depth_data_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->depth_data en ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_data call ->depth_data y) ->depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yez Ya4 en depth_data Ya4).
{ refine(Yhhg en ev msg depth_data M A R C(proj1(proj2(proj2(proj2 Seed)))) (fun s t=>depth_data_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(Ybz Ya4 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_data_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End ClearArea.
End Qd4A.
Module Qd4B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw3 Qaj Qab Qaq Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qb4S Qd4A QcDR Qcb9 Qd45 QG Qap Qaa QcK QY.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_data_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_data_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yzw f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YepW x z f args body ls rt r P lower YuS account_leaf 5 M _ _ _ Non(YepY f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as((Gr&Ix) & (Cold&Cache) &Fields).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
+exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End ClearArea.
End Qd4B.
Module Qd4C.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qau QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Q2G Qab QJX QJs Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ QcD Qml QnY Qhe Qhr Qd44 Qd3z Qe5 Qcw Qag QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau Qae Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU Qae.
Import Qd4A Qd49 Qcb9 Q2G Qa9 Qap Qad Qd4B QcbA Qb4Y.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Theorem mark_data(s t:S)side row dst key value ret:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->List.In row(YCi side) -> (match side with Some false=>record_offset row<>32/\row<>Yxp|_=>True end) ->Yl s(YM9 side bs tx msg)(record_offset row)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post(((Tables&Cat) &Ix) & ((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) & ((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
destruct(Post R(fun _ _ O=>or_introl O)(conj(conj Full Cat)Ix))as((New&Catalog) &Sep).
destruct(Yihl s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep&High).
split;[split;[exact(conj(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof New as(top&_&_&_&After&Aligned&Limit&_).
destruct(Yie(Yh guestFn_htab_set)s t(w2n h)ret(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(top' &Pt&Grow&_).
unfold Yn in After;rewrite After in Pt;injection Pt as<-.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Span).
intros a Low HighA;apply(Keep(n2w 88)(w2n bs+80-88));[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(Yjd s t h top w item Ready Grow(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
- assert(Tx:forall j,j+8<=72 ->Yl t tx j=Yl s tx j).
{ intros j J;unfold Yl;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->Yl t msg j=Yl s msg j).
{ intros j J;unfold Yl;apply(Keep fence(w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
+split.
*exact(Yihj s t bs tx msg fence first R side row dst key value ret Full Member ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Storage(Tx 32 ltac:(lia))).
*pose proof New as(top&_&_&_&After&_);exists top;split;[exact After|].
apply(YRg t bs tx msg fence first R bound top New After).
exact(Yihk s t bs tx msg fence first R bound side row dst key value ret Full Member ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Acct(Tx 16 ltac:(lia))).
+split.
*unfold Yl;rewrite High;[exact Link|].
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*rewrite(Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End ClearArea.
End Qd4C.
Module Qd4D.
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
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QaQ QiN QdO QcG Qab QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qd44 Qd3z QbM2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QaD Qae Qb3 Qas QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae.
Import Qd4A Qd49 Qcb9 Qa9 Qap Qd4B.
Import extra.
Import QaT Qat QhA QbKy Qd4C QcbC QaJ QcbD QLH.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_body_data(call z:S)dst actual v: (forall b len,base b len ->owns b len) ->YH ev ->mapped call ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->YAt call msg dst ->Ycg 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed(Bind&Free) (Fit&Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z None(Build_record_table 152 20 24 4)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)I Bind D K V Eval _ Seed).
intros R Inc((Old&Cat) &Sep).
assert(Strong:forall hp row,Yn call hp ->Ybl call hp row ->Yo row=dst ->YaB call hp row).
{ intros hp row Ptr Ready Name;apply(Yiho call hp row Ready);now rewrite Name. }
assert(Q:Ycg 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(Yihm call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual(n2w 1)v R(conj Old Cat)Sep ltac:(apply Inc,Sub;left;left;left;left;auto)ltac:(apply Inc,Sub;left;left;right;auto)ltac:(apply Inc,Sub;left;right;auto)Bind Strong Q M D K V Eval)as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix).
Qed.
End Storage.
End ClearArea.
End Qd4D.
Module Qd4E.
Import QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QZa QaV Qbf Qaj Qdb Qdx QbK QZJ Qch Qap QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QbI QG QN QT QdV Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QaR QkY QfA Qig QFM Q4m Qb3x QcK QdF Qb12 Qmv Qae QyU Qb3y Qbf QbRb QT QHK Qw3 QbI QaG QQ Qac QJ Qaj Qdx QN Ql3 Qak.
Import extra.
Local Opaque evaluate Yi.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import Qd4A Qcb9 Qd45 QRj Qd3z QaU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Definition dispatch_phase(en:S) (R:word 64->N->Prop)site f x:= (R=owns/\Y5c site f=true) \/ (exists key top mid,R=Yai owns key top/\YPE site f=true/\ reached YaN en YlD mid/\reached YlD mid site x/\ Ya mid(strlit "daddr")key/\aligned 3 key/\w2n key+24<=w2n top/\Yfoa mid ev msg).
Theorem phased_dispatch_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaN,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaN en YBa gate ->P gate ->Yfoc gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase en R site f x ->Yzw f=true ->f<>strlit "memcpy" ->YJ site f args ->reached YaN en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms((Gr&Ix) & (Cold&Cache) &Fields)hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
split.
- exact(Yene s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YwO s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaN en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) -> (forall q,extra q=true ->Yez root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeoa q)(fun q f=>outside_copy f&&mark q f)root=true ->Yez root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YeoG root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRn _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRm en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRt _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YtE s t _ _(ev+n2w i)%w scratchStart Ms(YdQ s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(YdQ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YejW x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia)_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 Mx) (YbS1 x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yh0 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YUW x _ _ _ _ _ ev _(proj1 Mx)Cur(Y1L ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(Ybz YaN en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yez YaN en P YBa).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1 Prior)))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YeoE s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia)_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y4d s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1 Prior)))Ptr Top(YmB _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_&Cat) &Sep) &Rest);exact(conj(conj(conj Expanded Cat)Sep)Rest). }
assert(Copied:Yfoa mid ev msg).
{ exact(Yfod s mid ev msg bs tx fence first h owns(proj1(proj1(proj1 Prior)))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached YlD mid site x ->YPE site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid YlD(fun _=>false)YPE(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as(((Rt&Cat) &Sep) &Rest).
exact(conj(conj(conj(Yen last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:Yez YaN en P YaN).
{ refine(Check owns en YaN copy_leaf Y5c Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End ClearArea.
End Qd4E.
Module Qd4F.
Import QbL2 QFM Qcu QaG Qbr Qw3 QbKw QbL4 QRx QEs Qb40 QRj Qd4E Qig Qaca QbL1 Qd4D Qaq.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qd44 Qd3z Qag QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QG QT QN QU QQ QJ Qr5 Qcd Qaq QaH QfF QkY QcK QkM Qak QdF QfO Qht QaD QfA Qb3 Qas QZ Qac QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU.
Import Qd4A Qd49 Qcb9 Qa9 Qap Qd4B QDI Qaq QcbA Qb4Y Qa0 Qbm.
Import extra.
Import Qdt QaT Qat QhA QDI Qa0 Qbm Qag QbKy QbKv Qd4C.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem code_mark_data x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&_).
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some false) (Build_record_table 40 52 56 8)dst actual(n2w 1)v Mx Rec Sub ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(split;discriminate)Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(YfoP start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R(fun b len Own=>Inc b len(Sub b len Own))M At KeyAt En Eval Flow Scan)).
Qed.
Theorem address_mark_data x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=QhA.Yt1 \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros Sub Rec M Cases(key&Name&Fit&Query)En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg in scan call ->scan z).
{ intros R Inc scan((Old&Cat) &Sep).
assert(Q:Ycg 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(YfoJ x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R(fun b len Own=>Inc b len(Sub b len Own))M Cases(ex_intro _ key(conj Name Q))En Eval Flow(conj(conj Old Cat)Sep))as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix). }
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some false) (Build_record_table 8 20 24 32)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)ltac:(split;discriminate)Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some true)YaL dst actual(n2w 1)v M Rec Sub ltac:(apply in_or_app;right;now left)I Slot D K V Eval Post Seed).
Qed.
Theorem read_phase_query(en u a:S)q f args p ls rt tab:mapped en ->YF en ev ->YH ev ->Yl en ev 112=Word msg ->Ytl en msg bs ->dispatch_phase msg addresses ev en owns q f u -> (forall b len,base b len ->owns b len) ->Yzw f=true ->f<>strlit "compute_jumpdests" ->YJ q f args ->reached YaN en q u ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(YlP tab)a -> (tab=QhA.Yt1 \/tab=block_reads) ->exists key,Ya a(strlit "addr")key/\Ycg 20 owns key.
Proof.
intros M A Rec Link Cells[(_&Outer)|(key&top&mid&Ext&Mark&Path&At&Word&Al&Size&_)]Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(Ycr en ev _ M Rec);[lia|reflexivity]).
pose proof(Yfoh en u ev msg bs q f args(proj1 M)A Dom Link Cells V Here)as Cold.
change(Yeoe q=false)in Cold;unfold Y5c in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:Y19 q=true)by(destruct(Y19 q);auto;discriminate).
destruct(YfoM en u a ev msg bs q f args p ls rt tab(proj1 M)A Dom Link Cells V Here Primary Enter Inside Read)as(key&Named&Lo&Hi).
exists key;split;[exact Named|refine(YfoI bs key owns _ Lo Hi)].
apply Sub;left;apply Ylb.
- rewrite Ext;exists key;exact(Yfow mid u a q f args p ls rt key top addresses tab(proj1(path_mapped _ _ _ _ M Path))Al Size Word At Writer Mark Here Enter Inside Read).
Qed.
Theorem warm_phase_data(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yzw(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->reached YaN en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfox q _ args W Outer Here eq_refl). }
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfov q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfou q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(YfoY mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)T K Val Exec Old _ _).
+assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfob mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot).
+rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(Ytv key top addresses Al Size)].
Qed.
End Storage.
End ClearArea.
End Qd4F.
Module Qd4G.
Import QfF Qaj.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qd44 Qd3z Qcw Qag QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import Qd4A Qd49 Qd43 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_data input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End ClearArea.
End Qd4G.
Module Qd4H.
Import Qaq.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas QcC QcF Qat Qa0 Qau QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QZ QaQ QaR QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QJX QJs QxM Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ QcD Qml QnY Qhe Qd44 Qd3z Qe5 QbM2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK Qazf Qb45 QkM QfK Qba Qeu Qak QdF QaR QfO QaD Qau Qae QfA Qb3 Qas Qaa QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qau Qat QaT Qae QxM QcF QbE QcC.
Import Qd4A Qd49 Qcb9 Qazf Qb45 Qba Q2G Qa9 Qap QKM Qd4B Q2H QDI Qaq Qbo Qc7.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem storage_data(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W(((Tables&Cat) &Ix) & ((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) & ((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
set(key:=YE bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:Yaj bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(YeZX s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M(conj Full Cat) (or_intror(conj eq_refl(conj eq_refl Size)))Low ltac:(lia) (or_introl O)G D B W). }
destruct Frame as(New&NewCat).
split.
- split.
+exact(conj(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)NewCat).
+refine(Yeoj s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Ord Size G D B W).
exact(conj(Yen s bs tx msg fence first owns _ Sub Tables)Cat).
- split.
+destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:Yay t w item).
{ exists h;split;[unfold Yn;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(Yjd s t h h w item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Reg C;apply W;unfold YD in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(proj1 Gap b len Seg);[left|right];lia]. }
split.
*exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
*exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
+split.
*split.
-- refine(YFx s t tx fence Storage D ltac:(now rewrite G)_);intros;apply W;right;lia.
-- exists bound;split;[unfold Yn;now rewrite G|].
apply(YYF s t tx bound Acct D B).
++unfold Yl;apply W;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
++intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ fs _ Bind Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Avoid).
assert(Same:q=r).
{ apply(Yba s h bound q r Rq(YaQ s bound r Ready)).
change(Yl s tx 16=Word(Yo q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
*assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->Yl t a j=Yl s a j).
{ intros;unfold Yl;apply W;right;rewrite Yq by lia;lia. }
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite(Eq ev 112 ltac:(lia)ltac:(lia)),(Eq msg 16 ltac:(lia)ltac:(lia)),(Eq msg 32 ltac:(lia)ltac:(lia));auto.
Qed.
Definition read_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_data_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->read_set_sites lower body call ->account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.
End ClearArea.
End Qd4H.
Module Qd4I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS Qae Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd4A Qcb9 Qd45 Qln Qig Qaq Qap QZ Qby.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap(en x z:S)site args body ls rt r:mapped en ->YgY en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaN en site x ->YJ site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVY x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(YIH call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YwO call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End ClearArea.
End Qd4I.
Module Qd4J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY Qa4 QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qadk QH4 Qdg QaG Qai Qap Qa4 ProtectedGlobal QU QG QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qd3z Qaw7 QcHl.
Local Definition handler_cache_keys:=map strlit["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem matched_cache_return(start h t:S)lower child msg rv bs arr tx fence first packet:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->process_cache_exit start h bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place& (hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables).
destruct(YeFC start h t lower child msg rv handler_cache_keys handler_cache_keys_ok M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 h t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yjd h t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Yl7 h hp world item Low Ready b len Reg)as Fit.
unfold YD in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhpo h t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End ClearArea.
End Qd4J.
Module Qd4K.
Import QRU QyU QEs QRx Qd4D QKM Qd4F QhA Qd4G Qd4H QaD Qas Qaz Qd4B Qd4I QBU Qgk Qln Qaw QbL Qaa QcK Qd4E Qv7 QCX Qcu Qak Qag Qaq Qd4A QtS QfO Qht QsQ QJ Qch Ql4 Qig QVV Qw2 Qd49 Qd44 Qd48 Qdv.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qa4 QU QxH Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr Ql4 QH4 Qij QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QkS QQa QtS QfO QkY QbL QfF QY QS6 QN QG Qae Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd46 Qd41 Qd3z.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Qd4J Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma child_cache_same(s t:S):owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte((Group&Cat) &Cold&Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl)Cold Cache).
Qed.
Lemma live_child_older:owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "ws"::Ysi) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem((Group&Cat) &Cold&Cache).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr(Keys _(or_introl eq_refl))Cold Cache).
Qed.
Lemma fields_same(s t:S)frame:live_child_cache s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_& (world&item&_&_&_&_&Group) &_).
exact(Yihq s t bs tx msg fence first frame owns _ Group(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))).
Qed.
Definition prepared_cache_sites(post:S) (frame:word 64):= (forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Done finish).
Lemma live_child_frame(x y:S):Yj y=Yj x ->live_child_cache x ->live_child_cache y.
Proof.
intros Frame(Reg&Cold&Cache).
exact(conj(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg) (conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold) (process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.
Theorem prepared_post_return(Post:S->Prop)input ctxt s0 k post last frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower prepared post msg packet -> (forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live_child_cache post ->transfer_fields post msg tx fence frame owns -> (forall x y,Yj y=Yj x ->Post x ->Post y) -> (forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev(Reg&Cold&Cache)Fields PostFrame DriveSite.
destruct(Ycd _ _ _ U P)as(U' &P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(Yfnj input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D)as Step.
rewrite<-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL) (process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(reached_trans _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(YaP _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(YkC en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeE4 en mid frame rec rv hp(strlit "ws"::Ysi)ltac:(vm_compute;reflexivity)ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm) (process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
refine(Yii5 live_child_cache live_child_frame(live_child_older Owned Room)en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:YF u frame).
{ unfold YF;rewrite(f_equal(@globals 64 _)Same:globals u=globals en);exact EvEn. }
assert(Slot:Yl u frame 112=Yl post frame 112).
{ exact(eq_trans(f_equal(fun z=>Yl z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns post launch u h frame(conj Reg(conj Cold Cache))HF(eq_trans Same In)Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u frame lower(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier(reached_trans _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u lower D Eq U P(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site)O(fun z0 R=>JournalAt z0(reached_trans _ _ _ _ _ _ AtStart(reached_trans _ _ _ _ _ _ Site R)))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u frame lower D)as StepDispatch.
rewrite<-Eq in StepDispatch.
pose proof(StepDispatch(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
refine(Yiha live_child_cache u z r lower _(path_mapped _ _ _ _ Me Site)LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+intros x y Mx(Gl&Dom&Byte&Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+assert(Tlaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(Ycj,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact Name).
pose proof(Yiht input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite<-Eq in Emit.
refine(Emit U P Seeds Tlaunch(reached_trans _ _ _ _ _ _ Root Visit)Evx Curx(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site) (eq_trans Same In)Body Finished ltac:(lia)_ _).
*intros y((Group&_) &_).
destruct Group as(hp&os&fs&ws0&Ptr&Align&High&_);exists hp;auto.
*intros x y hp top Mx Framed Keys(Registered&ColdX&CacheX).
split.
-- refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
Qed.
Theorem prepared_cache_return input ctxt s0 k post last frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower prepared post msg packet -> (forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return(fun x=>Done x)input ctxt s0 k post last frame D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)Sites).
Qed.
Definition prepared_data(s:S)frame(raised:bool):=live_child_cache s/\(raised=false ->transfer_fields s msg tx fence frame owns).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Definition depth_cache_sites(after:S) (frame:word 64):= (forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->Data frame call ->Data frame y) /\ (forall depth en,reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->YF en frame ->Data frame en ->Ytl en msg bs/\ forall gate,reached YaN en YBa gate ->Data frame gate ->Yfoc gate frame msg).
Lemma depth_cache_return input ctxt s0 k(after depth finish:S)frame raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached YaA after Ya4 depth ->Yx depth=Yx after ->evaluate(Ya4,depth)=(YdZ raised v,finish) ->lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan depth -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order(Auth&Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:Yah(YdZ raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)as(G&Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns depth finish _ M Ev Rec Cells(conj Scan0(conj(proj2 L)F))Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(Yd2Q depth x frame msg te site(proj1 M)Ev Dom(proj1(proj2 F))Env Zero Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient&Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
Definition child_cache_sites(after last:S) (frame:word 64):=depth_cache_sites after frame/\ (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->prepared_cache_sites post frame) /\ (forall handler done,reached YaA after Yle handler ->evaluate(Yle,handler)=(Some(panSem.Return(ValWord frame)),done) ->lower<=clock done ->Ya handler(strlit "msg")msg ->YF handler frame ->Yfnr after handler msg ->~YCo handler -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->live_child_cache handler ->forall depth finish v,reached YaA after Ya4 depth ->Yx depth=Yx after ->mapped depth ->YF depth frame ->YH frame ->Yer frame ->Data frame depth ->evaluate(Ya4,depth)=(YdZ true v,finish) ->lower<=clock finish ->Yj handler=Yj finish -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->Done done).
Theorem child_cache_return input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower YaA after msg packet -> (forall z,reached YaA after(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Yl after frame 112=Word msg ->mapped after ->Ya after(strlit "msg")msg ->YF after frame ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT(DepthSite&PreparedSites&HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)Cut Ac Owned Room Ev Live Inputs(PreparedSites post To Ev Ac Live)). }
destruct(Yfns after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same after post Owned Room Ma Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)Initial).
+exact(fields_same after post frame Initial Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(YvO start after depth en lower frame _ M0 _ Up Pp(reached_trans _ _ _ _ _ _ Root Prep)_ Layout0 To Eq Hit _).
- rewrite Init;exact(Qaw.Yaa _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold YbW in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early(proj1(proj2(proj2(proj2 Geo))))U P BA(proj2(proj2(proj2(proj2 Geo))))AB BT Layout0 Active Md Depth Eq Body ltac:(lia) (child_cache_same after depth Owned Room Ma Eq Dom Byte Initial) (fields_same after depth frame Initial Eq Dom Byte Fields)Region(Yz2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)Order DepthSite)as(Gf&Ff).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(YCo handler))as[Yes|No].
*destruct(Ycd _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet M _ Up Sp(reached_trans _ _ _ _ _ _ Root Entry)_ Rec L N Yes Handler(proj2(proj2 Current))).
-- rewrite Init;exact(Yaa _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
*assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd8I depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact Active|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia)N L SavedBank No Auth Current depth finish v Depth Eq Md _ Rec _ _ Body ltac:(lia)Same Order).
-- unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(Yz2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit) (conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)) (fields_same after depth frame Initial Eq Dom Byte Fields))).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same finish post Owned Room(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbH _ _ _ _ At)|rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
refine(fields_same finish post frame Gf Same _ _(Ff eq_refl)).
-- rewrite Df,Dom;exact(YbH _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End ClearArea.
End Qd4K.
Module Qd4L.
Import Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6g Qlx QbQ QaG QQ QaH Qay Qab Qlj QtD Qb6c QcG Qm2 QN Qao Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap Qao Qay QgQ.
Import HostMemory.
Import Qd4K Qd44 Qhr Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma cache_root_finish(s t:S):mapped s ->evaluate(YoO,s)=(None,t) ->G s ->G t.
Proof.
intros M Run(Reg&Cold&Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YO6 _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap(Keys(strlit "ws")eq_refl)Cold Cache).
Qed.
Theorem ordinary_cache_active(s t:S)rv:mapped s ->G s ->(~YB2 s ->~YCI s ->Done t) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(Yaz YA driver s)as(k&Work).
destruct(classic(YB2 s))as[Stopped|More].
{ destruct(proj2(Yew3 s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root(Same s ep E Initial))))). }
destruct(classic(YCI s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(YewH s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body(Re&Cold&Cache).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yvn en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(YhJ en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame(Yao _ _(proj1 ws_pointer_after_init) (YnY,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
End Driver.
End ClearArea.
End Qd4L.
Module Qd4M.
Import QcdL QcTc Qte QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6g QQ QaH Qb4 Qab Qlj Qb6c QcG QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp Qb7 QaP Qa3 QbS QaC Qaf Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qhr Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_sites(s:S) := (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a -> (Ya b(strlit "go")(n2w 0) /\Done b) \/G b) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~(Ye6 a op/\Ycs a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YyB G s a b lower ->Yd4 G s a lower ->G a ->G b).
Theorem ordinary_cache_return(s t:S)rv:mapped s ->G s ->(~YB2 s ->~YCI s ->ordinary_cache_sites s) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish&Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,Yj y=Yj x ->Done x ->Done y)by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(Yi1C G(fun x=>Done x)s t rv lower Lf Gf Init(proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Yfo _ On0)as(w&_&_&Pos);lia. }
destruct(YiR0 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:Yd4 G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
+split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(YikJ s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(Ye6 a op/\Ycs a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YhJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End ClearArea.
End Qd4M.
Module Qd4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QN Qau Qat.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY Qa4 ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qap Qa4 ProtectedGlobal QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qd3z Qas QT Qdv QUD QzU QQ QJ QcWo QcSl Qb9T QcG QN Qau Qcp.
Open Scope N_scope.
Import alignment.
Import Qb9S Qb50 Qup QZM.
Local Example restore_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
  Definition cache_journal_clear(s:S) (bs arr tx log:word 64) :=forall world item,Yay s world item ->Ycm s world bs ->forall b len,YV item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->YGC s tx log b len.
Theorem restore_process_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yav s ->YbW bs tx log bo arr floor ->YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&Cache&Gap&Apart&Tables).
pose proof(YbU(strlit "ws")_(YbM(strlit "ws")9)_ restore_ws s t _(proj1 M)Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Y6t s t _ Run)as(last&W&_& ->).
destruct(YNj s last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YXP s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_& (_&_&_&Grow) &Reserve&Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top&_&_&_&Ht&At&Ct&_).
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yne s h hp H Ptr)as Eq;subst h.
destruct(Grow(w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1&P1&Le&_).
pose proof(Yne last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YD b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len(fun _=>False)L Size _(QcSl.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(Yne s ht hp Ph Ptr);lia. }
pose proof Ready as(_& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last(empty_locals last)bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 s last world bs lo hi(Yo item)Forest Eq Room).
intros a L U;apply(Below world(w2n bs-w2n world));unfold YD;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(Yjd s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(Yl7 s hp world item Low Ready b len Reg)as(L&Size&Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+exact(Below b len a L Size Early Cell).
+destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(Yf2b s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)Live Tables O(Clear world item Cache Place b len Seg Up Late)ltac:(intros;contradiction)ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len(fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(Yne s ht hp Ph Ptr);lia.
Qed.
End ClearArea.
End Qd4N.
Module Qd4O.
Import QRV QcKv Qe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qau Qat.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import Qag ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qap ProtectedGlobal Qag QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qd3z Qas QT Qdv QUD QzU QQ QJ QcWo QcSl Qb9T QcG QN Qau Qcp.
Open Scope N_scope.
Import alignment.
Import Qb50 Qup QZM.
Import Qd4N Qbmi Qd41 QsP Qhr.
Theorem restore_ordinary_cache_clear(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yav s ->YbW bs tx log bo arr floor ->YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->Yow s bs pl rows n bo arr tx log buf msg fence first ->cache_journal_clear t bs arr tx log/\ (forall w q,Yay s w q ->Yay t w q) /\ Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit(world&item&Gaps&Place&Cache&Sep&Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log/\ (forall w q,Yay s w q ->Yay t w q) /\ Yow t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C&W&Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w&next&owns&bytes&_&_&_&_&_&Loc&Curr&_).
pose proof(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_state_restore,s) (proj1 M)eq_refl _ _ Run)as Ws.
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Curr as(_top&_&_&_&_&Key&_).
pose proof Ready as(Key0& (_&Slot) &_&Room&_).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(Y6t s t _ Run)as(last&W&_& ->).
destruct(YNj s last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YXP s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&Reserve&Pass).
assert(Same:item=next).
{ apply(descriptor_same s(empty_locals last)w item next Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold YbW in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
rewrite(Yne s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yl(empty_locals last)b i=Yl s b i).
{ intros b i L U;unfold Yl.
refine(proj2(Pass w(w2n bs-w2n w) (fun _=>False)_ _ _(QcSl.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior w(w2n bs-w2n w)Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(Yne s ht hp Ph Ptr);lia.
- unfold YD;rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(Yi2O s last bs pl rows n bo arr tx log buf address msg fence first _ b len(YXP s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Tables(or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late)Pass count i h row0 J I Slot0 Hp(Yv5(empty_locals last)last h row0 eq_refl Ready0)Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last(empty_locals last)bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.
Theorem restore_ordinary_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yav s ->YbW bs tx log bo arr floor ->YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->Yow s bs pl rows n bo arr tx log buf msg fence first ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.
End ClearArea.
End Qd4O.
Module Qd4P.
Import Qte QcdJ Qaq QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QQ QaH Qb4 Qab Qlj QcG Qm2 QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qdz QsB QfD Qgl QKF Qd4M.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_branches(s:S) := (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a -> (forall q args x body ls rt v z,reached Qdz.epilogue_call a q x ->YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yj call=Yj a ->G call ->G z) /\ (forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->G ep ->G b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~(Ye6 a op/\Ycs a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YyB G s a b lower ->Yd4 G s a lower ->G a ->G b).
Lemma ordinary_cache_split(s:S):mapped s ->ordinary_cache_branches s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M(Branches&Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore&Child).
destruct(YeuV a b D E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(YikE a ep G lower(proj1 Ma) (live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)Restore Epi Time Ga)as Ge.
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- left;split;[exact(YbMy ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep b(YI _ _ _ _ Epi Ma)Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.
End ClearArea.
End Qd4P.
Module Qd4Q.
Import QZ QcdJ QfJ QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QQ QaH Qab Qlj QcG Qm2 QN Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qdz Qd4M Qas QT Qdv QQ Qac QJ Qe9 QcSm QcSj QcSk Qne QcG QN Qak Qcp.
Open Scope N_scope.
Import alignment.
Import Qd4O Qd4N Qd4P QcWo.
Import QRV Qhe Qe9 Qae QsP QcD QcdI Qd41 Qd3z QcWr.
Import ListNotations.
Lemma cache_clear_same(x y:S)bs arr tx log:Yj y=Yj x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:Ycm x w bs).
{ change(Ycm(Yj x)w bs);rewrite<-E;exact Place. }
pose proof(Ypm y x w row Live(f_equal(fun s=>(memory s,globals s)) (eq_sym E)) (f_equal(@memaddrs 64 _) (eq_sym E))(f_equal(@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)E).
assert(M:memory y=memory x)by exact(f_equal(@memory 64 _)E).
unfold Yl in Slot,NotTx;unfold Yn in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp(Yv5 y x hp r(eq_sym E)Ready)NotTx).
Qed.
Lemma epilogue_cache_clear(start a ep:S)bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:mapped a ->Yav a ->YbW bs tx log bo arr floor ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->YAP a dir(w2n tx) ->Yow a bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start a bs arr tx msg fence first packet ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->cache_journal_clear ep bs arr tx log/\(forall w q,Yay a w q ->Yay ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(YikE a ep(fun x=>cache_journal_clear x bs arr tx log/\ forall w q,Yay a w q ->Yay x w q)0(proj1 M)_ _ Epi(N.le_0_l _) (conj(proj1(YikD a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E(C&Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(Ypm x y w q(Keep w q L) (f_equal(fun s=>(memory s,globals s))E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same(Clear&Keep).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
destruct(YikF a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)as(Links&_&_&address&prior&Live&Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior Mx Links Bounds Live Floor Clear Ev(process_exit_frame start a call bs arr tx msg fence first packet Same Exit) (creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C&Transfer&_).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.
End ClearArea.
End Qd4Q.
Module Qd4R.
Import Qae Qd3z Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V QPs Qcs FrameIterationWork QbQ Qap QaG QbP QaV QQ Qrv Qka Qac Qaq QJ QaU Qab Qaj QcSR Qlj QcG QN QT5 QoD QcI.
Import Q9h Qfz SiteTracker Qzp QSA Qbxf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QG QT Q7Q.
Import extra.
Import Qd4K Qd3z Qd44 Qhr Qd46 Qag Qby.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qd4M Qjx.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep(x y:S)hp:mapped x ->Yn x hp ->memaddrs y=memaddrs x ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->Yetp x y ->step x y.
Proof.
intros M H Dom Byte Ws(Keys&Words) (Re&Cold&Cache).
pose proof(proj1 Re)as(top&os&fs&warm&Ptr&Al&Max&_).
assert(Eq:hp=top)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.
Lemma ordinary_scratch_step(p:prog 64)(x y en:S)o:mapped en ->reached Qcs.finish_body en p x ->Yetp x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&_).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(Yao _ _(proj1 ws_pointer_after_init) (p,x) (proj1 Mx) (proj1(Yaf _ _(proj1 ws_pointer_after_init)Qcs.finish_body en p x(proj1 M)eq_refl At))_ _ E).
Qed.
Definition ordinary_finish_writers(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YB9 f with|finish_other=>step call z|finish_stack|finish_copy=>G call ->YRC x f args|_=>True end.
Theorem ordinary_finish_effects(en z:S)r:mapped en ->empty_word en -> (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) ->ordinary_finish_writers en ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry(kid&rec&parent&Active&Cur&Par&Fk&Fp)Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcs.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qfz.Yyn Qcs.finish_body en P Qcs.finish_body).
{ refine(Yeu6 Qcs.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx HostMemory.HostMemory)E)|exact(f_equal(@memaddrs 64 HostMemory.HostMemory)E)|exact(f_equal(@be 64 HostMemory.HostMemory)E)].
- intros k e K x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
split.
2:{ destruct(YfQo en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(Yse _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yec9]in H;destruct(Ykr de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YZD _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YdhM _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YEB _ _ _ _ _ _ _ Write).
rewrite(Yd9U x de k ev dst Off Ev Dst);cbn;split;[apply(Yrv ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YRC x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YB9 f)eqn:Kind.
- left;unfold YRC;rewrite Kind;exact Logic.I.
- left;unfold YRC;rewrite Kind;exact(YfQo en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhHF f Kind)in Here;exact(Yfsf en x site args Lex Here).
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body(set_locals ls(dec_clock x))y en o M Inside(Yeu1 x y f args body ls rt o Mx(Yse _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.
End ClearArea.
End Qd4R.
Module Qd4S.
Import QFo Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbjW QbjV QbjX QbRb QZ QT QU Qaa Qap Qbk QaG QaV QQ Qzh Qac QJ QaU Qaj QFo QcG QY Qae Qby Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdT QMd Qd4R Qd44 Qd46.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_publications(entry:S):=forall x fin hp len v,reached(Yh guestFn_create_finish)entry(Yh guestFn_set_code)x ->Y0r bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yav x ->G x ->G fin.
Theorem ordinary_deposit(entry last:S)child r:mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yi0u entry bs tx msg fence first child/\Yav entry/\ordinary_publications entry) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm&key&Ch&Ms&Cell&Above&Held) &Links&Publish).
destruct(YgqK entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(YgqM c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YW6 entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgqJ entry c x child _ Fee Gl High)as(_&Keep).
unfold Yl in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:Y0r bs tx msg fence first x).
{ destruct(Yi0t entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YHm entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (YtH entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links) (conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yx last=Yx y)by(rewrite<-Back;exact(f_equal(@Yx _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room y last top(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbk.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YikN entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(YhJ entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End ClearArea.
End Qd4S.
Module Qd4T.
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
Import QQ QaH Qab Qlj QcG QkS QN Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qd4M QaD Qas QT Qdv Qb3 QUD QzU QQ QJ Qe9 QcSm QcSj QcSk Qne QcG QkS QN Qadn Qcp.
Open Scope N_scope.
Import alignment.
Import Qd4O Qd4N Qd4P QcWo.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition replay_data(call:S):=Yav call/\YAP call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\ exists address,Yks call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem ordinary_replay_call(call z:S)v:mapped call -> (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbW bs tx log bo arr floor ->evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->G call -> (FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCx call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call(empty_locals call)eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links&Limit&Clear&address&Live).
destruct Gc as(R&Cold&Cache).
split.
+pose proof(YiO7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
destruct(Y6t call z _ Ev)as(last&W&_& ->).
destruct(YiO5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)as(addr&prior&Seed&Steps).
apply(YgR last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YiNx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+destruct Live as(prior&Live&Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.
End ClearArea.
End Qd4T.
Module Qd4U.
Import Qao Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD Qml.
Import QnY Qa4 QU ProtectedGlobal QQ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qap Qa4 ProtectedGlobal QU QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qd3z Qas QT QQ QJ QcWo QcG QN Qau Qae.
Open Scope N_scope.
Import alignment.
Import QbZ Qup.
Import Qd4N Qbmi Qd41 QsP QbEB QjU Qb2 Qe5.
Theorem ordinary_access_cache(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s h child ac sk ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run(world&item&Gaps&Place&Cache&Sep&Tables) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Loc&Live&Gap&Apart&Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=YnU w q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(Yaz YA(Yh guestFn_rollback_child_access)s)as(k&Eff).
destruct(YfRA s t bs tx msg fence first X child h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_&New&Keep&_).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(Yi6 s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(YfRA s t bs tx msg fence first Both child h ac sk rv k M Ch Fr Access Links All(or_introl Bs)(or_introl Tx)(or_introl Msg)Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cache as(hp&Ptr&Al&Max&Low&Ready).
assert(Current:Yay t w q).
{ exists hp;split;[unfold Yn;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(Yjd s t hp hp w q Ready(N.le_refl _) (Keys _)Dom Byte _)))).
intros b len a C A;exact(Keep b len a(or_intror C)A). }
assert(Placed:Ycm t w bs).
{ destruct Place as(lo&hi&Minimum&Forest).
exists lo,hi;split;[exact Minimum|].
apply(YgFK s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj(or_intror Region)(conj MsgGap(conj(or_intror Owned) (conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe&O);exact(conj Safe(or_intror O)).
Qed.
End ClearArea.
End Qd4U.
Module Qd4V.
Import Qae Qd3z Qad Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V Qcs FrameIterationWork QbQ Qap QaG QaV QQ Qka QJ Qab QcSR Qlj QcG QN.
Import SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QG QT QU Q7Q QdF.
Import extra.
Import Qd4K Qd3z Qd44 Qd46 Qby.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qd4M Qjx QT QpT QU QcK QbQ Qap Qaks Qakt Qam QaG QaV QQ QU4 Qka QdF QbX QJ Q7Q QcG Q98 QazI QN QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import Qd4R.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case(call:S):=exists len cap,Ya call(strlit "n")len/\ eval call(Ybc(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0/\w2n len<=w2n cap.
Lemma ordinary_retdata(x z:S)args body ls rt r ev:mapped x ->YF x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->evaluate(body,call)=(r,z) ->Yah r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow(Reg&Cold&Cache).
destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YIA call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YF6 x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ypj(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QzW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfI val Shape)as(len& ->).
destruct(YcD x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yrv ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y9C call z ev empty rv Arg Ev Empty Run)as(Gl&W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room call z hp M Ptr Dom Byte _ _(conj Reg(conj Cold Cache))).
*now rewrite Gl.
*split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+destruct(YEV call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _(ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(Qaru.Ye2v x _ _ ls rt(proj1 M)Enter)as(src&size&Args&_&N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(YdfO call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydef call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydeb hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;now rewrite Keys,FLOOKUP_UPDATE|unfold top,Ydeb,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
*refine(YhJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
*refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.
End ClearArea.
End Qd4V.
Module Qd4W.
Import Qd3z Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V QPs Qcs FrameIterationWork QbQ Qap QaG QbP QaV QQ Qac Qaq QJ Qab QcSR Qlj QcG QN.
Import SiteTracker Qzp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QG QT QU QCR Q7Q Q7V QdF QQW.
Import extra.
Import Qd4K Qd3z Qd44 Qd46 Qby.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qd4M Qjx Qd4R Qd4V.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other(f:funname) (args:list(exp 64)) (call z:S) :=if bool_decide(f=strlit "set_retdata")then args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YKQ(memory call)child 168 264/\YKQ(memory call)child 176 272) ->step call z else if bool_decide(f=strlit "incorporate_child_on_success")then forall parent,YF call parent ->YH parent ->~YeuH call parent ->step call z else step call z.
Definition ordinary_heavy_writers(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YB9 f with|finish_other=>ordinary_other f args call z|finish_stack|finish_copy=>G call ->YRC x f args|_=>True end.
Theorem ordinary_writers_from_heavy(en:S):mapped en ->empty_word en -> (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) ->ordinary_heavy_writers en ->ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty(kid&rec&parent&HeadActive&Cur&Par&Fk&Fp)Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(YB9 f);try exact Site.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(YfQo en x site kid rec parent(proj1 M)HeadActive Cur Par Fk Fp Lex)as(ev&Active&Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x z args body ls rt r ev Mx Active Placed(Yse _ _ _ _ _ At Empty)Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcD x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room _ call z en _ M Inside(Yeu8 call z child rv Mx Ch Ac St Body)Body).
*exact(Site Different).
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(YcD x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(YeuH call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room _ call z en _ M Inside(proj1(YeuI call z ev rv Mx Active Placed Zero Body))Body).
Qed.
End Driver.
End ClearArea.
End Qd4W.
Module Qd4X.
Import QkD QfL Qcp Qyd Qd4S QcKb QKg Qd4T Qdv Qas QaD Qb3 Qd4U QcdX QcXP Qb2 QcK Qbp Qa3 Qaq QdF.
Import Q2V QPs Qzp SiteTracker QcST QCR QQW.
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
Import QaD QfL Qup Qas QZ QU Qdv QjO Qcs FrameIterationWork Qa3 QaV QaP QQ QaH Qac QJ Qab QcWv QkD QcX2 Qlj Qne QhK QgQ QcQq QfI QcG QN Qcp.
Import QG Qb3 QcXB Q5F Qap Qby QaG QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QqG QcXO Qtd QXe Q4s QR9 Qbxf.
Local Opaque guestAst.
Import Qd4W Qd4V Qd44 QSY.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with(pub:S->Prop)(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YB9 f=finish_other ->f<>strlit "set_retdata" ->if bool_decide(f=strlit "rollback_child_access")then(~exists kid,Ya call(strlit "child")kid/\YKQ(memory call)kid 168 264/\YKQ(memory call)kid 176 272) ->G call ->YfH dir(w2n arr+128) (w2n tx)owns call/\ (forall kid,YF en kid ->Ybi call kid msg)else if bool_decide(f=strlit "incorporate_child_on_success")then forall ev,YF call ev ->YH ev ->~YeuH call ev ->G call ->G z else if bool_decide(f=strlit "state_restore")then G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data bo arr pl rows n bs msg tx log buf dir fence first call else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) -> (forall kid rec,YF en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yi0y en bs tx msg fence first kid rec) /\ Yav en/\pub call.
Definition ordinary_row_writers:=ordinary_rows_with(ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_rows_resolve(pub:S->Prop) (en:S):mapped en ->ordinary_rows_with pub en -> (forall call,reached Qcs.finish_body en(Yh guestFn_create_finish)call ->pub call ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec&Links&Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit(YdIo site _ args x _ ls rt Here Enter)).
Qed.
Definition ordinary_parent_layout(fin:S)child rec parent prev:=YGz fin child rec parent prev/\Yl fin parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yl mid parent 216=panSem.Word(n2w 0)).
Lemma ordinary_writers_from_rows fin child rec parent prev: (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet ->ordinary_parent_layout fin child rec parent prev ->ordinary_row_writers fin ->ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room(Facts&Zero&Creation)Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(YB9 f)eqn:Kind;try exact Logic.I.
- pose proof(YhHD _ Kind)as Name;subst f;intros _;unfold YRC;rewrite Kind.
destruct(Yg6j fin x site args rec parent prev hp ew H1 H3 H5 H7 H11(or_introl Zero)H10 H9 H15 H16 H17 H31 H32(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)H34 H35 Lex Here)as(Parent&_&Write).
exists parent;auto.
- pose proof(YhHE _ Kind)as Name;subst f;intros _;unfold YRC;rewrite Kind.
exact(Yeu3 x z args body ls rt r(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))Enter Eval End(Yg6R fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(YiZi f Allow Kind Other No)as Light.
unfold YiZh in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
destruct(YfQo fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call z ev r Mx(Base _ _(or_intror(conj eq_refl eq_refl)))Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record&Links&Publish).
destruct(Yi0z fin x site args rec child bs tx msg fence first _ ls rt(proj1 Mx)H3 H2(Record child rec H2 H3)Lex Here Enter)as(Child&Key).
change(YF x child)in Child;unfold YF in Active,Child.
rewrite Active in Child;injection Child as<-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind&pm&Tag&Field&_).
destruct(Yi0x fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)as(_&_&Frame&_).
exact(Ycc fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
destruct(YcD x z(strlit "state_restore")args body ls rt r(proj1 Mx)restore_quiet Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_state_restore)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room call z rv Mx Base Bounds Eval Live(Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,Ya call(strlit "child")kid/\YKQ(memory call)kid 168 264/\YKQ(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit&Links).
destruct(YiZq fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)as(Ch&_&h&ac&sk&Access&_).
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
destruct(YcD x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg&Cold&Cache).
split.
- exact(YikO call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch H6 Access(Links child H2)Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv Mx Ch H6 Access(Links child H2)Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral(len&room&Arg&Read&NZ&Fits).
destruct(YfQo fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
pose proof(YiZo fin x site args rec parent ev H1 H3 H5 H7 Zero H31(fun ds a T E R=>proj1(H32 ds a T E R))Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
rewrite(QSY.YWg call ev 216 _ Mx Placed Active ltac:(cbn;auto)Empty)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End ClearArea.
End Qd4X.
Module Qd4Y.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QsP Qd3z QnY Qhe.
Import Parameters.
Import Qcdh QcDi QbZ Qcdf.
Lemma success_cache_kept(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,YikT s bs a ->memory t a=memory s a) ->Ycb s t bs tx msg fence first ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof(Ydo s hp h H Ptr)as ->.
assert(New:Yay t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low(Yjd s t hp top world item Old(proj1 Grow)W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:Ycm t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End ClearArea.
End Qd4Y.
Module Qd4Z.
Import QeU QcWu QeR QazI.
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
Import Qbt QbOs QT QU QcK Qmt Qap QaG QbRp QaV QdF Qaq QJ Qne QcG QN SiteTracker Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcQr.
Import extra.
Import SourceSemantics.
Import QaD QfL QbZ Qas QbQ QhV QTe QkM Qaz QaT Qcdg Qd4Y QfJ QsP Qd3z Qhr Qb5.
Import QbBN QbBP QcG QaJ Qat QG QN QJ Qac Qaq SiteTracker QU QcK Qap QaQ QT.
Open Scope N_scope.
Import QbAX Qbq QaG Qmt Qag QRk QbBQ Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf71).
Local Example YfCR:arena_check Yf72 success=true/\ forallb(fun key=>forallb(Qag.entry_ok key merge_allow)(functions guestAst) &&Qag.keeps_key key merge_allow success)YfCB=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcWu QcXM QkD QcWv Qtd QhD QbP QeU QazI QkM.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma ordinary_success(start en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:YGz en child rec parent prev -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->lreach(Yh guestFn_finish_child)en site x ->YJ site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YbK call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav call ->YfH dir(w2n arr+128) (w2n tx)owns call ->forall ev,YF x ev -> (YH ev ->YiYI bs tx msg fence first x ev) -> (forall previous,Y3R msg x[(ev,previous)]) ->Yow call bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start call bs arr tx msg fence first packet ->YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yow z bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_&_&_&ew&_&_&_&_&_&M&Ev&Cur&_&Slot&_&Placed&Low&High&_&_&_&_&_&_&_&Emp&_).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(Yse _ _ _ _ _(Y8 _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydt).
{ destruct(Yg7t en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg7u en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YW2 en ds P);exact Ev.
- split;[unfold Ya;rewrite(YW2 en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch&Actual& ->).
unfold YF in Actual,Active;rewrite Actual in Active;injection Active as<-.
destruct Here as(_& <-).
destruct(YcD x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yff x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya0 call x bs tx msg fence first eq_refl _(Yen call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yu6 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YIA call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydt x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Yf73 success call z hp _(proj1 YfCR)Mx H Al Lim Body Logic.I)as(top&Stop&Align&Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YikV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 YfCR)key Inc)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qag.Yao key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(YiZe call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent Mx L(proj1 R) (proj2 R)Reads Stop Align Grow Keys Dom Byte(fun a A=>Keep a(or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet H Stop Align Grow Dom Byte(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))_(fun a A=>Keep a(or_intror A))_ Cold Exit).
+exact(Yao _ _(proj1 ws_pointer_after_init) (success,call) (proj1 Mx)eq_refl _ _ Body).
+refine(Y3x call z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp top old fresh warm _ Stop Align Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
*destruct L as(Ptr&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Yhe;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
*intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.
End ClearArea.
End Qd4Z.
Module Qd4a.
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
Import Qbsw Qbh4 Qup Qas QZ QT QjO Qcs Qaa Qap QaG QQ QJ Qab QcX3 Q9o Q5F QN Qa2 QlS Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRb QZ QT Qaa Qap QaG QQ QJ QcG QlS Qae Qby Qcp.
Import Q60 QcX8 Qcdz.
Import Qce0 Q9b QkD QcXJ Qbmi QcD Qd3z QfJ Qhr Qb5 ProtectedGlobal Qag QjO Qev.
Lemma returned_merge_inputs(start en sn mid last:T)parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YF en child ->YH child ->Y5t en child ->Yav en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs) ->evaluate(Qcs.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YgS en bs tx msg fence first target) ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->process_cache_exit start en bs arr tx msg fence first packet ->YfH dir(w2n arr+128) (w2n tx)owns en -> (forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) -> (forall w q,Yay t w q ->Yay en w q) ->forall previous,Y3R msg t[(parent,previous)]) -> (forall previous,Y3R msg mid[(parent,previous)]) /\ Yav mid/\YfH dir(w2n arr+128) (w2n tx)owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(Yikr start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller&Below&Band&High).
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal(@globals _ _)Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w&item&region&bytes&_&_&_&_&Space&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&Key& (_&Slot) &_&RoomW&_).
pose proof Curr as(_&_&_&_&_&Key0&_).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(YcH,sn)(proj1 Ms)eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as<-.
assert(Same:item=row).
{ apply(descriptor_same en mid w item row Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&EqTab&Limit&_).
unfold Yl in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yl mid b i=Yl en b i).
{ intros b i L U;unfold Yl;apply(Below w Space);rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(YiJY en sn mid M Eq Exec)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_&_&Byte&_).
refine(YPz dir tx(w2n arr+128)owns en mid M Read _ Dom(eq_trans Byte(f_equal(@be _ _)Eq))_ _ Band).
+intros h H;destruct(proj1 Reg)as(h0&_&_&_&P&_&Max&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Ptr&G&_).
exists top;auto.
+rewrite<-Gl;refine(Yao(strlit "bal_accounts")Yht _(YcH,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
+rewrite<-Gl;refine(Yao(Yag false)Yht _(YcH,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
Qed.
End ClearArea.
End Qd4a.
Module Qd4b.
Import QcdS Q6Z QcWr QkD QcXK QcXS QbRn Qbk QNU Qd4X QfL Qcp Qd4S Qd4T Qdv Qas QaD Qd4U Qb2 QcK Qbp Qa3 Qaq.
Import Q2V SiteTracker QcST.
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
Import QaD QfL Qup Qas QZ Qdv QjO Qcs FrameIterationWork Qa3 QaP QQ QaH Qac QJ Qab QcWv QkD Qlj Qne QcKc QhK QgQ QcQq QfI QfJ QcG QN Qcp.
Import QcXB Qap Qby QaG QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QqG Qtd.
Local Opaque guestAst.
Import Qd4W Qd4V Qd44.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcde Q60 Qd4Z QcWu QfJ Qas QaD Qaz Qcdl QcWv Qcdm Qcdn Qbh4 Qd4a Qcdz Qd3z QcD.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma child_rows_at_entry en child rec parent prev result last:evaluate(Qcs.finish_body,en)=(result,last) ->lower+1<=clock last ->YfH dir(w2n arr+128) (w2n tx)owns en ->YbW bs tx log bo arr floor ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first en -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->YGz en child rec parent prev ->Yi10 en bs tx msg fence first ->Y5t en child ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->Yav en ->Ybi en child msg ->YiYK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower -> (forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) -> (forall w q,Yay t w q ->Yay en w q) ->forall previous,Y3R msg t[(parent,previous)]) ->process_cache_exit start en bs arr tx msg fence first packet ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs) -> (forall site x args ls,lreach Qcs.finish_body en site x ->YJ site(strlit "state_restore")args ->replay_data bo arr pl rows n bs msg tx log buf dir fence first(set_locals ls(dec_clock x))) ->ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&_).
pose proof(Y8 _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbk.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:YfH dir(w2n arr+128) (w2n tx)owns x/\Ybi x child msg).
{ destruct(Yg7q en x site args Lex Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
2:{ exact(conj(YiZZ dir tx _ owns en ds M X Byte Mem Keys Covered) (YoC en ds child msg Mem Child)). }
pose proof(YiZt en x site args child Active Lex Here Arm)as Fail.
destruct(Yg7r en x site args Lex Here Arm)as(sn&mid&ds&v&At&Eq&Ch&Run&_&Mem&_&Keys& -> &_).
assert(Failed:Yl mid child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite<-Mem;exact Fail. }
assert(After:YfH dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfQd sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6Z.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(Yo8 _ _ _ _ en sn Eq Covered) (YoC en sn child msg(f_equal memory Eq)Child)). }
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(YikS en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia)At Eq K Zero(eq_trans Ch Active)Run Failed).
- pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fr&_).
exact(proj2(YikM en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns M Bounds Links Child Fr Seed Sizes Covered Eq K(eq_trans Ch Active)Dirty Run)). }
destruct After as(C&L).
split;[|exact(YoC mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
refine(YiZZ dir tx _ owns mid _(YI _ _ _ _ Run Sn)X _ Mem Keys C).
rewrite Byte,(QNU.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym Eq)). }
split;[exact(Yo8 _ _ _ _ x call eq_refl(proj1 Site))|].
intros kid A;unfold YF in A;rewrite Active in A;injection A as<-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en(fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&Cur&_&ReadParent&_).
assert(Prefix:forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yl mid kid 160=panSem.Word(n2w 0)) -> (forall previous,Y3R msg mid[(parent,previous)]) /\ Yav mid/\YfH dir(w2n arr+128) (w2n tx)owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfQd sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6Z.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(Ycc en sn Eq Links)(Yo8 _ _ _ _ en sn Eq Covered))].
intro prev0;change(Y3R msg(Yj sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(Yikd en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns Facts Frames Bounds Links Child Seed(proj1 Reg)Sizes Covered Path Eq K(eq_trans Ch Active)Run(Clean child Active))as(message&Ret&Target).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fc&_).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia)Ret Target Eq Run Exit Covered Through). }
pose proof(Yikc en x site args rec parent msg M Cur ReadParent EntryGap Lex Here(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl))e Act)as Gap.
destruct(Yikb dir tx(w2n arr+128)owns en x site args M Covered Links Lex Here(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller&Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End(conj(proj1 Live)(Ycc x call eq_refl Caller)) (Yo8 _ _ _ _ x call eq_refl Reads)e Act(fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut(conj(proj1 Live)(Ycc x call eq_refl Caller))e Act Fr Pop)Gap(proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev&slot&p&Ev&Slot&_&_&_&Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold YF in A,Ev;rewrite Ev in A;injection A as<-.
rewrite Slot in K;injection K as<-;exact Record.
Qed.
End Driver.
End ClearArea.
End Qd4b.
Module Qd4c.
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
Import list.
Import pan_commonProps.
Import Qlu Qe5 Qas Qab.
Open Scope N_scope.
Import QsP Qat Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcVg QiM Qfb QeK.
Lemma ordinary_pin_return(start a b:S)bs pl rows n bo arr tx log buf msg fence first packet:YiVE a b bs pl rows n bo arr tx log buf msg fence first ->Yfz a b bs tx msg fence first ->Yow a bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start a bs arr tx msg fence first packet ->Yow b bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros(ws&kb&X&Bundle&Keep)Pass(world&item&Loc&_&Live&Journal&Group) (u&q&owns&bytes&Fence&Gap&Owned&Size&Work&_&L&Clear&Other&Tables).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b(Keep stamp Pin))as((_&next&addr&rows0& (Place&Prefix) &_) &New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws(fst stamp)u q At L)as(-> & ->).
destruct(Pass _ Group)as(more&T&Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal(YeA b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide&R&Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other(YeA b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End ClearArea.
End Qd4c.
Module Qd4d.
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
Import list.
Import pan_commonProps.
Import Qlu Qas Qab QfJ.
Open Scope N_scope.
Import Q8r QsP Qml QbZ Qat Qau Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma ordinary_cache_motion(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet frames:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start s bs arr tx msg fence first packet ->Yfz s t bs tx msg fence first ->Yq8 s t ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws(world&item&owns&bytes&Fence&_&Owned&Size&Work&_&Live& (Gap&Area) &Old&Group)Pass Motion((w&next&Loc&Place&New&NewGroup) &Journal&_).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof New as(_&_&_&_&_&Name' &_).
rewrite Ws,Name in Name';injection Name' as<-.
split.
{ exists world,next;exact(conj Loc(conj Place(conj New(conj(Journal _ _ New)NewGroup)))). }
pose proof Group as(hp&_&_&_&H&_&_&_&TF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more&T&Incl).
pose proof(Yi6 t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/YnU world next bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k),bytes.
refine(conj(or_introl(Incl _ _ Fence)) (conj _(conj(or_introl(Incl _ _ Owned)) (conj Size(conj Work(conj Place(conj New(conj _(conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- split.
2:{ intros p len Piece;destruct(Area p len Piece)as((Lo&Fit&Hi) &Apart0).
split;[exact(conj Lo(conj Fit Hi))|].
exact(Motion p len Lo Fit ltac:(lia)Apart0). }
intros b len Seg.
assert(C:forall c k,YV item c k ->YU bs(w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold YU;lia. }
pose proof(Motion bs(w2n arr+128-w2n bs)Low ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo&_&Phi).
assert(C:forall c k,YV item c k ->YU packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold YU in*;lia. }
pose proof(Motion packet 96 Plo ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in*;lia.
Qed.
End ClearArea.
End Qd4d.
Module Qd4e.
Import Qd4c QcVg Qgv QcVe Qm4 QkK Qccg Qcch Qcci Qft Qccj Q5b Qhb Qp2 Qcck QfJ Qccn Qlp Qcco QjV Qdl Qccy QbD QfK Qba.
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
Import HostMemory.
Import QeJ Qas Qdv Qb1 QdM QaF FrameIterationWork Qa3 QbJ QaG QaP QaH Qbu QhV Qb4 QoY QJ Qab Qaj Qcd6 Qlj QhK QgQ Qk4 QcG QN Qat QG Qa2 Qcp.
Import Qaz.
Import BBCopy QbD.
Import Qcd8 Qlp QfJ QoX Qdl QjV Qim Qi4 QaD QaR Qac QQ Qap Qp7 QcdE Qzq QdZ Qan QkD Qp6 QcdD Qai Qb3 QcbL QhO QdN Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qas Qdv Qan QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai Qb4 QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 QcG QaR QN QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcdB Qp5 QcbL QG Qap Qaz Qab QcK.
Import SourceSemantics.
Import Qd4d QgA QeY QbZ QbJ Qb1 Qd44 Qd4K QcUt QcUo QcSB QcUi QcVM QcVL QoX Qhr Qag Qk4 Q8r Qn6 Qlu Qpn QdM Qbu Qlp QcPo Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition ordinary_storage_entry(start head pre:S)bs pl rows n bo arr tx log buf dir msg fence first(owns:word 64->N->Prop) (Live:S->Prop):=YhM start head bs pl rows n bo arr tx log buf msg fence first Live pre/\ Yim bs pl rows n bo arr tx log buf msg fence first pre/\ Yjv head msg owns/\ exists sel,YfH dir(w2n arr+128) (w2n tx)sel pre/\ Yga sel pre/\forall p len,sel p len ->owns p len.
Theorem ordinary_storage_dispatch input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->lower+1<=clock pre ->Yj a=Yj pre ->Ycs a -> ((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)Ypd) -> (List.In(w2n op)Ypd ->Y7 b bs tx msg fence first owns ->Yav b ->YiVE a b bs pl rows n bo arr tx log buf msg fence first) -> (w2n op=85 ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yxx lower a ev rec) -> (w2n op=255 ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yt9 a ev rec) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G(Heads&Storage&Query&sel&ReadSel&Clear&Pick)Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Live)as Pre.
pose proof Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&Order0) & (Targets&_) &Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables&Sponge&Bl&End&Warm&Core&Caller&Jname&Jcap).
pose proof Warm as(e&r&aa&ak&_&_&_&Links).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yib pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Fresh].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query Rt(YuQ head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(YcS pre ev rec X)as Small.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:Yaj bs tx).
{ pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&_).
split;[apply Yk3|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Y0t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold Ypd in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(Yijl(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(Yfh bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold Y0t.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_create")=Yh(Yax 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_create2")=Yh(Yax 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yijm(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(Yfh bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold Y0t.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_call")=Yh(Yax 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_callcode")=Yh(Yax 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yijn(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA Quiet Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold Y0t.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_delegatecall")=Yh(Yax 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_staticcall")=Yh(Yax 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a Yar=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold Y0t;rewrite IsSload;cbn[Yii6];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yijs input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old Caller(Yfh bs tx msg fence first pre a ev Eq Target)Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) (YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)call z res At eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a Yar=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold Y0t;rewrite IsStore;cbn[Yii6];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yijp input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak((ev,rec)::tail)ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space(proj2 Links)U P Caller(Yfh bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a Yar=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold Y0t;rewrite IsDestruct;cbn[Yii6];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yijo input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch255 E Xa Fr Space(proj2 Links)U P Caller(Yfh bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yf2).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Y7 a bs tx msg fence first wide ->YbK b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yav b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer(Handler wide Incl))as Leaf.
exact(proj1(YiGp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower Fetch Ma(Incl _ _(Base _ _(or_intror(conj eq_refl eq_refl))))Room Leaf E Time(conj(conj(conj T0(proj2(proj1 Live)))Caller)Stack))). }
assert(Move:Yfz a b bs tx msg fence first).
{ intros Q T0;pose proof(Yi6 a bs tx msg fence first owns Q(proj1(proj1 Live))T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _(fun _ _ H=>or_introl H)Both)))|intros;now right]. }
destruct(Transfer owns(fun _ _ H=>H)(proj1(proj1 Live)))as(Reg&Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet(Launch Start(proj1 Reg)Linked)Move(proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:Yf9 bs pl rows n bo arr tx log buf msg fence first b((ev,rec)::tail) /\Yq8 a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->YiTw start head bs pl rows n bo arr tx log buf msg fence first G x ->forall z,Yj z=Yj x ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z).
{ intros x Past _ _((Lx& (_&_&_&J) &_) &_)z F.
destruct(J Past Lx z F)as(_&_&_&_&Act&_);exact Act. }
pose proof(YiMN input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YiTw start head bs pl rows n bo arr tx log buf msg fence first G)D U P ActiveAt(YiTx start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets))a b op Eq Site Fetch E Time Move ltac:(rewrite IsRead;cbn;intuition discriminate)root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_&Obs&Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(YiTd input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old(YiTn a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(YiUc input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_&Obs&Keep).
exact(YiUb input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old(YiTn a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof T as(hp&_&_&_&Ptr&_).
destruct(YiVC input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch E Time Layout(proj2(proj2(proj2 Links))) (Yfh bs tx msg fence first pre a ev Eq Target)Jname(Fields Destruct ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Yta pre a bs tx msg fence first ev Eq Log) (YEJ pre a Eq Order0)(YzZ pre a msg Eq Pack) (YDa pre a bs tx msg fence first Eq Owned)Move Old)as(_&Post&Motion).
exact(conj Post Motion). }
pose proof Bounds as(_&LB&BA&AT&_).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet((ev,rec)::tail)ltac:(lia)ltac:(lia)AT Room(Yao _ _(proj1 ws_pointer_after_init)(Yz,a)(proj1 Ma)eq_refl _ _ E) (proj2(proj2 Live))Move(proj2 Post)(proj1 Post)).
Qed.
End ClearArea.
End Qd4e.
Module Qd4f.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qau.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QsP Qd3z QnY Qhe Qcr.
Import Parameters.
Import Qcdh QcDi QbZ.
Import QbV QbR.
  Lemma cache_after_reserved_writes(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet:memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Ycb s t bs tx msg fence first -> (forall more,Y7 s bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YD b l watch ->memory t watch=memory s watch) -> (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya1 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof Old as(Name& (_&Slot) &_&Fit&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:Ycm t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Fit).
intros;apply Below;lia. }
assert(New:Yay t world item).
{ destruct(Frame _ Group)as(top&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(Yde(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds(array_order(table_arrays_at item)) ((Yde(table_arrays_at item)+1)*8)_))).
right;right;right;right;right;auto. }
assert(R:YbY s top world item).
{ destruct Old as(Nm&Slot0&Size&Older&Base&Width&Wide&Half&Ak&An&Ao&_&Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low(Yjd s t top top world item R(N.le_refl _)W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold YD in C;lia.
- destruct(proj1 Gap b len Seg)as[Early|Late].
+pose proof(Ydw s h item b len Ready Seg).
apply Below;unfold YD in C;lia.
+exact(Upper _ Group b len a(or_intror(or_intror Seg))Late C). }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End ClearArea.
End Qd4f.
Module Qd4g.
Import Qe5 QeJ Qb4 Q1K QfL QT QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy Qp2 QbZ QZ Qgp QdM QaF QbJ QbD QQ Qbu Qac QCW QJ Qab QcKu Q5b Qk4 QIa QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qp2 QcE QcK Qap Qe9 QcdC QcbL.
Import lemmas.
Import asm.
Import list.
Import extra.
Import QcdD QcPo Qd44 QfJ QcUj Qml Qju QeK Qd3z Qlj QcG Qas Qaz Qau Qd4f Qcp.
Import ListNotations.
Definition ordinary_log_entry(start pre:S)bs tx msg fence first dir:=Yav pre/\Yv2 start pre/\YtB pre msg/\ Ytn pre bs tx msg fence first/\YZ pre/\ YAP pre dir(w2n tx) /\ forall ev rec tail,YaC pre ev rec tail ->Y3R msg pre((ev,rec)::tail).
Theorem ordinary_log_dispatch(start pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8)lower:mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)Yoi ->Yj a=Yj pre ->Yb4 start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->YeD a ->Ycs a ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(YE bs) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros M Site In Same Bank(Links&Full&Floor&Own&Arena&Limit&Gap)Copy Stack Owned Room Bound Fetch Call Cut G(Reg& (world&item&Loc&Placed&Cache&Journal&Group) & (u&q&more&bytes&Region&MsgGap&Packet&Size&Work&Place&L&Away&Clear&Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yf2)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->Y7 a bs tx msg fence first wide ->YbK b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(YikA start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide op lower M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(YiGp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower Fetch Ma P Room Leaf Call Cut(conj(conj(conj T(proj2 Reg))(Ycc pre a Same Links))Stack)))). }
assert(Move:forall X,Y7 a bs tx msg fence first X ->Y7 b bs tx msg fence first X).
{ intros X T;pose proof(Yi6 a bs tx msg fence first owns X(proj1 Reg)T)as Both.
exact(YeA b bs tx msg fence first X _(proj1(Transfer _(or_introl Owned)Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:YfZO world item bs/\w2n world+40<=w2n bs).
{ pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Fit&_).
pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc p len Seg)as([Low|High] &_);lia. }
destruct Key as(Apart&Small).
assert(Prefix:YbV a world item(YE bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(YRo a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold YU in*;lia. }
destruct Bank as(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_).
assert(Chain:YaC pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
pose proof(proj2(Ygt start pre bs tx msg fence first Full Floor Own)ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l(Yj a));now rewrite Same).
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Same).
assert(Aa:YZ a)by(change(YZ(Yj a));now rewrite Same).
assert(Ga:Y3R msg a((ev,rec)::tail)).
{ change(Y3R msg(Yj a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(YiTe start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first world item(YE bs)M Site Range Fetch Nest Ia Ba Aa Copy(Yta pre a bs tx msg fence first ev Same Res)Ga Small Loc Prefix Placed Call)as(Pl&Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End ClearArea.
End Qd4g.
Module Qd4h.
Import QaJ Qhr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXh QbIR QMm QbIM Qas Qgu QU QoG Qaw Qan Qap Qc0 Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai Qct QJ Qab QcaA QY QN QG QMy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp Qau Qce3 Qd4R Qd4f Qd4K Qd44 Qccs Qag Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma cache_frame s t:Yj t=Yj s ->Ready s ->Ready t.
Proof.
intros Same(A&C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.
Lemma cache_stack stmt s t fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->evaluate(stmt,s)=(r,t) ->YaX r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow(Init&C);split.
- exact(Yijv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(Yt0 stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B(Yiks stmt s t fuel r Static M Run Flow)_ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.
Lemma cache_operand s t:mapped s ->YlR s t ->Ya9 t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St(R&C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K&D&B&W).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+now rewrite K.
+split;[intros;now rewrite K|exact W].
Qed.
Theorem cache_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qas.builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (forall en z v aa ak,reached fb h(YCV ext)en ->reached QG.entry_call start(YCV ext)en ->lower<=clock z ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z) ->Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(cache_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(cache_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Ready u5).
{ pose proof(Yifr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YigN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(YxC,u4)(proj1 M4)eq_refl _ _ E5) (fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yak u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cache_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(cache_stack T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End ClearArea.
End Qd4h.
Module Qd4i.
Import Qaf Qce6 Qcdo Qd43 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Qb3 Qan Qai QJ Qzq QN QG Qaz QdZ QcXB QcG QU QbZ QT Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qd4f Qd4S Qd44 Qhr Qag Qab.
Import finite_map.
Import HostMemory.
Import Qdl QeK Qf8 Q0J Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->Ycp bs tx msg fence first en key ->Yd5 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in Yav en ->G en ->Yav mid/\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links(Reg&Cold&Cache).
destruct(Yiku input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R&L&Low).
split;[exact L|split;[exact R|]].
assert(Frame:Ycb en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yi6 en bs tx msg fence first owns more(proj1 Reg)T)as Both.
destruct(Yiku input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))Arg Gap Query(conj Both(proj2 Reg))Links)as(Rw&_).
exact(YeA mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_account,en)M eq_refl _ _ Run)Frame _(fun world _=>Low world)Cold Cache).
intros more T b len a O H(Lo&Hi).
pose proof(YwL bs tx msg fence first en key Query(proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Root U P Run Time ltac:(lia)key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End ClearArea.
End Qd4i.
Module Qd4j.
Import Qcdo Qd43 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Qdv Qb3 QQ QJ QN Qaz QcXB QcG QaR Qau QbZ QT Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qd4f Qd4S Qd44 Qhr Qag Qab.
Import finite_map.
Import HostMemory.
Import Qdl QeK.
Import Qce8.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Theorem ordinary_get_code_cache(start en mid:state 64 HostMemory.HostMemory)val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->evaluate(Yh guestFn_get_code,en)=(Some(panSem.Return val),mid) ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in Yav en ->G en ->Yav mid/\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links(Reg&Cold&Cache).
destruct(Yikv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Room Bounds en mid val M Sk Early(conj Reg Links)Run)as((R&L) &Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,Y7 en bs tx msg fence first more ->Y7 mid bs tx msg fence first more/\ forall b len a,more b len ->YD b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yi6 en bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(Yikv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p l Q=>or_introl(Included p l Q))Room Bounds en mid val M Sk Early(conj(conj All(proj2 Reg))Links)Run)as((Rw&_) &Keep).
split;[exact(YeA mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a(or_intror O)C(or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_code,en) (proj1 M)eq_refl _ _ Run) (fun more T=>proj1(Both more T))_ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C(N.le_trans _ _ _ Hi(proj1 C))).
- intros world _(Front&_)a Lo Hi.
refine(Low(n2w 88)(w2n bs+80-88)a _ _(or_introl Hi)).
+apply Included;left;left;left;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End ClearArea.
End Qd4j.
Module Qd4k.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QT QU QbIP Qan Qah QQ QbF Qac Qai QJ Qab QY QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcaE QcZt Qdv QcG Qcp Qzq Qb3 QaD QdZ Qd4i Qd4j Qd44 Qd4K QfL QTe QeK Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->let Live:=fun x=>Yav x/\Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in Live ex ->Live ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,Yj t=Yj s ->Live s ->Live t).
{ intros s t E(L&C);exact(conj(Ycc s t E L) (live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(Yu6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA en bs tx msg fence first _ owns(proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen)ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In))) (QY.reached_trans _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1(proj2 Ge2)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2(proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End ClearArea.
End Qd4k.
Module Qd4l.
Import Qct.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Qbax QbIM Qs6 Qas Qgu QZ QU Qaw Qc0 QbD Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab QcaA Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccs Qlj QkD QcZr QcG Qcp Qau Qd4h Qd4R Qd4f Qd44 Qag QaJ Qhr QcaA Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgV5 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye7 u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye7 u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
{ pose proof(Yifr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YigN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(YGx,u4)(proj1 M4)eq_refl _ _ E5) (fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yak u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End ClearArea.
End Qd4l.
Module Qd4m.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QT Ql5 Qi9 QbD QAb Qfp QQ Qbu Qhq QJ QN Qdu QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccs Qct Qev Qb5 Qlj QkD QcZr QcG Qcp QtD Qd4h Qd4R Qd4f Qd44 Qag Qhr Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma ordinary_copy_expand(start x t o:S)root stack tail l(builder:Qas.builder_region)a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ready x ->Ready t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(All:forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yao(strlit "bal_accounts")Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
}
intros(W&C);split.
2:{ pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be(Yao _ _(proj1 ws_pointer_after_init)(Ydm,u)(proj1 M)eq_refl _ _ Body)_ C).
split;[exact All|exact Low]. }
exact(Yiju bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low(proj1 Sz)W).
Qed.
End Account.
End ClearArea.
End Qd4m.
Module Qd4n.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Q7W QbWp QrV Qs6 Qgu QZ QT Ql5 QbIY Qaa QbD QaV Qfp Qbo QtB QQ Qbu Qfx Qac Qaq QJ QbK Qaj QN Qkc QG QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import HostMemory.
Import Qccs Qct SiteTracker Qdx QbK.
Import Qlj QkD QcZr QcG Qcp Qd4h Qd4R Qd4f Qd44 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma ordinary_buffer_end(x z:S)args p ls rt r:mapped x ->copy_end_ready x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yffr x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YjP x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yl;apply High;unfold Yn8 in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz)))Cell).
Qed.
Lemma ordinary_copy_end(x z:S)r:mapped x ->copy_end_ready x -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yem s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yx y=Yx u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YI _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaX r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(YvW copy_guard x Lift Shift Allow Calls M copy_guard Check x o t(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YuY y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ytd copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End ClearArea.
End Qd4n.
Module Qd4o.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QXo QbIX QbTO QbTT QbTU Q7W QbZC Qas QZ QT QU Qkq QoG Qi9 QV9 Qan Qaa QbD Qah QaV Qfp Qj7 QYc QQ QbF Qba Qbu Qac Qai Qaq QJ Qaj Qbj QY QN QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qcct Qccu Qccv Qct Qas Qccw QV9 Qdv Qba Qaz Qzq Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qkq QoG Qan Qaa Qap Qah QaV QQ QbF Qbu Qac Qai Qct QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp.
Import QaD Qb3 QdZ QkY Qan Qah QT Qccx Qccs Qd4h Qd4k Qd44 Qd4l Qd4m Qd4n Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->fb=Yh guestFn_op_extcodecopy ->YeD h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z0) ->Yah r ->lower<=clock z0 ->let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Ready h/\G h) ->Ready z0/\G z0.
Proof.
intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low G Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k Ytf h z0 r lower root stack tail l builder aa ak D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YA5 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:Yg0 start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub CodeSite ltac:(lia)Ben Kaddr Body(proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en z v lower _ D O U P ltac:(lia)Nib Sp Pl Early Kaddr Hi Fit Body(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ(proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9I h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl(YgEQ h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r(path_mapped _ _ _ _ Mh Next) (conj(Ykm z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))Span Tail Good)as(_&_&Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End ClearArea.
End Qd4o.
Module Qd4p.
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
Import Q6z QT QU QgH QD2 QaF Qap QaV Qfp QsI QcK7 QQ Qbc Qay QJ Qab Qgz QN QJ8 SiteTracker Qao Qkh.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qag QQ QaH Qay Qab Qlj QtD QcG QN Qao Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qct Qab Qap Qao Qay QgQ.
Import HostMemory.
Import Qd4K Qd44 Qhr Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4R QbF.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
  Lemma ordinary_routed_cache(a out:S)ev rec op name body: (exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall h y r,reached Yz a body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) ->Yah r ->lower<=clock y ->G h ->Ya9 y ev rec/\G y) ->evaluate(Yz,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn Yz a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(P:=fun x:S=>Ya9 x ev rec/\G x).
assert(Pcl:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x y SF(St&R);split;[change(Ya9(Yj y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO Yz a en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN Yz a en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(move z(set_locals(locals a)z)eq_refl(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Rz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(proj1(proj1 Rz))as(hp&os&fs&warm&Ptr&_).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room entry u hp Mz Ptr Dom Byte _ _(move z entry eq_refl Rz)).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry) (proj1 Mz)eq_refl _ _ Exec).
+split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End ClearArea.
End Qd4p.
Module Qd4q.
Import QfL QT.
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
Import Qdl Q2r QC0 Qb1 Qan Qap QP6 QFc Qah Qf8 Qfp QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ QP3 QQz QY QN Qkc QYd QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj QtD QMy Qaz QaV Qdv Qab Qb1.
Import Qce3 Qd4R Qd4i Qd44 Qd4K.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem ordinary_selfbalance_handler input ctxt s0 k lower(h t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start(Yh guestFn_op_selfbalance)h ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->YaE h ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->let CacheLive:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Yav h/\CacheLive h) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YaE t ev rec/\(Yav t/\CacheLive t).
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 _ h h t ev cm target r(fun x=>YaE x ev rec/\(Yav x/\CacheLive x)) (reached_root _ _)Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(YaE(Yj y)ev rec);now rewrite Eq.
+split.
*exact(QfL.Ycc x y Eq(proj1 Rx)).
*exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq(proj2 Rx)).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YYo x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y56 stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1(proj2 Rx)))as(hp&os&fs&wm&H&_&Max&_).
assert(K:forall i,List.In i Yjt ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
*refine(proj2(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp Mx Own Room Dom Bt H K _(conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
*refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room x y hp Mx H Dom Bt(Yiks stmt x y fuel o Check Mx Step Flow)_(proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YFQ ev bs pl rows n bo arr tx log builder msg fence first h en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Body Get)as Time.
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
split;[exact Stack|].
assert(O:Yg0 start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg GapKey ltac:(lia) (Ymd bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End ClearArea.
End Qd4q.
Module Qd4r.
Import Qd4k QfK Qccw QV9 Qdv Qba Qaz Qzq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qan Qaa Qap QaV QbF Qbu Qai Qct QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp.
Import QaD Qb3 QdZ QkY Qan QT Qccx Qccs QbTN Qd4h Qd4i Qd44 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z) ->Yah r ->lower<=clock z ->let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Ready h/\Live h) ->Ready z/\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early(out&Init&In)Room Sub Kind Bh Run Good Time Live Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,reached fb h(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) -> (Ready en/\Live en) ->Ready t/\Live t).
{ intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:Yg0 start(Yh guestFn_get_account)en)by exact(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(Yik2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _ D U P Nib Sponge Pl ltac:(lia)ltac:(lia)Origin Root Body Low Room Sub Key ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1(proj2(proj1 Re)))Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ YBD Yka false h z r lower root stack tail l _ aa ak D op_balance_shape(proj1 account_tails_checked)YzL Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ QiD.hash_tail Yka false h z r lower root stack tail l _ aa ak D op_extcodehash_shape(proj2 account_tails_checked)YzL Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ size_tail YAy true h z r lower root stack tail l _ aa ak D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:Yg0 start(Yh guestFn_ext_code_of)en)by exact(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
assert(Order:Yaj bs tx)by(split;[apply Yk3|];lia).
split.
+exact(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body(conj(proj1(proj2(proj1 Re)))Ce))).
Qed.
End Account.
End ClearArea.
End Qd4r.
Module Qd4s.
Import Qd4o BBCopy.
Import QfL QT.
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
Import Qdl QC0 QeY Qb1 QaF Qap Qfp QQ QbF Qbc Qac Qw7 QWL QJ Qaj QP3 QQz QY QaR QN Qau QYd QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaD Qb3 Qas QcG Qcp QcZt Qlj Qaz QeK Qct Qdv Qab Qb1.
Import Qd4R Qd4K.
Import QcE Qbu Qd4p Qd4q QJ8.
Import Qd4r.
Import QceM QcdB QcKE Qd4f Qag QKZ QKm Qzs Qyf QhH QbZ QaJ Qau Qhr QD2 QsI Qkh Qd44.
Import Parameters.
Theorem ordinary_tstore_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->YbC a log -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yj a=Yj pre ->Yav pre ->Yb4 start pre ->eval a Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links(ev&rec&tail&root&stack&X&Nest&_)Fetch Call Cut G Ga.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yhm input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 YDf)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec 93 _ _(YIc 93 Simple)(YIb 93 Simple)Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick(Reg&Cold&Cache).
change(reached Yz a(Yh guestFn_op_tstore)h)in At.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(Ycc pre h E Links)as L.
pose proof(YeG pre h ev rec(f_equal(@Yx _)E)X)as St.
assert(Gl:globals h=globals a)by exact(f_equal(@globals _ _)Frame).
assert(J:YbC h log)by(unfold YbC;rewrite Gl;exact Names).
rewrite<-Gl in Key,K0.
assert(Keep:forall more,Y7 h bs tx msg fence first more ->YbK y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\Ya9 y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yi6 h bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(Yik5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p l Q=>or_introl(Base p l Q))Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order(proj1 St)(conj(conj All(proj2 Reg))L)Body Good)as(((Rw&Cat) &_) &End).
exact(conj(conj(YeA y bs tx msg fence first more wide Rw(fun p l H=>or_intror H))Cat)End). }
destruct(Keep owns(proj1 Reg))as(R&End);split;[exact End|split;[exact R|]].
assert(Msg:Yak h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YeA h bs tx msg fence first _ owns(proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(YRM h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL&LB&BA&AT&_).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->Yikz h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more&p&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bound) &O&_&Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold YD in Cell;lia. }
destruct(YYo h ev rec addr Fr Gap St Small)as(Clear&_&Live).
exact(proj2(proj2(YilC h y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec kb r addr(path_mapped _ _ _ _ M0 Hit)Ready(proj1(proj1 St))Fr Gap Key ltac:(lia)BL ltac:(lia) (proj1 J)(proj2 J)K0 Order Floor St Body Good ltac:(lia)Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit))eq_refl _ _ Body) (fun more T=>proj1(proj1(Keep more T)))_ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(Yhzg input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+apply Base;left;left;left;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End ClearArea.
End Qd4s.
Module Qd4t.
Import Qd4o BBCopy QbD QfK Qba.
Import QaG QfL QT.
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
Import Qdl QC0 QeY Qan QaF Qap Qfp QQ QbF Qbc Qw7 QWL Qai QJ QQz QY QN QYd QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj Qaz Qdv Qab.
Import Qd4R Qd44 Qd4K.
Import QcE Qbu Qd4p Qd4q QJ8.
Import QiD Qd4r QkD.
Definition ordinary_balance_entry(pre:S)bs pl rows n bo arr tx log buf dir msg fence first owns:=Yav pre/\YfH dir(w2n arr+128) (w2n tx)owns pre/\ exists root stack ev rec tail l aa ak,Yco pre root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak pre.
Theorem ordinary_balance_dispatch input ctxt s0 k lower(pre a b:S)op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start Yz a ->mapped a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yj a=Yj pre ->ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->Yb4 start pre ->(op=60 ->YeD a) -> (op=60 \/(op=49 \/op=63 \/op=59)) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room Equal(Links&Covered&root&stack&ev&rec&tail&l&aa&ak&Inv)Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest& ( (X&_) &_) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op YDf)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec op _ _(YIc op Simple)(YIb op Simple)Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(Ygj pre pre h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak E Inv)as(N& (Xh&Res&_) &Handles).
pose proof(Ycc pre h E Links)as L.
pose proof(Yo8 dir(w2n arr+128) (w2n tx)owns pre h E Covered)as C.
pose proof Bounds as(_&_&BA&_).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e&d&rest&rt&st& ((Act&_) &_) &_&_&_&_&Buf&_).
pose proof(proj1(proj1 X))as Act0;unfold YF in Act,Act0;rewrite Act0 in Act;injection Act as<-.
assert(Bf:Yad h ev)by(change(Yad(Yj h)ev);now rewrite E).
assert(Cp:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Frame.
apply(Copy eq_refl);change(YF(Yj h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof Bounds as(_&_&_&AT&_).
assert(Order:Yaj bs tx)by(split;[apply Yk3|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Room Base eq_refl Cp Bf(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post). }
assert(Kind:Yh(YuP op)=Yh guestFn_op_balance \/Yh(YuP op)=Yh guestFn_op_extcodehash \/Yh(YuP op)=Yh guestFn_op_extcodesize)by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Room Base Kind(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post).
Qed.
End ClearArea.
End Qd4t.
Module Qd4u.
Import QaG QfL QT.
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
Import Qdl QC0 QeY Qb1 Qan QaF Qap Qfp QQ QbF Qbc Qw7 QWL Qai QJ QQz QY QN QYd QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj Qaz QeK Qdv Qab Qb1.
Import Qd4R Qd44 Qd4K.
Import QcE Qbu Qd4p Qd4q QTe QJ8.
Theorem ordinary_self_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start Yz a ->mapped a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yb4 start pre ->Yj a=Yj pre ->Yav pre ->(forall ev,YF pre ev ->YcA bs tx msg fence first pre ev) ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room(ev&rec&tail&root&stack&X&Nest&_)Equal Links Target Fetch Call Time G Ga.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec 71 _ _(YIc 71(or_introl eq_refl))(YIb 71(or_introl eq_refl))Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:YaE h ev rec)by(change(YaE(Yj h)ev rec);now rewrite E).
pose proof(Ycc pre h E Links)as L.
pose proof Bounds as(_&_&BA&End&_).
assert(K:w2n(YE bs)+59<=w2n tx)by lia.
pose proof(Yu6 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA h bs tx msg fence first _ owns(proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R)))L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room input ctxt s0 k lower h y ev rec r D U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Nib Sponge Pl Bounds K St Fr Gap Ix(Yfh bs tx msg fence first pre h ev E(Target ev(proj1(proj1 X)))) (conj L Gh)Body Good Low)as(Stack&_&Post).
exact(conj(proj1 Stack)Post).
Qed.
End ClearArea.
End Qd4u.
Module Qd4v.
Import Qcdo Qcdu Qd43 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Q9Y Qdv Qaw Qb3 Qan Qah QQ Qai Qek QJ Qzq QN QG Qaz QdZ QWu QcXB QcXA QcG Qau QT Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qd4f Qd4S Qd44 Qcdy Qhr Qag QY Qab.
Import finite_map.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC en log ->Yg0 start(Yh guestFn_create_finish)en ->reached QG.entry_call start(Yh guestFn_create_finish)en ->w2n msg+176<=w2n packet ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg&Cold&Cache).
assert(J:YY1(Yh guestFn_create_finish))by(split;reflexivity).
pose proof(YHW input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(New&_).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame&Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)Frame Upper _ Cold Cache).
intros world _(Front&_&_&nib&K&Bound)a Lo Hi.
assert(Order:Ybe start a).
{ intros q Q;rewrite K in Q;injection Q as<-;lia. }
destruct Target as(key&region&Address&Tgt&Size&Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(YrV x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Ycg 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YD(n2w 88)(w2n bs+80-88)a).
{ unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(YiZ5 _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start a M(Yaa _ _ _ D)Root Prefix(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_ x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(Yike _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(Yikm input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End ClearArea.
End Qd4v.
Module Qd4w.
Import Qwr QZ QbR QbW6 Qf3 Qgn.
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
Import QtD QaD QbV Qb5 Qas QeH Qag Qb4u Qdv QeB QaF QeR QQ Qac Qb4 QJ QcG QazI Qw2 Qbh QaJ QN Qau QG Qae.
Open Scope N_scope.
Import Qd44 Qd43 Qd3z QcSX QfY QcE Qbp Qai Qhr QY Qab QaH Qa3 Qad.
Local Opaque evaluate Yi guestAst.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
  Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall world hp,Ya1 start world ->Yn s hp ->w2n hp<=w2n Yy -> (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->let Live:=Qd44.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub(BLg&LBo&BoArr&TxEnd&Low)Live(Reg&Cold&Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YIA s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
pose proof Cache as(world&item&owner&size&_&_&_&_&Work&Place&CLive&_).
pose proof CLive as(h&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&_&tab&_&_&_&_&Eq&Limit0&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al(conj(N.le_refl _)Max)Dom Byte(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Ws Name(fun a Bound End=>W a ltac:(lia)End)G Cold Cache)as(GroupT&ColdT&CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,Ydn s hp owns items ->forall a,Yi1 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YD in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yerk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcE s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(Yere s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Yon _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YD in C;apply W;lia.
+intros ix IxName Ready Start b len Seg a C.
pose proof(Ydw s hp ix b len Ready Seg).
unfold YD in C;apply W;lia.
Qed.
Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->reached driver head Yz s ->Qbp.driver_prefix head pre ->lower+1<=clock pre ->Yj s=Yj pre ->Yb4 start pre ->Ycs s ->Ynd s v ->eval s Yar=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->let Live:=Qd44.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop D M(reached_trans _ _ _ _ _ _ Root At)_ Call Sub Bounds R).
intros world hp(Front&_)H Lim.
destruct(YiNF input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_&Keys&W).
split;[exact Keys|intros;apply W;lia].
Qed.
Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->Ycs s ->Ylf op ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->let Live:=Qd44.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop D M Site _ Call Sub Bounds R).
intros world hp(_&_& (digits&Ptr&Bound) &_)H Lim.
assert(Dig:Yis start world).
{ intros q Q;assert(q=digits)by exact(Ydo _ digits q Ptr Q);subst q;exact Bound. }
destruct(YgKP input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_&Keys&_&_&W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End ClearArea.
End Qd4w.
Module Qd4x.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QiN QQ Qac Qab QJ QN Qau Qae.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcZw Qas QaD Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD Qd3z QnY Qhe.
Import Parameters.
Import Qcdh QcDi QbZ QkM.
Import Q1E QbW1 QcPk Qdv QaF Qd44 Qhr Qag Qb4 QbV QG.
Local Opaque evaluate Yi.
Lemma ordinary_blockhash start(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:mapped start ->reached QG.entry_call start Yz s ->Ycs s ->eval s Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->YbW bs tx log bo arr floor ->let Live:=Qd44.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in Live s ->Live t.
Proof.
intros M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub Geo Live((More&Cat) & (world&item&Gaps&Place&Cache&Journal&Group) & (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgKF start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->Y7 s bs tx msg fence first X ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
exact(YiGb s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)M(conj R Cat) (fun b len B=>Covered _ _(Sub b len B))Geo Keys Dom Byte W). }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yi6 s bs tx msg fence first other X More RT)as Both.
exact(Yen t bs tx msg fence first _ X(fun _ _ O=>or_intror O) (proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Ydo s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ycm t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Fit).
intros;apply W;unfold YR2;lia. }
assert(New:Yay t world item).
{ assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low(Yjd s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YD in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YR2;lia.
- pose proof(Ydw s hp item b len Ready Seg).
pose proof(proj1 Gap b len Seg);destruct Geo as(Bl&Lb&Ba&_).
apply W;unfold YR2;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End ClearArea.
End Qd4x.
Module Qd4y.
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
Import QtD QaD Qio QbV QfK Qb5 Qas QeH Qag Qb4u Qdv QeB QaF Qa6 QazD Qyf QeR QQ Qac Qb4 QJ QcG QazI Qw2 QWs Qbh QaJ QN Qau QG Qaz Qbz QgP Qae QbEZ.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Qe5 Qb5 QeB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QiN QeR QQ Qac Qab QJ QaJ QN Qau Qae.
Open Scope N_scope.
Import Qbh Qa9 QaR QaT.
Import QazI QcG QbOs QcZw Qas QaD Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD Qd3z QnY Qhe.
Import Parameters.
Import Qcdh QcDi QbZ QkM.
Import Q1E Qdv QaF Qd44 Qhr Qag Qb4 QbV QG.
Local Opaque evaluate Yi.
Import QcKE.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall hp,Yn s hp ->w2n hp<=scratchStart ->Ycs s ->Ycs t/\ (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbK s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->Ycs s ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Reg Stack.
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
Lemma ordinary_tload input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->Ycs s ->eval s Yar=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->w2n(YE bs)+64<=w2n bo ->YbW bs tx log bo arr floor ->let Live:=Qd44.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in Live s ->Live t.
Proof.
intros D start M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub KeyBo Geo Live((More&Cat) & (world&item&Gaps&Place&Cache&Journal&Group) & (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
pose proof Geo as(Bl&Lb&Ba&TxEnd&Floor).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply Yk3;change(w2n bs<=scratchStart);lia).
destruct(YM5 input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
pose proof Cache as(_&_&_&_&_&World&_).
pose proof(proj2(Yhzg input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->Y7 s bs tx msg fence first X ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)D M0 Site _ Call(fun b len B=>Covered _ _(Sub b len B))ltac:(lia)Geo(conj R Cat) (ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold YWy;lia|lia]. }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yi6 s bs tx msg fence first other X More RT)as Both.
exact(Yen t bs tx msg fence first _ X(fun _ _ O=>or_intror O) (proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Ydo s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ycm t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Fit).
intros;apply W;unfold YWy;lia. }
assert(New:Yay t world item).
{ assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low(Yjd s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YD in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YWy;lia.
- pose proof(Ydw s hp item b len Ready Seg).
pose proof(proj1 Gap b len Seg).
apply W;unfold YWy;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End ClearArea.
End Qd4y.
Module Qd4z.
Import Qd4T Qdv Qas QaD Qb3 Qd4W Qd4X QN.
Import FrameIterationWork QJ Qac.
Import Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag QbQ QaG QQ QaH Qb4 Qab Qlj QtD QcG QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QaC Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qhr Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qgl Qd4M.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qgl QT Qgx QgH Qcs QaV QQ Qac QaC Qb4 QJ Qab Qlj QcPo QtD QcG QN QAF QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcaw Qd4R Qcs Qap QaG.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch(s t:S):mapped s ->evaluate(Yyh,s)=(None,t) ->G s ->Ycs s ->G t.
Proof.
intros Ms Run Gs(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re&Cold&Cache).
apply(move u(set_locals(locals s)u)eq_refl).
destruct(Yvn en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(YhJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame(Yao _ _(proj1 ws_pointer_after_init) (YnY,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
Definition ordinary_finish_body(ep:S):=forall en r z,reached Ygx ep finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yj en=Yj ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->G z/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs z).
Definition ordinary_finish_sites(ep:S):=forall en r z,reached Ygx ep finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yj en=Yj ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en -> ((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev/\ ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/ (empty_word en/\ (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) /\ ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs z).
Lemma ordinary_body_from_sites(ep:S): (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbW bs tx log bo arr floor ->mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site&Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en/\ (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) /\ ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid&rec&parent&prev&Layout&Rows)|Direct];[|exact Direct].
pose proof Layout as((rd&cp&hp&ew&base&sp&cap&fp&_&_&Ac&Cur&Par&_&Fc&Fp&_&_&_&_&_&_&_&_&_&Ew&_) &_).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty&Frames&Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room en z r Men Empty Frames(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room en Men Empty Frames Calls)Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:mapped ep ->evaluate(Ygx,ep)=(None,t) ->lower<=clock t ->G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(YbN2 _ _ _ _ _ _ _ _(reached_root Ygx ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg8Y _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yj en=Yj ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcX ep u(strlit "err2"))Exit(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge))).
- apply(move last(YcX ep u(strlit "err2"))End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge)as(Gz&Stack).
exact(ordinary_cached_catch h last(path_mapped _ _ _ _ M Caught)Hand(move z h H Gz) (registered_stack_frame z h H(Stack exn eq_refl))).
Qed.
End Driver.
End ClearArea.
End Qd4z.
Module Qd50.
Import Qia QceZ.
Import Qd4X QcXU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs QT QU FrameIterationWork Qa3 Qbp QaP QQ QaH QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE QgQ Qlj Qgl Qdz Qd2 QG.
Import SourceSemantics Parameters.
Import QKL Qcs Qb4 Qai.
Import QaV.
Import Qcea Qd4z Qd44 Qkd Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Section Driver.
Variables(bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->mapped head ->reached QG.entry_call start driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->Yd4(G start)head mid cut -> (forall u,live_history(G start)head u ->Yam Yap u=true ->cut+1<=clock u ->Yb4 start u) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->reached Ybo mid Ygx ep -> (forall en r z,reached Ygx ep Qcs.finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->cut+1<=clock z ->G start en ->Ycs z ->forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(YilM head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(YDr _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(YilL input ctxt s0 k cut head mid ep b en z r(G start)D Layout U P Clean M Root Hit Done Run ltac:(lia)Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack&child&rec&parent&prev&Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia)Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End ClearArea.
End Qd50.
Module Qd51.
Import QceJ Qk4 QhO QkD Qcc Qaw Qcj Qmg QcPj QceK Qn6 Qd4K Qgv QcdL Qte Qd4e QoX Qap Qd4g QdN QfK Qd4s Qd4t Qd4u Qdl Qd4v Qzq QdZ Qan QY.
Import Qd4w Qd4x Qd4y Qf3 QeJ QfY BBCopy Qaz.
Import QceV Qd50 Qd4X QcJ Qai QcE Qa3 QaP QaV Qgl.
Import SourceSemantics.
Import Qd4T Qdv Qas QaD Qb3 QcdJ QfJ Qd4z Qaq QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QQ QaH Qb4 Qab Qlj QcG Qm2 QN Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QY Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qdz QfD Qgl Qd4M Qjx QaD Qas QT Qdv Qb3 QzU QQ Qac Qaq QJ Qe9 QcSm QcSj QcSk Qne QcG QN Qak Qcp.
Open Scope N_scope.
Import alignment.
Import Qd4O Qd4N Qd4P QcWo.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_inputs(s:S) := (forall u,live_history G s u ->Yam Yap u=true ->lower+1<=clock u ->Yb4 start u) /\ (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a -> (forall q args x ls rt v z,reached Qdz.epilogue_call a q x ->YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args(Yh guestFn_state_restore)ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yj call=Yj a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") -> ((Yav a/\YAP a dir(w2n tx) /\ exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) \/ (Yav call/\YAP call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\ exists address,Yks call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)))) /\ (forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->G ep -> (forall en r z,reached Ygx ep Qcs.finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->Ycs z ->forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en))) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->Ycs a ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a ->YyB G s a b lower ->forall pre,Qbp.driver_prefix s pre ->live_history G s pre ->Yam Yap pre=true ->lower+1+1<=clock pre ->Yj a=Yj pre -> (List.In(w2n op)Yf2 ->ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\ ((w2n op=60 \/List.In(w2n op)Yoi \/List.In(w2n op)YgBV) ->Y0u pre)).
Lemma ordinary_cache_from_inputs(s:S)input ctxt s0 k last rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->Yg0 start driver s ->(forall p x,reached driver s p x ->YbC x log) ->mapped start ->YbI start lower ->reached QG.entry_call start driver s ->evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->mapped s ->(forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->w2n(YE bs)+64<=w2n log ->w2n(YE bs)+64<=w2n bo ->YbW bs tx log bo arr floor ->ordinary_cache_inputs s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds(Heads&Branches&Other).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_& (_&_&DestructReady&_&_&StoreReady&_) &Launch&Layout&Clean).
assert(U1:YC QG.entry_call start(lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:YB QG.entry_call start(lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre&Past&On&Time&Same&Hist).
pose proof(YilI start pre a(Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~Ye6 a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(Ylf op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 Site Stack Ar Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))KeyBo Bounds Ga). }
pose proof(YgBh a op NotAr Hash Temp NP)as Cases.
pose proof(YikK _ s a b lower Edge)as High.
pose proof Edge as(q&pc&Prefix&History&OnQ&Iter&Again&Extra&SameQ&Pc&NC).
assert(EqQ:Yj a=Yj q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry&Meter).
pose proof(fun H=>YHX _ a q(proj1 M0)Site EqQ(Meter H))as Metered.
destruct(classic(List.In(w2n op)Yf2))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q(eq_sym EqQ)Ga)as Pre.
pose proof PreData as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof(YPA q _ _ _ _ _ Incl Cover)as Covered.
pose proof(Yikw _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _ Prefix Pre Active Query(proj1(proj1 Pre))Covered)as(Self&Balance).
assert(AtLog:ordinary_log_entry(set_clock k s0)q bs tx msg fence first dir).
{ pose proof Active as(_& (Full&Pack&Owner&_) &_).
pose proof(Yme _ q Yce lower M0(Qaw.Yaa guestAst _ s0 Decl)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck s q Prefix))ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(Y7j _ _ _ _ _ Covered)_)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain))) (proj2(proj1(Ygt _ q bs tx msg fence first Full Pack Owner))ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links&Target).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out&Init&Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)Nib Sponge Pl Bounds KeyBo Base Room(Heads q History OnQ TimeQ)EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out&Init&Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance(Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq)))IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl M0 Site Bounds KeyLog(Names _ _ At)Base Room EqQ(proj1 Self) (Heads q History OnQ TimeQ)Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)Yoi))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(YE bs)).
{ pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
apply Yk3;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower M0 Site IsLog EqQ(Heads q History OnQ TimeQ)AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)Ypd).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(YiME _ Writer _ NotLog _);[|tauto].
unfold YiMA;cbn[List.In];intuition congruence. }
pose proof(Yik4 _ s a b _ lower op 85(Yxx(lower+1))Root Heads StoreReady Edge At Fetch NP Writer Body)as Writes.
pose proof(Yik4 _ s a b _ lower op 255 Yt9 Root Heads DestructReady Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out&Init&Head).
refine(ordinary_storage_dispatch input ctxt s0 k(lower+1)s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op Decl M0 Site U1 P1(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At)))Nib Sponge Pl Bounds KeyLog Base Room Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(Yiky input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op Decl Root U1 P1 Query Launch(fun p len R=>Base p len(or_introl R))Prefix OnQ _ Pre Active Storage Site Fetch Body NP Writer Byte(proj1(proj1 Pre))Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _(conj SameQ(conj Pc NC)))));lia. }
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 U P Root At Past Time Same(Heads pre Hist On Time)Stack Kind Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay&Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve(set_clock k s0)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts)_).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out&Init&Head).
pose proof Bounds as(BL&LB&BA&AT&AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P Nib Sponge Pl ltac:(lia)ltac:(lia)Base ltac:(lia)Bounds(Names _ _ Site) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site))) (reached_trans _ _ _ _ _ _ Root Site)Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep b(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Arm Cut Ge(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep Base Bounds(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _(YhpS a D)Hit))as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L&Lim&frames&Head)|Direct];[|exact Direct].
exact(YikF a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End ClearArea.
End Qd51.
Module Qd52.
Import QcXJ.
Import QcdQ Qd4Q Qtx QcWr QMm QcWs SiteTracker.
Import Qd4b QcSh QcXV QiV QcKc Qb2 QfL Qd51 QbJ QhO QkD Qmg QceK Qn6 Qd4K Qd4e QoX Qap Qd4g Qd4s Qd4t Qd4u Qdl QY.
Import Qd4x Qd4y BBCopy Qaz.
Import Qd50 Qd4X QcJ Qa3 QaP.
Import SourceSemantics.
Import Qd4T Qdv Qas QaD QcdJ QfJ Qd4z QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL QaG QQ QaH Qab Qlj QcG QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QY Qab Qap QgQ.
Import HostMemory.
Import Qd4K Qd44 Qd46 Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4L Qd4M QaD QfL Qas QT Qdv QQ Qac QJ QcSm QcSj QcSk Qne QcG QN.
Open Scope N_scope.
Import alignment.
Import Qd4O Qd4N Qd4P QcWo Q60 QcX8 Qup Qaz Qcee QcWv Qcef Qcdz QcD.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
  Definition ordinary_head_inputs(s:S) := (forall u,live_history G s u ->Yam Yap u=true ->lower+1<=clock u ->ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\ YkT s(lower+1)G.
Lemma ordinary_head_adapter s:mapped s ->YbW bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet -> (forall en,reached driver s Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0) -> (forall en,reached driver s Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first)) -> (forall en,reached driver s Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs)) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->ordinary_head_inputs s ->ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap(Heads&Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre&Prefix&On&Tick&Eq&Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Data.
pose proof(Ycc pre a Eq Caller)as Ca.
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Bounds Ca Data Epi)as(Links&Protected&_).
pose proof(Ycc ep en Entry Links)as Cen.
pose proof(Yi12 start pre a ep en bs tx msg fence first(proj1 Ma)Eq(proj1(proj1 Active)) (Yi14 bs tx msg fence first pre(proj2(proj1 Active)))Epi Kind Entry Protected)as Frames.
assert(Child:Ybi en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_&_&_&_&Warm&_&_).
destruct Warm as(kid&idx&aa&ak&Fc&_&_& (Ev&_) &_&_&L).
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YF in Ev.
change(FLOOKUP(globals(Yj en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
exact(YoC ep en kid msg(f_equal memory Entry) (YiZw a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(Yti pre a dir(w2n tx)Eq(Y7j _ _ _ _ _ Cover))as Limit.
pose proof(YiY3 bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet(w2n stop-w2n packet)Ma Ca Bounds Data(proj2(proj1 Ga))Limit Epi)as Seed.
pose proof(YI _ _ _ _ Epi Ma)as Mep.
pose proof(YiY2 bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b/\24<=len).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low&Size&_);auto. }
assert(Reads:YfH dir(w2n arr+128) (w2n tx)owns en).
{ apply(Yo8 _ _ _ _ ep en Entry).
refine(YiZY dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma Ca Bounds Data Epi Sizes(Yo8 _ _ _ _ pre a Eq(YPA pre _ _ _ _ _ Incl Cover))). }
pose proof(YpL pre a en(Ynq pre a Eq) (YpL a ep en Protected(Ynq ep en Entry)))as Through.
assert(Order:Y5t en child).
{ pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YF in EvHead,Act.
rewrite(proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as<-.
destruct(proj1 X)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(Yj pre));rewrite<-Eq;exact Ma).
pose proof(YilN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start pre a ep en z r lower Mpre(path_mapped _ _ _ _ M FinishAt) (proj1(proj1 Active)) (proj1(proj2 Active))Storage Caller Bounds Eq Epi Kind Entry Through Frames(conj(proj1 Gn)Cen)Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _ Ma Ca Bounds Data Limit(proj1(proj2 Ga))(proj2(proj2 Ga))Epi)as(Gap&Carry).
assert(Live:forall w q,Yay pre w q ->Yay en w q).
{ intros w q Initial;change(Yay(Yj en)w q);rewrite Entry.
apply Carry;change(Yay(Yj a)w q);rewrite Eq;exact Initial. }
pose proof(YilO start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev(proj1(proj1 Active))Kind Entry Through(proj1(proj2 Active))Storage(proj1 Layout)Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en child slot parent prev r z Run End Reads Bounds SeedEn Sizes(proj1 Layout)Frames Order Owned Room(proj1 Gn) (Publish en(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here)))Base InputGap Cen Child Packed EntryGap(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt)_).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_&_&_&Fr&_).
assert(Ae:YF ep child)by(change(YF(Yj ep)child);rewrite<-Entry;exact Act).
exact(YikL ep(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf dir msg fence first floor Mep Bounds Links(proj1(proj2 Ge))Gap Seed(Yfey ep x _ eq_refl(@YiYF HostMemory.HostMemory ep child site x args Mep Ae Fr(reached_trans _ _ _ _ _ _ Here(Y8 _ _ _ _ Lex))Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(YikF pre call bs pl rows n bo arr tx log buf msg fence first _ dir(eq_trans Same Eq)Caller(Y7j _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End ClearArea.
End Qd52.
Module Qd53.
Import lemmas.
Import Qd4A QY1 QOt QSR QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch QsQ QcK Qaa Qap QaG QaV QQ QaH Qdg Qgk QAi Qac Qaq QJ QaU QbK QkY QfF QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDG Qd45 Qcb9 Qd49 Qd3z Qd44.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeV tx log s/\YqH s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yez Ya4 en depth_journal Ya4).
{ refine(Yhhg en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(Ybz Ya4 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End ClearArea.
End Qd53.
Module Qd54.
Import QaE Qd4E Qd53 QY1 QnT QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QZa QaV Qbf Qaj Qdb Qdx QbK QZJ Qch Qap QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QbI QG QN QT QdV Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QaR QkY QfA Qig QFM Q4m Qb3x QcK QdF Qb12 Qmv Qae QyU Qb3y Qbf QbRb QT QHK Qw3 QbI QaG QQ Qac QJ Qaj Qdx QN Ql3 Qak.
Import extra.
Local Opaque evaluate Yi.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import Qd4A Qcb9 Qd45 QRj Qd3z QaU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaN,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaN en YBa gate ->P gate ->Yfoc gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yzw f=true ->f<>strlit "memcpy" ->YJ site f args ->reached YaN en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yene s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YwO s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaN en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yez root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeoa q)(fun q f=>outside_copy f&&mark q f)root=true ->Yez root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YeoG root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRn _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRm en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRt _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YtE s t _ _(ev+n2w i)%w scratchStart Ms(YdQ s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(YdQ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YejW x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 Mx) (YbS1 x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yh0 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YUW x _ _ _ _ _ ev _(proj1 Mx)Cur(Y1L ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(Ybz YaN en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yez YaN en P YBa).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YeoE s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y4d s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(YmB _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfoa mid ev msg).
{ exact(Yfod s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached YlD mid site x ->YPE site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid YlD(fun _=>false)YPE(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yen last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yez YaN en P YaN).
{ refine(Check owns en YaN copy_leaf Y5c Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End ClearArea.
End Qd54.
Module Qd55.
Import Qd53 QY1 QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS Qae Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd4A Qcb9 Qd45 Qln Qig Qaq Qap QZ Qby.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgY en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaN en site x ->YJ site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVY x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _ Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YIH call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YwO call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End ClearArea.
End Qd55.
Module Qd56.
Import alignment.
Import Qd4F Qcjn Qd53 QSR QbKx QcH Qio Qd4E Qd4D.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qd44 Qd3z QbM2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qcd Qio QaH QfF QkY QcK QkM Qak QdF QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import Qd4A Qd49 Qcb9 Qa9 Qap Qd4B QDI QcbA Qb4Y Qa0 Qbm.
Import extra.
Import Qdt QaT Qat QbKx QhA QDI QcH Qa0 Qbm QbKy Qd4C.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitw s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=QhA.Yt1 \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaL dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End ClearArea.
End Qd56.
Module Qd57.
Import Qd53 QY1 Qd56 QbL2 QFM Qcu QaG Qw3 QRx QRj Qd4E Qig QLH Qaca QbL1 Qd4D Qaq.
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
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS QaD QaT Qa9 QQ QN QT QJ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qd44 Qd3z Qag QbM2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QG QT QN QQ QJ Qr5 Qaq QaH QfF QkY QcK QaD Qb3 Qas Qac QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT.
Import Qd4A Qd49 Qcb9 Qa9 Qap Qd4B Qaq.
Import extra.
Import QaT Qat QhA Qag Qd4C.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yzw(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->reached YaN en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfox q _ args W Outer Here eq_refl). }
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfov q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfou q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(YfoY mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YAt s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfob mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(Ytv key top addresses Al Size)].
Qed.
End Storage.
End ClearArea.
End Qd57.
Module Qd58.
Import Qd53 QY1 QnT QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw3 Qaj Qab Qaq Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qb4S Qd4A QcDR Qcb9 Qd45 QG Qap Qaa QcK QY.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yzw f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YepW x z f args body ls rt r P lower YuS account_leaf 5 M _ _ _ Non(YepY f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End ClearArea.
End Qd58.
Module Qd59.
Import Qd53 Q5l Qd58 Qd4H Qw2 Qio Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ QaE QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qd44 Qd3z QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK QkM Qeu Qak QdF QaD Qae QfA Qb3 Qas Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import Qd4A Qd49 Qcb9 Qa9 Qap QKM Qd4B Q2H QDI Qaq Qbo Qc7.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End ClearArea.
End Qd59.
Module Qd5A.
Import Qd53 Q5l QnT Qd58 Qd4H Qw2 QhW Qio QfF Qaj.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qd44 Qd3z Qcw Qag QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import Qd4A Qd49 Qd43 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End ClearArea.
End Qd5A.
Module Qd5B.
Import Qd4K Qd53 Qd54 Qd55 Qd57 Qd58 Qd56 Qd59 Qd5A QaE QRx Qd4D QKM Qd4F QhA Qd4G Qd4H QaD Qas Qaz Qd4B Qd4I Qgk Qln QcK Qd4E Qv7 Qcu Qak Qag Qaq Qd4A QfO Qht QsQ QJ Qch Qig QVV Qd49 Qd44 Qd48.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qb3 QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ Qab Qaj QQt QcG QfO QkY QfF QY QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd46 Qd41 Qd3z.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Qd4J Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qd44.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached YaA after Ya4 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->delegation_journal after frame -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End ClearArea.
End Qd5B.
Module Qd5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qag QcK Qaa Qap Qht QQ QaH Qgk QAi QJ QfO QkY QfF QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd45 Qcb9 Qd49 Qd3z Qd44.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd4A QbJ6 QXd QyN Qo3 Qav.
Local Example delegation_ws:keeps_key(strlit "ws")YmX YcL=true.
Proof. vm_compute;reflexivity. Qed.
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop(call head:S)written:mapped call ->YH ev ->owns fence(w2n first-w2n fence) ->reached YcL call Yg9 head ->Yn call written ->YU7 call head written ->Data call -> (registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA head msg) ->Data head.
Proof.
intros M Rec Region Path H(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep) ((Gr&Ix) & (Cold&Cache) &Fields)Scan.
pose proof(proj1(proj1 Scan))as(top&os&fs&wm&Ptr&A&Max&_).
unfold Yn in H,P,Q;rewrite H in P;injection P as<-.
unfold Yn in Ptr;rewrite Ptr in Q;injection Q as<-.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48 H Ptr A(conj Le Max)ltac:(lia)ltac:(lia)ltac:(lia)World _ Dom Byte _ Cold Cache).
+intros k[-> | ->];apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
- refine(YwO call head bs tx msg fence first addresses written top 48 ev owns(proj1 Gr)Region H Ptr Le ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ _ _ Fields).
+apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
+unfold Yl;apply Keep;right.
destruct Rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite Yq by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End ClearArea.
End Qd5C.
Module Qd5D.
Import QdZ Qan Qcjv QhN Qai QkY QS7 Q7D Qm6 QbL0 Qd4K Qbk QEs Qd4D QLH Qd4F QhA Qd4G Qd4H QaD Qas Qaz Qd4B Qd4I Qgk QcK Qd4E QCX Qaq Qd4A QJ Qch QVV Qd49 Qd44 Qd48.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qm6 Qbk QaG QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QkY QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd46 Qd41 Qd3z.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Qd4J Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition initial_dispatch_sites(after:S) (frame:word 64):= (forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->Data frame call ->Data frame y/\forall w,Yl after frame 168=Word w ->YAt after msg w ->w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->forall a,Yi4 frame msg w a ->memory y a=memory x a).
Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YE bs)(Yds(YE bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yl after frame 112=Word msg ->YdH after frame msg ->Ytl after msg bs ->YQp after msg stop ->w2n stop<=scratchStart ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yl depth frame 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Facts:Ytl en msg bs/\Yl en frame 168=Word w/\YAt en msg w).
{ refine(Yfon depth en frame msg bs w Md Cur Cells Rec DepthLink _ ltac:(unfold Yl;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yl in*;rewrite Mem;auto.
- unfold YAt,Yl in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YfoV depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(Ybz Ya4 depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd2Q depth x frame msg te q(proj1 Md)Cur(Ycr depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns after c Rec Region M(f_equal snd Copy) (YbH _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock) (conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End ClearArea.
End Qd5D.
Module Qd5E.
Import Qcjh QY1 Qd53 Qd5B QaE Qd5C Qd5D QXd QQs QbJ6 Q4I QyN Qcq Qmv Qbo Qc9 Qab QkY QS7 Qm6 QbL0 Qd4K QEs Qd4D QLH Qd4F QhA Qd4G Qd4H Qas Qd4B Qd4I Qgk QcK Qd4E Qak Qd4A QJ Ql4 QVV Qd49 Qd44 Qd48.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qm6 QU QaG QQ QaH Qdg Qgk QAi Qac Qbr Ql4 QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd46 Qd41 Qd3z.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Qd4J Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->Ytl after msg bs ->YQp after msg stop ->YdH after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YfoV depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof(Ybz Ya4 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Yfhy=Some(ValWord msg)).
{ apply(Yfl call frame 112 msg Active(Ycr call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ytl call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdZ raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yitn call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End ClearArea.
End Qd5E.
Module Qd5F.
Import Qd53 Qab.
Import lemmas.
Import Qd4A QY1 QOt QSR QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch QsQ QcK Qap Qbk QaG QaV QQ QaH Qdg Qgk QAi Ql4 Qaq QJ Qaj QkY QfF QaR QN QG Qae Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd45 Qcb9 Qd49 Qd3z Qd44.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma same_journal(s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeV tx log s ->YqH s tx fence ->YeV tx log t/\YqH t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp&old&fresh&warm&Ptr&_).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)Fee St).
intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem depth_replay(after depth finish handler:S)v:Y7 after bs tx msg fence first owns ->YeV tx log after ->YqH after tx fence ->reached YaA after Ya4 depth ->Yx depth=Yx after ->mapped depth ->YF depth ev ->YH ev ->Yer ev ->D depth ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,depth)=(YdZ true v,finish) ->lower<=clock finish ->Yj handler=Yj finish -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J call ->J y) ->YeV tx log handler/\YqH handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq(YbH _ _ _ _ Hit) (Qbk.reached_byte_order _ _ _ _ Hit)Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses Bound depth finish _ M Active Rec Cells(conj Data Seed)Own Run ltac:(simpl;auto)Cut Calls)as(F&Links&Stored).
refine(same_journal finish handler(proj1(proj1(proj1 F)))Own _ _ _ Links Stored).
- exact(f_equal Yx Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End ClearArea.
End Qd5F.
Module Qd5G.
Import QfL QRV.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY Qa4 QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaw5 Qadl Qadk Qdg QaG Qap Qa4 ProtectedGlobal QU QaB QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qd3z QcHl Qas QT Qdv QzU QQ QJ QcWo QcG QN Qau Qae Qak Qcp.
Open Scope N_scope.
Import alignment.
Import Qup.
Import Qd4N QaA Qd4J.
Local Example restore_keeps_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem replay_handler_cache(start h t:S)child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:mapped h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->Ya h(strlit "prep_reservoir")bank ->Yav h ->YbW bs tx log bo arr floor ->Yks h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->cache_journal_clear h bs arr tx log ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->process_cache_exit start h bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds(prior&Live&Floor)Clear Eval Init.
destruct(YdCp h t _ Eval)as(err&Err).
destruct(YdCo h t _ Eval)as(_&EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(YaG journal_call Yzq h t _ eq_refl EndRun)as(u&Call&Rest).
pose proof(YI _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet/\YF u child/\locals u=locals h).
{ destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&value&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in*.
split.
- apply(process_exit_frame start z(set_locals(locals h)z)bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior Mh(Ycc h en eq_refl Links)Bounds(YLw h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item(Ypm en h world item Cache eq_refl eq_refl eq_refl)Place b len Seg Up Late count i hp r N Lt Slot H(Yv5 en h hp r eq_refl Ready)No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(YF z child);unfold YF.
rewrite(YbU(strlit "ev")_(YbM(strlit "ev")9)_ restore_keeps_ev en z _(proj1 Mh)Body).
exact Ev. }
destruct Both as((world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place& (hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables) &Evu&Names).
assert(Keys:forall k,List.In k(map strlit["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(YbU k _(YbM k 4)Yzq(Check k I)u t _(proj1 Mu)Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(YeF9 u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);unfold Ya;rewrite Names;assumption. }
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 u t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yjd u t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Yl7 u hp world item Low Ready b len Reg)as Fit.
unfold YD in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhpo u t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End ClearArea.
End Qd5G.
Module Qd5H.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QsP Qd3z QnY Qhe QQF Qcr.
Import Parameters.
Import Qcdh QcDi QbZ QkM.
Definition cache_below(s:S)cut:=forall world item,Yay s world item ->YbY s cut world item.
Lemma cache_below_seed(s:S)cut:Yn s cut ->cache_below s cut.
Proof.
intros H w i(h&Ptr&_&_&_&Ready).
pose proof(Ydo s cut h H Ptr)as ->;exact Ready.
Qed.
Lemma packet_lookup(start s t:S)hp top cut bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop):Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->w2n bs<=w2n cut ->w2n cut<=w2n hp -> (forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->YikW s t bs tx msg other ->cache_below s cut ->Y7 s bs tx msg fence first other ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->cache_below t cut/\Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(YA4 s t cut cut world item Old(N.le_refl _)Dom Byte W(fun a _=>Mem a))as NewCut.
assert(New:Yay t world item).
{ pose proof Live as(_&_&_&_&Low&_).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low(YA4 s t cut top world item Old ltac:(lia)Dom Byte W(fun a _=>Mem a)))))). }
assert(P:Ycm t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yi6 s bs tx msg fence first other X More RT)as Both.
pose proof(YhiN s t bs tx msg fence first other _ hp top Both(fun _ _ O=>or_introl O)H Read Top Al Grow BG TG Dom Byte)as Next.
exact(Yen t bs tx msg fence first _ X(fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End ClearArea.
End Qd5H.
Module Qd5I.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QQ Qab QJ Qae.
Open Scope N_scope.
Import Qa9 QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat Qd3z.
Import Parameters.
Import Qcdh QcDi.
Import Qd5H Qcb9.
Import Qck3 Q7D QkY Qan Qgn QdZ QbJ6 QyN Qo3 Qav Qag QQ Qaj.
Definition auth_band(start:S) (bs a:word 64):=w2n a+8<=w2n bs/\w2n YG<=w2n a/\Yis start a/\Ybe start a.
Lemma auth_band_cases(start:S)bs pl bo frame msg tab a: (Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a -> (Yjq pl bo a \/Yi4 frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.
Local Example auth_ws:keeps_key(strlit "ws")YmX YcL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_cache_bound(start after call head u:S)q ls bs arr tx msg fence first packet written:mapped call ->Yx call=Yx after ->Yn call written ->YU7 call head written ->w2n bs<=w2n written ->reached YcL call q u ->process_cache_exit start after bs arr tx msg fence first packet -> (forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H(_&_&_&_&Words)Bound Path(world&item&owner&bytes&_&_&_&_&Work&Place&Live&_)Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:Yn after written)by(unfold Yn in*;now rewrite<-G).
refine(Yiu1 after _ written world item bs(cache_below_seed _ _ Ptr)Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+destruct Work as(Front&_& (digits&Hp&Early) &nib&Nib&NibEarly).
split;[exact Hi|split;[lia|split]].
*intros d Hd;unfold Yn in Hp,Hd;rewrite Hp in Hd;injection Hd as<-;lia.
*intros k K;rewrite Nib in K;injection K as<-;lia.
Qed.
End ClearArea.
End Qd5I.
Module Qd5J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import SourceSemantics Parameters.
Import QKD QfO QtS Qht Qmv Qae Qad.
Import QpI SiteTracker QVk.
Import QbLJ Qd4A Qcb9 Qd45 Qap.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTb QaR QcDT.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.
Local Definition Inv(s:S):=layout s/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a.
  Definition reserved_loop_live u:=Inv u/\Data u.
Theorem reserve_loop(s:S)fresh:reserved_loop_live s ->Y7 s bs tx msg fence first fresh -> (Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a) /\ depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp&a0&b0&X&H&A&Cap&Pair&Bound&Pre&Cov&RC&Idx) & ((RT&Cat) &Sep) &Tb&Wt) &_&Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&O&R&W&Group&_).
unfold Yn in Ptr,H';rewrite Ptr in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yxk s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yxk s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(Yxk s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A&C);split.
- destruct A as(L&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yn t h)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yz2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(Ywj s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s/\Data s.
Proof.
intros((L&Rest) &Dat);exact(conj(conj(YfpL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End ClearArea.
End Qd5J.
Module Qd5K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import SourceSemantics Parameters.
Import Qmv Qad.
Import QpI SiteTracker QVk.
Import QbLJ Qd4A Qcb9 Qd45 Qap.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u/\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma loop_live_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A&C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
End loop.
End ClearArea.
End Qd5K.
Module Qd5L.
Import Qck8 Q9N QcEL Qd5I Qw2 Qd5J QckD.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Qab QJX QJs Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ Qd44 Qd3z QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau QfA Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import Qd4A Qd49 Qcb9 Qa9 Qad Qd4B Qd5K QVk QkY Q7D Qap Qaa QcH Qek Qd4C QfA QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Y7 s bs tx msg fence first Kx ->Ycg 20 Kx key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\Ydl s tx ->live t/\Ydl t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Slot:Yl s msg 152=Word tab).
{ unfold Yl;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yl s tab 72=Word(n2w 0)).
{ unfold Yl;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\ Yl t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(Yi6 s bs tx msg fence first owns _(proj1 Sc) (Yi6 s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,YcI key 20 x ->exists b len,(Kx b len \/R b len) /\YD b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct(Yiu9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yiu4 s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yl;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhjA t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YD;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+exact(eq_trans Warm(eq_sym Free)).
+apply Mw;lia.
+apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End ClearArea.
End Qd5L.
Module Qd5M.
Import Qck8 Q9N QcEJ QcEK QcEL Qd5I Qw2 Qd5J.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qau QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Qab QJX QJs Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ Qd44 Qd3z QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau Qae QfA Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU Qae.
Import Qd4A Qd49 Qcb9 Qa9 Qad Qd4B QcbA Qd5K QVk QkY Q7D Qap Qaa Qnc QcH Qek Qd4C QfA QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->List.In row(YCi(Some block)) -> (if block then True else List.In(record_offset row)[8;24;40;56]) ->Yl s(YM9(Some block)bs tx msg)(record_offset row)=Word dst ->Y7 s bs tx msg fence first Kx ->Ycg(record_key_size row)Kx key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\Ydl s tx ->live t/\Ydl t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\ (forall h r,Yn s h ->Ybl s h r ->Yl s msg 152=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(Yi6 s bs tx msg fence first owns _(proj1 Sc) (Yi6 s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,YcI key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YD b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct block.
- destruct(Yhj9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(Yhj7 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yiu4 s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yl;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhjA t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YD;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yl s msg 152=Word(Yo r))in Sl.
assert(E:tab=Yo r).
{ unfold Yl in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yo r)88)by(left;auto).
pose proof(YSc s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YD;rewrite Yq by lia;lia.
+apply Mw;lia.
+apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End ClearArea.
End Qd5M.
Module Qd5N.
Import Qck8 Q9N Qd5I Qd5J Qd5L.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qd44 Qd3z QbM2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import Qd4A Qd49 Qcb9 Qa9 Qd4B QDI QcbA Qb4Y Qa0 Qbm Qd5K QVk QkY Q7D Qap QcH Qek Qd4C QfA QfO Qht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Import QbKx Qdt QhA QDI Qd5M.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Theorem loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YlP field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->live call/\Ydl call tx -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Ycg 20 Kx key end) ->live z/\Ydl z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YCt x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z true YaL dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End ClearArea.
End Qd5N.
Module Qd5O.
Import Qd5N Qcjn QOt QSR QbZ Qd53 QcbA Qck8 Q9N Qd5I Qd5J Qd5L.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ Qd44 Qd3z QbM2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import Qd4A Qd49 Qcb9 Qa9 Qd4B QDI QcbA Qb4Y Qa0 Qbm Qd5K QVk QkY Q7D Qap QcH Qek Qd4C QfA QbZ QfO Qht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Import QbKx Qdt QhA QDI Qd5M.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YlP field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Ydl call tx) ->YeV tx log call ->YqH call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Ycg 20 Kx key end) ->(live z/\Ydl z tx) /\YeV tx log z/\YqH z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YCt x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YM9 side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaL) /\Ycg(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeV tx log z/\YqH z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(Yi6 call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaL Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yl call msg 152=Word tab);unfold Yl.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End ClearArea.
End Qd5O.
Module Qd5P.
Import QOt QSR QY1 Qd5F QaE QnT Qaz Qck8 Q9N QcDy Qca QbK Qf5 Qdb Qd5J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS QfO Qht Qad Qae Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4B Qbf Qaj Qab QUz Qaq QaU Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qd4A QcDR Qcb9 Qd45 QG Qap Qaa QcK QY.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qd5K QKD QVk.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check YuS account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeV tx log u/\YqH u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Yfm(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDt s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,YuS q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaX o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg).
{ exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YHz sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YVC input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yez body call Live body).
{ refine(Y3E body call Live(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdJ no_reads Yh3 a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(Ybz body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Yep6 body call Live lower YuS account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End ClearArea.
End Qd5P.
Module Qd5Q.
Import Qb5 Qd5J QcE0 Q9N QcE2 Qd5I Qat QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QJ Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd5K Qd4A Qd43 Qd3z Qd49 QcHe QQZ.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNL QKD QVk Qaa QkY Q7D QZ QZM Qlq Qa9.
Theorem reserved_sponge_frame(start head entry t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:mapped entry ->Yn entry hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top ->w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->memaddrs t=memaddrs entry ->be t=be entry -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) -> (forall a,w2n Yy<=w2n a ->memory t a=memory entry a) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in live entry ->live t/\(Ydl entry tx ->Ydl t tx).
Proof.
intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&Grp).
pose proof(Yne entry hq hp Hq H)as ->.
pose proof(Yv7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(Yhii entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End ClearArea.
End Qd5Q.
Module Qd5R.
Import Qd5P Q5l QY1 QckI Qaz Qd5F QU Qb5 Qd5J Q9N Qd5I Qat QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qo3 Qav Qd5K Qd4A Qd43 Qd3z Qd49.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D Qau QZM Qa9.
Import Qd5Q QJl QbjT Qek QcH Qo3 Qag Qav Qmv Q2c QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")YmX root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Ycg 32 larger hp/\(Ydl s tx ->Ydl en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(Yne _ hq hp Hq H)as ->.
destruct(YiuA s t hp clen _ _ _ ret Ms H Cap Clen(Y6j start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(YmB hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgqF s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YD].
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End ClearArea.
End Qd5R.
Module Qd5S.
Import Qd5P Q5l QY1 Qaz Qd5F QU Qb5 Qd5J Q9N Qd5I Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd5K Qd4A Qd43 Qd3z Qd49.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import Qd5Q QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qd5R QckP QkM Qby.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Ydl x tx in(forall en x y v dst desc,reached root s YiK en ->reached YiK en(Yh guestFn_jset)x ->Ycg 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yj y=Yj x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Ydl(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YiuE en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm) (proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm)) (table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm) (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YI _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yen t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End ClearArea.
End Qd5S.
Module Qd5T.
Import Q9N QcEe Qb4a QckA QcHe.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qp9 Qau QfS Qae QaT Qa9 QQ QN QT QJ QZ QaQ QaR QaE QiN QdO Qb3h QcG Qab Qb4a QJX QJs Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ QcD Qml QnY Qhe Qd44 Qd3z Qe5 Qdv QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qd4A Qd47 Qd49 QfO Qht Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg).
Theorem loop_journal_data(s t:S)hp top cnt:mapped s ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->globals t=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp top log ->YH ev ->owns log YP ->YbW bs tx log bo arr floor ->P s ->Scan t ->P t/\(Ydl s tx ->Ydl t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL&LB&BA&AT&AF) ((Sc&_) &Cache& (Storage&cap&Hcap&Account) &Link& (src&From&Src) &dst&To&Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Fp&_).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yn t top)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:Yy8 s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(Yhjl s t bs tx msg fence first owns log YP hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(Yeq5 s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty&Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(Yhpb t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yl;rewrite Write;[exact Link| |];destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yl t msg j=Yl s msg j).
{ intros j Hj;unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YD b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:Y7 t bs tx msg fence first R).
{ refine(YZm s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_&b&len&O& (Low&High) &Away);apply Old;[|exact Away].
destruct Full as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yjd s t hp top w item Ready Grow ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YuG s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YD in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg);lia. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End ClearArea.
End Qd5T.
Module Qd5U.
Import Qd5T Qd4C Q9N QcEm QkM QckT Qdv QbM2 QckS QcE7 QcDi QiN QcEl Qd5I Qw2 Qd5J.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QaE QiN QdO QcG Qac Qab QJX QJs QlH Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ Qd44 Qd3z Qdv QbM2 Qw2.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qae Qb3 Qas Qaa QZ Qac QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae.
Import Qd4A Qd49 Qcb9 Qa9 Qad Qd4B Qa0 Qd5K QVk QkY Q7D Qap Qaa Qek Qd4C QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x/\Ydl x tx).
Lemma code_48_set(s t:S)dst key val ret:mapped s ->(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Ycg 32 owns key ->Yl s tx 48=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls&Data) &Rs).
pose proof Ls as(LayS& (Sc&Ix) &_).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(Yhjv s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(YiuF start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt&NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Y7 s bs tx msg fence first R ->Y7 t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(Yi6 s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Ycg 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&O&Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(Yhju s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_&_&New&_).
exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT&_) &_);destruct Lt as(_& ((_&Cat) &Sep) &_).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.
Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:mapped entry ->reached root entry jset s -> (forall b len,base b len ->owns b len) ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->YbC s log ->Ycg 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yl s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J&Cap)Q Tab K0 Value Slot Run((Init&Data) &Rows).
pose proof Geo as(Before&JB&BA&AT&FloorLo).
pose proof Init as(_& (R&_) &_).
pose proof(proj1 R)as(h&os&fs&ws0&H&_&Max&BL&TL&MF&Ff&Fh&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YEM root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yl en tx 48=Word dst).
{ unfold Yl;rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yn s q ->w2n q<=w2n top/\w2n top<=w2n Yy/\YUo s en q top log).
{ intros q Hq;rewrite(YwQ _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YiuG start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr ltac:(apply Base;left;apply Ylb)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData&Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last&Rd).
split;[|change(Ydl(Yj t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YI _ _ _ _ Exec Me) (f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End ClearArea.
End Qd5U.
Module Qd5V.
Import QaT Qd5P Q5l QY1 Qio Qd5F QckM Qa0.
Import QbK1 SiteTracker QaV Qb3.
Import Qd5S Qd5U QbF9 QyN QcDo QpI QdF QaU Qdv QaD Qas QJ QU Qd5J Q9N Qd5I Qw2 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd5K Qd4A Qd43 Qd3z Qd49.
Import HostMemory.
Import Qd3z.
Section ClearArea.
Context {ClearZone:clear_area}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import Qd5Q QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qd5R QckP Qby.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL call ->reached YcL call Yjr hs ->Ya hs(strlit "authority")key ->Ycg 20 owns key ->lreach Yjr hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbW bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcL call(Yh guestFn_jset)x ->YbC x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Ydl x tx ->(live R y/\Ydl y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Y8 _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVo call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ylb)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex YiK en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End ClearArea.
End Qd5V.
