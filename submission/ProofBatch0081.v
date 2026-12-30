From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0046 ProofBatch0043 ProofBatch0037 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0009 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0044 ProofBatch0015 ProofBatch0053 ProofBatch0049 ProofBatch0023 ProofBatch0047 ProofBatch0006 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0028 ProofBatch0039 ProofBatch0057 ProofBatch0061 ProofBatch0062 ProofBatch0051 ProofBatch0041 ProofBatch0063 ProofBatch0073 ProofBatch0036 ProofBatch0007 ProofBatch0003 ProofBatch0080 ProofBatch0001 ProofBatch0008 ProofBatch0024 ProofBatch0016 ProofBatch0019 ProofBatch0011 ProofBatch0045 ProofBatch0027 ProofBatch0078 ProofBatch0034 ProofBatch0060 ProofBatch0035 ProofBatch0029 ProofBatch0068 ProofBatch0066 ProofBatch0067 ProofBatch0072 ProofBatch0040 ProofBatch0020 ProofBatch0077 ProofBatch0064 ProofBatch0059 ProofBatch0076 ProofBatch0010 ProofBatch0033 ProofBatch0074 ProofBatch0025 ProofBatch0070 ProofBatch0065 ProofBatch0052 ProofBatch0050.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list extra.

Module Qdp1.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import QA6 Qjh Qpb QoH Qet QbQ QcK.
 
Theorem YkTA {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s floor child account storage ->Ybf s child msg ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->Yik s parent previous ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yht,s)=(None,t) ->source_work YI Yht s=Some k ->
k<=2+Ybib(memory s)child /\Yez bs pl rows n bo arr tx log builder msg fence first t /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
(forall v,YG v ->Ybf s v msg ->Ybf t v msg).
Proof.
intros M Ch(Low & Roof & _)Access Links Fp Prev Gap Parent(Stack & Buffer)Ix E W.
destruct(YzW s bs pl rows n bo arr tx log builder msg fence first Ix)
as(hp & old & fresh & warm & Layout & ((_ & Cache & Idx) & Order)).
pose proof Layout as(H & Al & Hi & _ & _ & _ & Msg & Top & _ & _ & _ & _ & Warm & Gr & _).
destruct(YSu s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & B & A20 & S52 & _ & _ & Away & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(Ydms s t child hp account storage k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A B A20 S52 AR SR Away E W)as(Price & AT & ST & Write).
pose proof(fun key=>YdTo s t None key(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(YgX2 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New & Keep).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys;exact H).
destruct(YeiI s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh[account;storage]Layout H Ptr(N.le_refl _)Cache Idx Dom Byte Keep)as(Ct & It).
assert(Slots:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Fit;unfold Y8;rewrite Keep;[reflexivity|right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(Yay8 s hp account AR)in In|apply(Yay8 s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->Yj t parent i=Yj s parent i).
{ intros i Small;unfold Yj;apply High;destruct Fp as(Base & Fit & _).
change(w2n parent+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:Ya0 t parent previous).
{ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold YD;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:Yab t parent).
{ apply(Yio s t parent(Keys _));[intros i I;apply Fields;unfold Ymm in I;lia|exact Buffer]. }
assert(Pt:Ybf t parent msg).
{ destruct Parent as(PA & PK);unfold Ybf;rewrite !Slots by lia.
split;unfold Y8 in *;unfold Yj in Fields;rewrite Fields by lia;assumption. }
assert(T:Yak t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA & AK).
assert(LA:YbW t msg 152).
{ exists hp,account;split;[rewrite Ybo,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:YbW t msg 160).
{ exists hp,storage;split;[rewrite Ybo,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(Ya1l t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a & b & G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v(Base & Fit & _) (Va & Vk).
change(w2n v+280<=2965299200)in Fit.
unfold Ybf;rewrite !Slots by lia.
split;unfold Y8 in *;rewrite High by
(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in *;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
Import QAM.
 
End Qdp1.

Module QV2.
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
Import QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz QaA.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import QA6 Qjh Qpb QoH Qet QbQ QcK.
Import Qdp1 QRe Qcd.
 
Theorem Yat6 {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
YxA u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yht,u)=(None,z) ->source_work YI Yht u=Some k ->
k<=2+Ybib(memory u)child /\Yez bs pl rows n bo arr tx log builder msg fence first z /\
Yd0 z parent previous bs pl rows n bo arr tx log builder msg fence first /\
YxA z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory z a=memory s a) /\
(forall v,YG v ->Ybf s v msg ->Ybf z v msg).
Proof.
intros(_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap Parent M Name Active Buf Valid View Call W.
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:YeH u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u floor a Mem Dom Byte Ra)(conj(Yhs s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(Ym7 s u child msg Mem Links)as Lu.
destruct(YkTA u z child floor a b parent previous k bs pl rows n bo arr tx log builder msg fence first
M Name Fc Ru Lu Fp Low Gap(Ym7 s u parent msg Mem Parent)
(conj(proj1 Active)Buf) (proj2 Active)Call W)as(Price & Joint & High & Frames).
destruct(YfBw u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Price|split;[exact Joint|split;[exact Post|split;[exact Vz|split]]]].
- intros addr Hi;rewrite High by exact Hi;now rewrite Mem.
- intros v Fr L;exact(Frames v Fr(Ym7 s u v msg Mem L)).
Qed.
End QV2.

Module QabL.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Definition YbvO {F}(s t:state 64 F)ev:=
(forall i,Ymm i ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev).
Lemma YePY {F}(s u t:state 64 F)ev:YbvO s u ev ->YbvO u t ev ->YbvO s t ev.
Proof. intros(A & P)(B & Q);split;[intros i I;now rewrite(B i I),(A i I)|auto]. Qed.
Lemma YhvV {F}(s t:state 64 F)ev r:
mapped s ->YD s ev ->evaluate(Ynh,s)=(r,t) ->YbvO s t ev.
Proof.
intros M Ev E;assert(Fields:forall i,Ymm i ->Yj t ev i=Yj s ev i).
{ intros i I;apply(YKC s t ev r(proj1 M)Ev E);intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;
destruct I as[->|[->| ->]],J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
split;[exact Fields|apply(Yio s t ev);[apply(Y5v s t r _(proj1 M)E)|exact Fields]].
Qed.
Theorem YeJn {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yji \/p=YkE) ->mapped s ->YG ev ->
(forall f u,(f=Yht \/f=Yc0) ->evaluate(f,s)=(None,u) ->
Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first /\YxA u ev bs pl rows n bo arr tx log builder msg fence first /\YbvO s u ev) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YbvO s t ev.
Proof.
intros Which M Fr Prefix Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(Prefix _ _(or_introl eq_refl)Roll)as(Ia & Va & Pa);pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
apply(YePY s a t ev Pa);apply(YePY a c t ev(YhvV a c ev None Ma(proj1(proj1 Ia))Account)).
exact(Ygpe c t Yy8 ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_introl eq_refl)(YP _ _ _ _ Account Ma)Fr Ic Vc End Flow).
- destruct(YoZ Yc0 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Merge & End).
destruct(Prefix _ _(or_intror eq_refl)Merge)as(Ia & Va & Pa);apply(YePY s a t ev Pa).
exact(Ygpe a t YtA ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_intror eq_refl)(YP _ _ _ _ Merge M)Fr Ia Va End Flow).
Qed.
End QabL.

Module QbSL.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Import Qpb QV2 QabL QdN QgR Qcj Q6q.
Import Qeg.
Import QcK Qbq QcZ QbA QJ8.
Import Qag QoH Qai.


Import QIK QaL Qamn QBE Qoq.
Import QiH.
Import QAM QgW Qcd Q9y Qbjo Qnr QKb.
Lemma Ylsc {F}(s u:state 64 F)parent previous bs pl rows n bo arr tx log builder msg fence first:
Yez bs pl rows n bo arr tx log builder msg fence first s ->
YG parent ->Ybf s parent msg ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
exists a b,YcZ u bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros(_ & (ev & rec & a & b & _ & _ & _ & _ & G) & _)Fr Links Active View.
destruct(Ya5R s _ _ _ _ _ _ _ _ _ _ _ _ ev parent a b G Fr Links)
as(_ & (floor & A & B & Wa & Wb & Ra & Rb & Sep) & _).
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
exists a,b;split;[exact(proj1(proj1(proj2 Active)))|split;[|exact(Ym7 s u parent msg Mem Links)]].
exists floor;unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u floor a Mem Dom Byte Ra)(conj(Yhs s u floor b Mem Dom Byte Rb)Sep)))))).
Qed.
End QbSL.

Module Qbev.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY.

Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Import Qap QZ Qdr QaL Qbjo QKb.
Import Qbrl QchV.
Import Qnr Qab QyE Qbq QaSl QbmP ProtectedGlobal Qah Qce QaE QAo Qqk Qm5 QbF.





Import Qa2.
Lemma YbRb {F}(s t:state 64 F)r key:
List.In key(map strlit["bs";"ts";"ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->
code s=Yi ->evaluate(Yc0,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intro In;apply(YbD key _(Ybw key 12)Yc0).
repeat destruct In as[<-|In];try contradiction;vm_compute;reflexivity.
Qed.
End Qbev.

Module QaxV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbP QdK QaS Qhp.
Import Qae QhU Qm5 Qad QQ Qay QaH Qnr Qak QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Definition Yccb:=map strlit["incorporate_child_on_error";"memcpy";"lst_push";"log_append";"htab_item";"htab_find_leaf";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";"htab_union_into";"incorporate_child_on_success"].
Definition YcCY:=fold_left Yp4 Yccb YK9.
Example success_heap_checked:arena_check YcCY Yc0=true.
Proof. vm_compute;reflexivity. Qed.
Import QiZ.
Lemma Y9X {F} p(s t:state 64 F)hp r:
arena_check YcCY p=true ->
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(r,t) ->successful r ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy.
Proof.
intros Checked M Ptr Al Limit E Good.
assert(Frontier:@Y5i(YaG(w2n hp))F p).
{ refine(Yp8 _(Ytr(w2n hp))_ _ _ Checked).
exact(YoB Yp4(@YtB(YaG(w2n hp))F)
(@YCI(YaG(w2n hp))(Ytr(w2n hp))F)Yccb YK9(YazF(w2n hp))). }
assert(Alignment:@Y5i YEs F p).
{ refine(Yp8 _ Y6U _ _ _ Checked).
exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)Yccb YK9 YaMd). }
destruct(Frontier s t r M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Good)as(stop & End & Span).
destruct(Alignment s t r M(ex_intro _ hp(conj Ptr Al))E Good)as(w & W & Alw);rewrite End in W;injection W as <-.
exists stop;auto.
Qed.

Lemma YabK {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yc0,s)=(None,t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy.
Proof. intros M H A L E;exact(Y9X _ s t hp None success_heap_checked M H A L E Logic.I). Qed.
End QaxV.

Module Q8r.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Definition Yzi:list N:=[8;16;24;32;40;144;216;232].
Definition YdbM bs tx msg items parent a:=
YhQ bs tx msg items a \/exists i,List.In i Yzi /\a=(parent+n2w i)%w.
Lemma YbRa {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YG parent ->
forall a,YdbM bs tx msg((old++fresh)++warm)parent a ->YzZ parent a /\a<>(parent+n2w 96)%w.
Proof.
intros Layout(Floor & Roof & _)a[I|(i & In & ->)];change(w2n parent+280<=2965299200)in Roof.
- pose proof(Ysq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a I)as Low.
pose proof Layout as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
split;[apply below_refund;[change(dimword 64)with 18446744073709551616;lia|lia]|].
intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold Yzi in In;split.
+ intros j J E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;repeat destruct J as[<-|J];try contradiction;discriminate E.
+ intro E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;discriminate E.
Qed.
End Q8r.

Module QKd.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r QLD Qqq Qae.
Definition YNb(l data:word 64)cap:footprint:=fun a=>
(exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/
(w2n data<=w2n a /\w2n a<w2n data+8*cap).
End QKd.

Module Qaf4.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ QQ Qad Qae QfZ Qbc QnG QZ Qav.
Import QfB Qat QaC QLD QaL.
Theorem Ybny {F}(s t:state 64 F)ev entry l data hp count cap rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n l ->
0<cap ->count<=cap ->w2n data+8*cap<=w2n l ->w2n l+24<=dimword 64 ->16*cap<dimword 64 ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yj s ev 88=panSem.Word l ->
YfF s l data count cap ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
YfF t l base(count+1)capacity /\count+1<=capacity /\w2n base+8*capacity<=w2n l /\
Yj t base(count*8)=panSem.Word entry /\(spare=false ->w2n hp+16*cap<=w2n Yy).
Proof.
intros M H Limit Floor Pos Fit Old Room Size E Lg List Words Run;cbn zeta.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] = _=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsV s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return slot),z))in Call.
destruct(YbMN s z l data hp count cap slot M H Limit Size Fit Words Call)as(-> & Header & Span).
set(base:=if count<?cap then data else hp)in *;set(capacity:=if count<?cap then cap else 2*cap)in *.
set(ptr:=(base+n2w count*n2w 8)%w)in *.
assert(Bounds:count+1<=capacity /\w2n base+8*capacity<=w2n l).
{ unfold base,capacity;destruct(count<?cap)eqn:Small;[apply N.ltb_lt in Small;lia|specialize(Span eq_refl);lia]. }
assert(Addr:w2n ptr=w2n base+count*8)by(unfold ptr;rewrite word_mul_n2w,Yq by lia;reflexivity).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & End);apply YoG in End;subst last.
lazymatch type of Put with evaluate(_,?st0)=_=>assert(S:Ya st0(strlit "slot")ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:Ya st0(strlit "log")entry)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg)end.
destruct(YbE _ u(Var Local(strlit "slot")) (Var Local(strlit "log"))_ _ S L Put)as(_ & Stored & Frame).
split;[|split;[exact(proj1 Bounds)|split;[exact(proj2 Bounds)|]]].
- destruct Header as(B & N & Cap);unfold YfF,Yj;change(memory u(l+n2w 0)%w=panSem.Word base /\memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)) /\memory u(l+n2w 16)%w=panSem.Word(n2w capacity)).
rewrite !Frame;[auto| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- split;[unfold Yj;change(memory u(base+n2w(count*8))%w=panSem.Word entry);rewrite <-word_mul_n2w;exact Stored|exact Span].
Qed.
End Qaf4.

Module QxN.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Definition Yiy {F}(s:state 64 F)parent(P:footprint):=
exists l data count cap,Yj s parent 88=panSem.Word l /\YfF s l data count cap /\
scratchStart<=w2n l /\w2n l+24<=w2n parent /\0<cap /\count<=cap /\w2n data+8*cap<=w2n l /\
Yh8 P(YNb l data cap).
Theorem YcfF {F}(s t:state 64 F)parent entry cursor rv(P:footprint):
mapped s ->YG parent ->Yo s cursor ->w2n cursor<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
Yiy s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
Yiy t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l & data & count & cap & Pub & Words & Floor & Head & Pos & Fit & Top & Sep)E Log Run.
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ybny s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header & Count & End & Stored & Grew).
destruct Words as(Base & N & Cap).
assert(Slot:YaDO s l P).
{ apply(YaWR s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros -> Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YdER s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yj;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
End QxN.

Module Qbb8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbP QdK QaS Qhp.
Import Qae QhU Qm5 Qad QQ Qay QaH Qnr Qak QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qao Qct Qlb Qf1 Qbi Qax QcA QbO QJ Qaf Qbw QaS.
Definition YciO(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")
|Dec k _ _(Dec j _ _ _)=> (bool_decide(k=strlit "klen") && bool_decide(j=strlit "stride")) || (bool_decide(k=strlit "cap") && bool_decide(j=strlit "i"))
|_=>false end.
Example collection_observers:
YciO(Yh guestFn_log_append)=true /\YciO(Yh guestFn_htab_set)=true /\YciO(Yh guestFn_htab_union_into)=true /\
forallb(YaE YciO writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YaxH {F}(s u:state 64 F)p hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
reached Yc0 s p u ->YciO p=true ->
exists cursor,Yo u cursor /\w2n hp<=w2n cursor<=w2n Yy.
Proof.
intros M Ptr Limit At Mark.
refine(Ym0 Yc0 s(w2n hp) (proj1 M)_ YciO(proj2(proj2(proj2 collection_observers)))eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))p u At Mark).
intros q z args Site Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yc0 s q z(proj1 M)eq_refl Site)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
End Qbb8.

Module QXO.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Import QxN Qbb8 Qkr Qbv Qdf Qbr QCx Qag QaV QtS Qj6 Qpp QbmP Qah Qce ProtectedGlobal Qaa.
Lemma YdJ8 {F}(s t:state 64 F)parent P:memory t=memory s ->Yiy s parent P ->Yiy t parent P.
Proof. intro Same;unfold Yiy,YfF,Yj;now rewrite Same. Qed.
Theorem YkOg {F}(start s t:state 64 F)parent hp(P:footprint):
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached Yc0 start Yrt s ->Yiy s parent P ->
evaluate(Yrt,s)=(None,t) ->Yiy t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>Yiy u parent P /\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(YdJ8 x y parent P Mem Owned)|now rewrite Mem]. }
refine(Yb6S Yc0 start I YbgX YUN Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YUN,Yb20;cbn[fst snd];apply YadS.
- apply YaYm;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned & Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached Yc0 start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(YaxH start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YcfF en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(YmM 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YBX F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QXO.

Module Q9B.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r QLD Qqq Qae.
Import QKd QSA QRS QdX.
Import QfB QxN.
Definition YbvN bs tx msg items parent:footprint:=fun a=>
YdbM bs tx msg items parent a \/a=(parent+n2w 88)%w.
Lemma YbvM {F}(start:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:
Yf5 start bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YG parent ->
forall a,YbvN bs tx msg((old++fresh)++warm)parent a ->w2n a+8<=w2n hp \/w2n parent<=w2n a.
Proof.
intros Layout(_ & Roof & _)a[[Low|(i & In & ->)]| ->];[left;exact(Ysq start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Low)| |];
right;change(w2n parent+280<=2965299200)in Roof.
- assert(i<=232)by(unfold Yzi in In;repeat destruct In as[<-|In];try contradiction;lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma YbxB {F}(s t:state 64 F)parent P:YG parent ->
(forall a,YzZ parent a ->memory t a=memory s a) ->
Yiy s parent P ->Yiy t parent P.
Proof.
intros(_ & Roof & _)Keep(l & data & count & cap & Pub & (B & N & C) & Floor & Head & Rest).
change(w2n parent+280<=2965299200)in Roof;assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i).
{ intros i In;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
exists l,data,count,cap;split.
- unfold Yj;rewrite Keep;[exact Pub|intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate].
- split;[unfold YfF;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
End Q9B.

Module Qa5s.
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
Definition Ybmf:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")).
Theorem YlcJ {F}(s t:state 64 F)src dst rv:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 1) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists x y:state 64 F,memory x=memory s /\code x=code s /\memaddrs x=memaddrs s /\Ya x(strlit "dst")dst /\
evaluate(YBM,x)=(None,y) /\memory t=memory y.
Proof.
intros Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(YsV s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Ybmf YBM)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval entry Ybmf=Some(ValWord(n2w 1)))by(unfold Ybmf;cbn[eval];rewrite J,C;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord bool_decide]in Run.
destruct(clock entry=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YBM,dec_clock entry))as[[r|]y]eqn:Row.
- pose proof(YfQ YBM eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
- pose proof(YhS(strlit "i")YBM 1 eq_refl(dec_clock entry)(n2w 0)J)as Next;rewrite Row in Next.
assert(Cy:Ya y(strlit "cap")(n2w 1))by(unfold Ya;rewrite(Ybl(strlit "cap")YBM eq_refl _ _ _ Row Logic.I);exact C).
assert(Gy:eval y Ybmf=Some(ValWord(n2w 0)))by(unfold Ybmf;cbn[eval];rewrite Next,Cy;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Gy in Run;cbn iota in Run.
apply YoG in Run;subst last.
exists(dec_clock entry),y;repeat split;try reflexivity;try exact Row.
unfold entry,Ya;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst.
Qed.
End Qa5s.

Module QcFy.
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
Definition Ybti {F}(s t:state 64 F)dst:Prop:=
memory t=memory s \/ exists(en fin:state 64 F)key value rv,
mapped en /\memory en=memory s /\Ya en(strlit "t")dst /\Ya en(strlit "key")key /\
Ya en(strlit "value")value /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\memory t=memory fin.
Lemma YeCi {F}(s t x y:state 64 F)dst:
memory s=memory x ->memory t=memory y ->Ybti x y dst ->Ybti s t dst.
Proof. intros A B;unfold Ybti;now rewrite A,B. Qed.
Lemma Yjjs {F}(s t:state 64 F)dst:
mapped s ->Ya s(strlit "dst")dst ->evaluate(YGa,s)=(None,t) ->Ybti s t dst.
Proof.
intros M Dst Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(YYK _ _ _ Look)as(tab & key & val & -> & T & K & V).
cbn[Ybmc extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "dst"))=Some(ValWord dst))in Dst;rewrite Dst in Args.
destruct(eval s(RField 1(Var Local(strlit "s"))));[|discriminate Args].
destruct(eval s(RField 2(Var Local(strlit "s"))));[injection Args as <-|discriminate Args].
right;exists(set_locals ls(dec_clock s)),z,key,val,rv;split;[exact M|split;[reflexivity|split;[exact T|split;[exact K|split;[exact V|split;[exact Exec|reflexivity]]]]]].
Qed.
Theorem YhlA {F}(x y:state 64 F)dst:
mapped x ->Ya x(strlit "dst")dst ->evaluate(YBM,x)=(None,y) ->Ybti x y dst.
Proof.
intros M D Body.
rewrite YbCU in Body;destruct(Yhj _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & item & z & u & Args & Look & Exec & Tail & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_item).
assert(Mz:memory z=memory x).
{ extensionality a;exact(YeWJ(Yh guestFn_htab_item) (set_locals ls(dec_clock x))z _ a(proj1 M)eq_refl(f_equal fst table_reader_effects)Exec). }
set(en:=set_var(strlit "s")item(set_locals(locals x)z))in Tail.
rewrite Ybgl in Tail;destruct(Ya3 _ _ _ _ Tail)as(mid & Guard & Advance).
pose proof(proj1(YbnC Yadh eq_refl _ _ Advance))as Same.
apply(YeCi x _ en mid dst);[exact(eq_sym Mz)|exact Same|].
rewrite guard_shape,evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval en item_guard)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Zero;cbn[negb]in Guard.
- rewrite evaluate_eqn in Guard;injection Guard as <-;left;reflexivity.
- apply(Yjjs en mid dst);[exact(YP _ _ _ _ Exec M)| |exact Guard].
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D.
Qed.
Theorem Yg7z {F}(s t:state 64 F)src dst rv:
mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 1) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->Ybti s t dst.
Proof.
intros M Src Dst One Run.
destruct(YlcJ s t src dst rv Src Dst One Run)as(x & y & Mx & Cx & Ax & D & Body & End).
apply(YeCi s t x y dst(eq_sym Mx)End);apply(YhlA x y dst);[split;[exact(eq_trans Cx(proj1 M))|exact(eq_trans Ax(proj2 M))]|exact D|exact Body].
Qed.
End QcFy.

Module Qdp2.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QIe QJm QwF QbkR Qbq Qap.
Import alignment.
Import Q2X QbGp.
Theorem YiRZ {F}(s t:state 64 F)parent tab key value ret:
mapped s ->YG parent ->Ybe9 s tab parent ->Ya s(strlit "t")tab ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists keys nodes ord,Yrn tab keys nodes ord parent 24 4 /\
YazH t tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Proof.
intros M Fr(keys & nodes & ord & Layout & Cells)T K V Run.
exists keys,nodes,ord;split;[exact Layout|].
assert(Ftab:YG tab).
{ pose proof(YgWa s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y0Y keys nodes ord) ->Yaj s tab i w).
{ intros i w Small Div In;exact(conj(Yca s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(YfTh s t tab(n2w 1)20 24 keys nodes ord(n2w 0)4(panSem.Word value)ret M T V);try exact Run.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
destruct(YdTg _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & Kroom & _).
unfold Yml;repeat first[exact Ranges|exact Apart|solve[apply Slots;try reflexivity;cbn;auto 12]|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End Qdp2.

Module Qdp3.
Import QgP.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QIe QJm QwF QbkR Qbq Qap.
Import alignment.
Import Q2X QbGp.
Import QcFy.
Definition YcBC {F}(s:state 64 F)tab parent:=
exists keys nodes ord,Yrn tab keys nodes ord parent 24 4 /\
YazH s tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Lemma Yg7v {F}(s t:state 64 F)tab parent:
memaddrs t=memaddrs s ->memory t=memory s ->YcBC s tab parent ->YcBC t tab parent.
Proof.
intros Dom Mem;unfold YcBC,YazH,Yml,Ydj,Ykm,Yfa,Yaj,Yj;now rewrite Dom,Mem.
Qed.
Import Qdp2.
Theorem Yevu {F}(s t:state 64 F)tab parent(P:footprint):
mapped t ->YG parent ->Ybe9 s tab parent ->Ybti s t tab ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
(Ybe9 t tab parent \/YcBC t tab parent) /\
forall a,P a ->memory t a=memory s a.
Proof.
intros Mt Fr Fresh[Mem|(en & fin & key & value & rv & Map & Mem & T & K & V & Run & Out)]Region.
- split;[left;unfold Ybe9,Yj;now rewrite Mem|now rewrite Mem].
- assert(Fen:Ybe9 en tab parent)by(unfold Ybe9,Yj;rewrite Mem;exact Fresh).
pose proof(YP _ _ _ _ Run Map)as Mf.
split;[right;eapply(Yg7v fin t);[exact(eq_trans(proj2 Mt)(eq_sym(proj2 Mf)))|exact Out|exact(YiRZ en fin parent tab key value rv Map Fr Fen T K V Run)]|].
destruct(YiR1 en fin parent tab key value rv P Map Fr Fen T K V Run Region)as(W & Sep & Write).
intros a A;rewrite Out,<-Mem;exact(Write a(Sep a A)).
Qed.
End Qdp3.

Module Qdp4.
Import lemmas.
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
Import Qa5s QcFy Qdz QtJ.
Inductive union_rounds {F}(dst:word 64):nat->state 64 F->state 64 F->Prop:=
| rounds_done(s t:state 64 F):memory t=memory s ->union_rounds dst O s t
| rounds_more n(s u t:state 64 F):mapped u ->Ybti s u dst ->union_rounds dst n u t ->union_rounds dst(S n)s t.
Lemma YkVk {F} dst n(s t x y:state 64 F):union_rounds dst n s t ->
memory x=memory s ->memory y=memory t ->union_rounds dst n x y.
Proof.
intros Path;revert x y;induction Path as[s t Same|n s u t Mu Step Tail IH];intros x y A B.
- constructor;rewrite B,Same,A;reflexivity.
- econstructor;[exact Mu|apply(YeCi x u s u dst A eq_refl Step)|apply(IH u y eq_refl B)].
Qed.
Lemma Yicc {F}(s t:state 64 F)dst i cap:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "i")i ->Ya s(strlit "cap")cap ->
evaluate(While Ybmf YBM,s)=(None,t) ->
union_rounds dst(N.to_nat(YfG cap-YfG i))s t.
Proof.
remember(YfG cap-YfG i)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i -> M D J C Run.
assert(G:eval st Ybmf=Some(ValWord(if Z.ltb(Zs i)(Zs cap)then n2w 1 else n2w 0))).
{ unfold Ybmf;cbn[eval];rewrite J,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(Z.ltb_spec(Zs i)(Zs cap))as[Less|Ge].
- cbn[ValWord bool_decide]in Run;destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YBM,dec_clock st))as[[r|]u]eqn:Row.
+ pose proof(YfQ YBM eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
+ assert(Lt:YfG i<YfG cap)by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia).
pose proof(YTR i 1(YfG cap)Lt ltac:(rewrite N.add_0_r;unfold YfG;apply N.mod_lt;discriminate))as Step.
assert(Count:N.to_nat(YfG cap-YfG i)=S(N.to_nat(YfG cap-YfG(i+n2w 1)%w)))by lia.
rewrite Count;econstructor;[exact(YP _ _ _ _ Row M)|exact(YhlA(dec_clock st)u dst M D Row)|].
apply(IH(YfG cap-YfG(i+n2w 1)%w)ltac:(lia)u(i+n2w 1)%w eq_refl(YP _ _ _ _ Row M));try exact Run.
* unfold Ya;rewrite(Ybl(strlit "dst")YBM eq_refl _ _ _ Row Logic.I);exact D.
* pose proof(YhS(strlit "i")YBM 1 eq_refl(dec_clock st)i J)as Next;now rewrite Row in Next.
* unfold Ya;rewrite(Ybl(strlit "cap")YBM eq_refl _ _ _ Row Logic.I);exact C.
- injection Run as <-;replace(N.to_nat(YfG cap-YfG i))with O by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia);constructor;reflexivity.
Qed.
Theorem YkO2 {F}(s t:state 64 F)src dst cap rv:
mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word cap ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
union_rounds dst(N.to_nat(YHN cap))s t.
Proof.
intros M Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & z & Read & Body & ->).
pose proof(YsV s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Ybmf YBM)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")cap)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ydl _ _ _ _ _ ltac:(intros a b v RunW;exact(YfQ(While Ybmf YBM)eq_refl a b _ RunW))Run)as(mid & Loop & End).
apply YoG in End;subst last.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst).
eapply(YkVk dst _ entry mid);[exact(Yicc entry mid dst(n2w 0)cap M D J C Loop)|reflexivity|reflexivity].
Qed.
End Qdp4.

Module QbJD.
Import QgP.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QIe QJm QwF QbkR Qbq Qap.
Import alignment.
Import Q2X QbGp.
Import QcFy.
Import Qack Qdp3 QbN9 Qdp4.
Lemma YgEs {F}(s t:state 64 F)tab parent(P:footprint):
mapped s ->YG parent ->YcBC s tab parent ->Ybti s t tab ->
(forall a,P a ->Ya6U parent a) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr State[Mem|(en & fin & key & value & rv & Map & Mem & T & K & V & Run & Out)]Region a A;[now rewrite Mem|].
destruct(Yg7v s en tab parent(eq_trans(proj2 Map)(eq_sym(proj2 M)))Mem State)as(keys & nodes & ord & Layout & Cells).
rewrite Out,<-Mem;exact(Yk33 en fin tab keys nodes ord parent key(panSem.Word value)rv Layout Fr Cells Map T K V Run a(Region a A)).
Qed.
Theorem YlDT {F}(s t:state 64 F)src dst parent rv(P:footprint):
mapped s ->YG parent ->Ybe9 s dst parent ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yj s src 24=panSem.Word(n2w 2) ->
(forall a,P a ->Ya6U parent a) ->
evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Fresh Src Dst Count Region Run.
pose proof(YkO2 s t src dst(n2w 2)rv M Src Dst Count Run)as Path.
change(union_rounds dst 2%nat s t)in Path.
inversion Path as[|n st u last Mu I1 Tail];subst.
inversion Tail as[|n st z last Mz I2 End];subst.
inversion End as[st last Mem|];subst.
destruct(Yevu s u dst parent P Mu Fr Fresh I1 Region)as([Empty|Singleton] & Keep).
- intros a A;rewrite Mem,(proj2(Yevu u z dst parent P Mz Fr Empty I2 Region)a A);exact(Keep a A).
- intros a A;rewrite Mem,(YgEs u z dst parent P Mu Fr Singleton I2 Region a A);exact(Keep a A).
Qed.
Definition Ye9a {F}(s:state 64 F)dst src parent:=
(Yj s src 24=panSem.Word(n2w 1) /\
(Ybe9 s dst parent \/YcBC s dst parent)) \/
(Yj s src 24=panSem.Word(n2w 2) /\Ybe9 s dst parent).
Theorem Yg8z {F}(s t:state 64 F)src dst parent rv(P:footprint):
mapped s ->YG parent ->Ye9a s dst src parent ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->
(forall a,P a ->Ya6U parent a) ->
evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr[(One & [Fresh|Singleton])|(Two & Fresh)]Src Dst Band Run.
- exact(proj2(Yevu s t dst parent P(YP _ _ _ _ Run M)Fr Fresh(Yg7z s t src dst rv M Src Dst One Run)Band)).
- exact(YgEs s t dst parent P M Fr Singleton(Yg7z s t src dst rv M Src Dst One Run)Band).
- exact(YlDT s t src dst parent rv P M Fr Fresh Src Dst Two Band Run).
Qed.
End QbJD.

Module QP2.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Import QxN Qbb8 Qkr Qbv Qdf Qbr QCx Qag QaV QtS Qj6 Qpp QbmP Qah Qce ProtectedGlobal Qaa.
Import Qak Qay QXO Q9B QoZ QjT Qa0R Q15 Q21 QaB Qav Qnr.
Import Parameters.
Import QbJD QIe Qyr Qxo.
Local Definition union_site:=match Ywg with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Definition Yuh {F}(start:state 64 F)(P:footprint):=
forall en dst src,reached Yc0 start(Yh guestFn_htab_union_into)en ->
Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->
Yj en src 24=panSem.Word(n2w 0) \/YdwJ en dst P \/
(exists ceiling,YG ceiling /\Ye9a en dst src ceiling /\
forall a,P a ->w2n a+8<=scratchStart \/w2n ceiling<=w2n a) \/
(exists okeys onodes oord ocap size stride,Ymt en dst okeys onodes oord ocap size stride /\
forall a,P a ->w2n Yy<=w2n a /\YEm a dst okeys onodes oord stride ocap).
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Theorem YjZK {F}(start s t:state 64 F)parent hp rv(P:footprint):
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
(forall a,P a ->a<>(parent+n2w 96)%w) ->Yuh start P ->
reached Yc0 start YSV s ->Yiy s parent P ->
evaluate(YSV,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(Yacx _ _ _ _ _ _ _ _ _ At Run)as(v1 & u1 & _ & A1 & B1 & Mt).
destruct(Yacx _ _ _ _ _ _ _ _ _ A1 B1)as(v2 & u2 & _ & A2 & B2 & M1).
destruct(Yacx _ _ _ _ _ _ _ _ _ A2 B2)as(v3 & u3 & _ & A3 & B3 & M2).
destruct(Yacx _ _ _ _ _ _ _ _ _ A3 B3)as(v4 & u4 & _ & A4 & B4 & M3).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq Yrt Ywg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Yc0 start(Seq Yrt Ywg)entry)in A4.
destruct(Ydl Yrt Ywg _ _ _ ltac:(intros a b v E;exact(YfQ Yrt eq_refl a b _ E))B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(YkOg start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_ & Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcM _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(Ya0E _ _ _ _ _ _(Ydy mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaB union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YoG in End;subst u4.
destruct(YaQ YI union_site b)as(j & W).
destruct(YBG _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached Yc0 start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling & Record & Small & Region)|(okeys & onodes & oord & ocap & size & stride & Ready & Inside)]]].
- rewrite(YfTj en fin src val S Empty Body);auto.
- exact(Yfgz en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yg8z en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High & Ap).
destruct(YenC en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_ & _ & Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
End QP2.

Module QbaU.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY.

Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Import Qap QZ Qdr QaL Qbjo QKb.
Import Qbrl QchV.
Import Qnr Qab QyE Qbq QaSl QbmP ProtectedGlobal Qah Qce QaE QAo Qqk Qm5 QbF.
Import Qad Qae QP2 QXO Q9B QxN.
Theorem YdbL {F}(s en z:state 64 F)parent child hp rv(P:footprint):
mapped s ->reached Yc0 s(Yh guestFn_incorporate_child_on_success)en ->
YG parent ->w2n child+280<=w2n parent ->YD s parent ->YD en parent ->Ya en(strlit "child")child ->
Yo s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->YzZ parent a /\a<>(parent+n2w 96)%w) ->
Yiy en parent P ->Yuh s P ->
evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yfb0 en z parent child rv(proj1 Me)Evc Ch Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Yca en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(YbxB en u parent P Fr Prefix Own)as Owned.
pose proof(YjZK s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(Yn _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.

Theorem YbzN {F}(s t:state 64 F)parent child hp(P:footprint):
mapped s ->YG parent ->w2n child+280<=w2n parent ->YD s parent ->Ya s(strlit "child")child ->
Yo s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->YzZ parent a /\a<>(parent+n2w 96)%w) ->
Yiy s parent P ->Yuh s P ->
evaluate(Yc0,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbQ9 Yc0 s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaQ YI Yc0 s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=YaLl s child)in *;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(YdbL s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
End QbaU.

Module Qams.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r QbaU Q9B QxN QP2.
Definition Ycup {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=
forall hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YbvN bs tx msg((old++fresh)++warm)parent in Yiy s parent P /\Yuh s P.
Theorem Yc0x {F} (s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Ya0 s parent previous ->
YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(Yiy s parent(YbvN bs tx msg((old++fresh)++warm)parent) /\Yuh s(YbvN bs tx msg((old++fresh)++warm)parent)) ->
evaluate(Yc0,s)=(None,t) ->
exists stop,w2n hp<=w2n stop /\YUE t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
Ya0 t parent previous /\(forall i,List.In i Yzi ->Yj t parent i=Yj s parent i) /\
(Yab s parent ->Yab t parent).
Proof.
intros M Fr Gap Ch Stack L(Own & Union)E;pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _).
destruct(YabK s t hp M Ptr Al Limit E)as(stop & P & A & Span).
pose proof(YbRa s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,YbvN bs tx msg((old++fresh)++warm)parent a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[Read| ->];[exact(Apart a Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(YbzN s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(YbvM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall a,YdbM bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;now left).
assert(Fields:forall i,List.In i Yzi ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>YbRb s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exists stop;split;[exact(proj1 Span)|split].
- apply(YbsN s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|intros a I;apply Keep;now left].
- split;[|split;[exact Fields|]].
+ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold YD;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
+ unfold Yab;
intros(fp & Fkey & Lo & Size & High);exists fp;rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));split;[exact Fkey|].
change(scratchStart<=w2n(theWord(Yj t parent 24)) /\w2n(theWord(Yj t parent 32))<=w2n(theWord(Yj t parent 40)) /\w2n(theWord(Yj t parent 24))+w2n(theWord(Yj t parent 40))<=w2n fp).
rewrite(Fields 24 ltac:(cbn;auto)),(Fields 32 ltac:(cbn;auto)),(Fields 40 ltac:(cbn;auto 8));auto.
Qed.
End Qams.

Module QbSM.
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
Import QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz QaA.
Import QYO Q39.
Import QrT.
Import Qjc Ql2 QPs QxW.
Import Qg6.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r QbaU Q9B QxN QP2.
Import Qams QKd QA6 Qcd QeE.
Definition Yb5V(ev:word 64):footprint:=fun a=>
exists i,List.In i[88;168;176] /\a=(ev+n2w i)%w.
Lemma YePX ev a:YG ev ->Yb5V ev a ->w2n ev<=w2n a.
Proof.
intros(_ & Fit & _)(i & I & ->);change(w2n ev+280<=2965299200)in Fit.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
Lemma Yj5N {F}(s:state 64 F)ev P:
YG ev ->Yiy s ev P ->Yiy s ev(Yb5V ev).
Proof.
intros Fr(l & data & count & cap & L & V & Low & High & Pos & Fit & Room & _).
exists l,data,count,cap;split;[exact L|split;[exact V|split;[exact Low|split;[exact High|split;[exact Pos|split;[exact Fit|split;[exact Room|]]]]]]].
intros a Cell Hit;pose proof(YePX ev a Fr Cell)as Bound.
destruct Hit as[(i & I & Eq)|Range];[rewrite Eq in Bound|lia].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Ylqt {F}(s t:state 64 F)ev child hp P:
mapped s ->YG ev ->w2n child+280<=w2n ev ->YD s ev ->Ya s(strlit "child")child ->
Yo s hp ->w2n hp<=w2n Yy ->Yiy s ev P ->
Yuh s(Yb5V ev) ->evaluate(Yc0,s)=(None,t) ->
forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Gap Ev Ch Ptr Limit Own Sites Run.
assert(Band:forall a,Yb5V ev a ->w2n a+8<=w2n hp \/w2n ev<=w2n a).
{ intros a H;right;exact(YePX ev a Fr H). }
assert(Away:forall a,Yb5V ev a ->YzZ ev a /\a<>(ev+n2w 96)%w).
{ intros a(i & I & ->);split;[intros j J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
intros i I;apply(YbzN s t ev child hp _ M Fr Gap Ev Ch Ptr Limit Band
ltac:(exists 88;cbn;auto)Away(Yj5N s ev P Fr Own)Sites Run).
exists i;split;[cbn;intuition congruence|reflexivity].
Qed.
Lemma YjZZ {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first parent a b ->
Ycup s parent bs pl rows n bo arr tx log builder msg fence first ->
Yuh s(Yb5V parent) ->
evaluate(Yc0,s)=(None,t) ->
YcZ t bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros M Fr Gap Ch(Stack & Ix) (_ & (floor & R) & Links)Sites Extra E.
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
destruct(Yc0x s t child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Fr Gap Ch Stack L(Sites _ _ _ _ L)E)as(stop & _ & (_ & It) & _).
split;[exact(proj1(proj1 It))|].
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _).
pose proof(Ylqt s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit Own Extra E)as Slots.
pose proof(YbRa s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,YbvN bs tx msg((old++fresh)++warm)parent a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros x[Read| ->];[exact(Apart x Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(YbzN s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(YbvM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall x,YhQ bs tx msg((old++fresh)++warm)x ->memory t x=memory s x)by(intros x Read;apply All;left;now left).
destruct Layout as(_ & _ & _ & _ & _ & _ & Top & First & _ & _ & _ & _ & Warm & Group & _).
destruct(YSu s hp floor parent msg old fresh warm a b _ Warm Group R Links)as(-> & _).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(P:forall r,List.In r[a;b] ->YaM s floor r ->YaM t floor r).
{ intros r Member Row;apply(Yed s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)parent i=Y8(memory s)parent i)by(intros i J;unfold Y8;f_equal;exact(Slots i J)).
assert(H:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i J;unfold Y8;f_equal;apply Keep;right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa & Pb & Wa & Wb & Ra & Rb & Sep).
split;[exists floor;unfold YeH;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto)Ra)(conj(P b ltac:(cbn;auto)Rb)Sep))))))|].
unfold Ybf in *;rewrite !C,!H by auto;exact Links.
Qed.
End QbSM.

Module QZf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QY QfB.
Open Scope N_scope.
Definition YYH {F}(s:state 64 F)parent lower:=
exists l data count cap,Yj s parent 88=panSem.Word l /\YfF s l data count cap /\
0<cap /\count<=cap /\lower<=w2n data /\w2n data+8*cap<=w2n l /\w2n l+24<=w2n parent.



Lemma Yk4d {F}(s:state 64 F)parent lower smaller:
smaller<=lower ->YYH s parent lower ->YYH s parent smaller.
Proof.
intros Le(l & data & n & cap & Slot & Vec & Pos & Fit & Low & Span & End).
exists l,data,n,cap;exact(conj Slot(conj Vec(conj Pos(conj Fit(conj(N.le_trans _ _ _ Le Low)(conj Span End)))))).
Qed.
Lemma YaZV {F}(s t:state 64 F)parent lower:
memory t=memory s ->YYH s parent lower ->YYH t parent lower.
Proof.
intros Same(l & data & n & cap & Field & Vec & Rest);exists l,data,n,cap.
unfold YfF,Yj in Field,Vec|-*;rewrite Same;exact(conj Field(conj Vec Rest)).
Qed.
Definition YbWy {F}(s:state 64 F)parent:=exists rec,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\
YYH s parent(w2n rec+104).
End QZf.

Module Q9C.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Import Qpb QV2 QabL QdN QgR Qcj Q6q.
Import Qeg.
Import QcK Qbq QcZ QbA QJ8.
Import Qag QoH Qai.


Import QIK QaL Qamn QBE Qoq.
Import QiH.
Import QAM QgW Qcd Q9y Qbjo Qnr QKb.
Import QbSL.
Import QbSM Qams QP2 QQd.
Import Q9B QxN QZf Q8r QdL QbJD QwF Qa0R Qyr Qxo QjT.



Definition YenA {F}(en:state 64 F)dst(P:footprint):=
forall u key val,reached(Yh guestFn_htab_union_into)en(Yh guestFn_htab_set)u ->Ya u(strlit "t")dst ->
Ya u(strlit "key")key ->Ya u(strlit "value")val ->
forall z rv,evaluate(Yh guestFn_htab_set,u)=(Some(panSem.Return rv),z) ->
forall a,P a ->memory z a=memory u a.

Lemma YdWO {F}(en:state 64 F)dst(P Q:footprint):
(forall a,P a ->Q a) ->YenA en dst Q ->YdwJ en dst P.
Proof.
intros Incl Keep u key val Visit T K V;right;intros z rv Run.
exists(fun a=>memory z a<>memory u a);split.
- intros a A Diff;exact(Diff(Keep u key val Visit T K V z rv Run a(Incl a A))).
- intros a H;destruct(classic(memory z a=memory u a));tauto.
Qed.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=
forall en dst src,reached Yc0 s(Yh guestFn_htab_union_into)en ->
Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->
Yj en src 24=panSem.Word(n2w 0) \/Ye9a en dst src parent \/
(YenA en dst(fun a=>YhQ bs tx msg items a \/ w2n parent<=w2n a)) \/
(YdwJ en dst(YbvN bs tx msg items parent) /\
exists keys nodes ord cap size stride,Ymt en dst keys nodes ord cap size stride /\
Yrn dst keys nodes ord parent stride cap).
End Q9C.

Module QTi.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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
Definition YMc {F}(s:state 64 F)tab stride a:=
forall keys nodes ord cap,Yj s tab 32=panSem.Word keys ->
Yj s tab 40=panSem.Word nodes ->Yj s tab 48=panSem.Word ord ->
Yj s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->
Ysv a keys((cap+1)*stride) /\Ysv a nodes((cap+1)*32) /\Ysv a ord((cap+1)*8).

Theorem Yip9 {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n a+8<=scratchStart ->YMc s tab stride a ->
memory t a=memory s a \/Yj s tab 64=Yj s tab 80.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M T K V Run Low Clear.
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:Y4z tab keys nodes ord stride cap)by(unfold Y4z;lia).
assert(Ap:YEm a tab keys nodes ord stride cap).
{ split;[left;change(scratchStart<=w2n tab)in Hi;lia|].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- left;assert(Empty:Yd5 s tab)by exact(proj2 Rs).
pose proof(Ydtx s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold Ysv in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(Ya5q a nodes next cap ltac:(lia)R3 Sn Int).
+ exact(YdIW a ord pos cap ltac:(lia)R4 So Ord).
+ cbn in In;subst a;apply(Ybsr _ tab i ltac:(lia)R1 St);reflexivity.
- destruct(YkbP s t tab keys nodes ord pos next root b a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width O Rr
ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run)as[Keep|Full].
+ now left.
+ right;assert(N:w2n next=cap)by lia.
rewrite(proj2(Head 64 next ltac:(auto))),(proj2(Head 80(n2w cap)ltac:(auto))).
now rewrite <-N,n2w_w2n.
Qed.

Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation set_body := (Yh guestFn_htab_set).

Lemma Ydrj {F}(en u:state 64 F)tab keys nodes ord cap size stride:
mapped en ->Ya en(strlit "dst")tab ->
Ymt en tab keys nodes ord cap size stride ->
reached union_body en set_body u ->Ymt u tab keys nodes ord cap size stride.
Proof.
intros M Dst Ready Hit.
destruct(YapF en u tab(proj1 M)Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(Ymt(Yl u)tab keys nodes ord cap size stride);rewrite Eq.
refine(YcEH en(fun st=>Ymt st tab keys nodes ord cap size stride)
(proj1 M)_ YGa c Ready Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YapF en entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
exact(proj1(Ya3G entry finish tab keys nodes ord key cap size stride(Word val)rv R
(path_mapped _ _ _ _ M At)T K V Set_)).
Qed.

Import QaL.
Definition Ygmm {F}(en:state 64 F)tab stride(P:footprint):=
forall u key val,reached union_body en set_body u ->
Ya u(strlit "t")tab ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->
forall a,P a ->YMc u tab stride a /\
(Yj u tab 64=Yj u tab 80 ->
forall z rv,evaluate(set_body,u)=(Some(panSem.Return rv),z) ->memory z a=memory u a).

Theorem Ydrk {F}(en:state 64 F)tab keys nodes ord cap size stride parent(P:footprint):
mapped en ->Ya en(strlit "dst")tab ->
Ymt en tab keys nodes ord cap size stride ->
Yrn tab keys nodes ord parent stride cap ->
(forall a,P a ->w2n a+8<=scratchStart) ->
Ygmm en tab stride P ->
YenA en tab(fun a=>P a \/w2n parent<=w2n a).
Proof.
intros M Dst Ready Order Low Sites u key val At T K V z rv Run a[A|Above];
pose proof(path_mapped _ _ _ _ M At)as Mu;
pose proof(Ydrj en u tab keys nodes ord cap size stride M Dst Ready At)as R.
- destruct(Sites u key val At T K V a A)as(Clear & Crossing).
destruct(Yip9 u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run(Low a A)Clear)as[Keep|Full].
+ exact Keep.
+ exact(Crossing Full z rv Run).
- destruct Order as(Lo & ON & NK & KT & TP).
apply(YaqO u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run).
+ change(scratchStart<=w2n a);lia.
+ unfold YEm,Ysv;lia.
Qed.
End QTi.

Module Qdp5.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG QaY Qap Qdl Qik Qbc.
Import Qac5 Qch4 QbN9 QsR QuM Qabh Qacj QOA QMh QvE QgP Qac QabS Q8E QKv QGK QOt QmM QsO Qd0 Qack Q9A.
Import QLC QabF QwH QlN Qadf QaI Qk9 Qacg Qds Qbd Qa7 QZ.

Import Qabf QkN Qxo QfZ Qbc QaF Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2o QXo.
Definition YdFn {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
Yam7 s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n heap ->(forall off,YFK off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma YeHU {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->YFK off ->(forall s:state 64 F,YwB s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@YdFn F cap stride q ->@YdFn F cap stride(YacV key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(YbZ1 key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & u & v & w & fin & Ew & _ & Space & Mu & _ & _ & _ & _ & _ & Keep & _ & Copy & _ & _ & End & Result & _).
rewrite <-Result,(Rest w fin tab next ret Rt Ew End a ltac:(lia)Apart),(Keep a(Apart off Ho)),(Copy a(or_introl High)),Mu;reflexivity.
Qed.
Lemma Yjz2 {F} cap stride:@YdFn F cap stride Yarj.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(YcR1 s t tab heap cap stride ret Entry E a);apply Apart;unfold YFK;lia.
Qed.
Theorem YiXb {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n heap ->(forall off,YFK off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@YdFn F cap stride YN9).
{ unfold YN9;apply(YeHU _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YFK;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(YeHU _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YFK;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(YeHU _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YFK;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yjz2. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yam7,YwB,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
Lemma YiWZ {F}(s t:state 64 F)tab heap cap stride next:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Ydj s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
Ya t(strlit "t")tab /\Ydj t tab(n2w 0)next(2*cap)stride /\
(exists ns,Yaj t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n Yy) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf4f en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap & Keep).
destruct(Yf4g en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns & Ns & Lo & Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(YiXb en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\Yj mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
Theorem YjL8 {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Ydj t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,Yaj t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n Yy) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,(YFK off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(YiWZ two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
as(Tu & Hu & (ns & (Du & Su) & Lo & Up) & Frame).
destruct(Ydvu u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(YaNU u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+ change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+ change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply Ydg in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
End Qdp5.

Module Qdp6.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG QaY Qap Qdl Qik Qbc.
Import Qac5 Qch4 QbN9 QsR QuM Qabh Qacj QOA QMh QvE QgP Qac QabS Q8E QKv QGK QOt QmM QsO Qd0 Qack Q9A.
Import QLC QabF QwH QlN Qadf QaI Qk9 Qacg Qds Qbd Qa7 QZ.

Import Qabf QkN Qxo QfZ Qbc QaF Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2o Qdp5.
Theorem YjL1 {F}(s t:state 64 F)tab heap cap stride next bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,Yaj t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n Yy) /\
(forall cell,w2n cell+8<=w2n heap ->Ysv cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(YjL8 entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & Lo & Up) & Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
assert(Nsp:Yaj pre tab 40 ns)by exact Ns.
destruct(YbsV pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall cell,w2n Yy<=w2n cell ->~YTo ns next cell).
{ intros cell High;apply(Ya5q cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact(conj Lo Up)].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YUG by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell Low Apart;change(memory fin cell=memory s cell).
rewrite Writes,YUG by(apply(Ya5q cell ns next(2*cap)Bound Rn);left;lia).
change(memory z cell=memory s cell);apply Keep;[exact Low|].
intros off O;apply Ybsr;[unfold YFK in O;lia|exact Rt|exact Apart].
Qed.
Theorem YiXG {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->
Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
Ydj s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
YjO cap stride ->YjW cap stride ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
w2n a+8<=w2n heap ->Ysv a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run Low Apart.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YjL1 entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Lo & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by exact(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Room:Y4z tab ns ns ns 32(2*cap))by(unfold Y4z;repeat split;lia).
assert(Ap:YEm a tab ns ns ns 32(2*cap))by(unfold YEm,Ysv;repeat split;[exact Apart|left;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(YeZz pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yav;[discriminate|assumption]).
- exact(Keep a Low Apart).
Qed.
Theorem Yikx {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->
YjO cap stride ->YjW cap stride ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run Low.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:w2n next<=cap)by lia.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & Gz & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Room as(Rt & Rk & Rn & Ro);destruct Ap as(St & Sk & Sn & So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(YiXG pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact Low;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try(rewrite Ni;lia);try lia;try apply YaS;try(apply Yav;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(YeK4 entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma Yjf2 {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->YjO cap stride ->YjW cap stride ->
Ypf s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(Ywq 40)=Some(ValWord nodes) ->eval s(Ywq 56)=Some(ValWord root) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run Low.
destruct(YbIy s t Yka nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:Yml u tab keys nodes ord pos size stride cap)
by(change(Yml(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydj u tab(n2w 0)next cap stride)
by(change(Ydj(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yo u heap)by(unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yikx u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail Low).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yh7i {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->YjO cap stride ->YjW cap stride ->w2n a+8<=w2n heap ->
Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
Yaj s tab 40 nodes ->Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord ka) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large Low O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yei4 s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)
as[Kept|(No & f & g & d & fin & Dsm & New & Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Yml pre tab keys nodes ord pos size stride cap)by(change(Yml(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydj pre tab(n2w 0)next cap stride)by(change(Ydj(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Ypf pre nodes(n2w size*n2w 8)%w live tag)by(change(Ypf(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yo pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yjf2 pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(Ydn _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New Low).
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem YkbQ {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->YjO cap stride ->YjW cap stride ->w2n a+8<=w2n heap ->
Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large Low O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb26 entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf & -> & Valid & _).
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ym6 eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Ysg,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yo st0 heap)by(unfold Yo;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 YpW=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(Yh7i st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(Yml(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large Low ltac:(change(Ypf(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B
ltac:(change(Yaj(Yl st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(Yaj(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qdp6.

Module Q9D.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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
Import QTi Qdp6.
Theorem YaUJ {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaG(w2n a+8)(globals s) ->YMc s tab stride a ->
memory t a=memory s a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M T K V Run(hp & Hpg & Low & Up)Clear.
destruct(YavG cap stride Cb Sb)as(Fit & Large).
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:Y4z tab keys nodes ord stride cap)by(unfold Y4z;lia).
assert(Ap:YEm a tab keys nodes ord stride cap).
{ split;[left;lia|].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- assert(Empty:Yd5 s tab)by exact(proj2 Rs).
pose proof(Ydtx s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold Ysv in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(Ya5q a nodes next cap ltac:(lia)R3 Sn Int).
+ exact(YdIW a ord pos cap ltac:(lia)R4 So Ord).
+ cbn in In;subst a;apply(Ybsr _ tab i ltac:(lia)R1 St);reflexivity.
- apply(YkbQ s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large Low O Rr
ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.


Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation set_body := (Yh guestFn_htab_set).
Lemma YhlG {F}(en u:state 64 F)tab low:
mapped en ->Ya en(strlit "dst")tab ->YaG low(globals en) ->
reached union_body en set_body u ->YaG low(globals u).
Proof.
intros M Dst Floor Hit.
destruct(YapF en u tab(proj1 M)Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(YaG low(globals(Yl u)));rewrite Eq.
refine(YcEH en(fun st=>YaG low(globals st))
(proj1 M)_ YGa c Floor Site eq_refl).
intros entry finish rv At Set_ R.
exact(YabM entry finish set_body _ low ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M At)R Set_(or_intror(ex_intro _ rv eq_refl))).
Qed.

Import QaL.
Lemma Ygml {F}(en:state 64 F)tab keys nodes ord cap size stride(P:footprint):
mapped en ->Ya en(strlit "dst")tab ->
Ymt en tab keys nodes ord cap size stride ->
(forall a,P a ->YaG(w2n a+8)(globals en)) ->
(forall u,reached union_body en set_body u ->forall a,P a ->YMc u tab stride a) ->
Ygmm en tab stride P.
Proof.
intros M Dst Ready Floor Arrays u key val Hit T K V a A.
pose proof(Arrays u Hit a A)as Clear;split;[exact Clear|intros _ z rv Run].
exact(YaUJ u z tab keys nodes ord key a cap size stride(Word val)rv
(Ydrj en u tab keys nodes ord cap size stride M Dst Ready Hit)
(path_mapped _ _ _ _ M Hit)T K V Run(YhlG en u tab _ M Dst(Floor a A)Hit)Clear).
Qed.
End Q9D.

Module Q3h.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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
Lemma YdD0 {F}(s:state 64 F)tab keys nodes ord pos next root size stride cap live tag a:
Y76 s tab keys nodes ord pos next root size stride cap live tag ->
cap<dimword 64 ->
Ysv a keys((cap+1)*stride) /\Ysv a nodes((cap+1)*32) /\Ysv a ord((cap+1)*8) ->
YMc s tab stride a.
Proof.
intros(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _)Small Apart k n o c K N O C Limit.
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O.
rewrite(proj2(Head 80(n2w cap)ltac:(auto)))in C.
injection K as <-;injection N as <-;injection O as <-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
now subst c.
Qed.
Theorem YenB {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaG(w2n a+8)(globals s) ->YMc s tab stride a ->
YMc t tab stride a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M T K V Run(base & Base & Low & _)Clear.
destruct(YavG cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Apart:Ysv a keys((cap+1)*stride) /\Ysv a nodes((cap+1)*32) /\Ysv a ord((cap+1)*8)).
{ destruct Post as(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(YdD3 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
exact(YdD0 t tab keys nodes ord pos' next' root' size stride cap _ _ a Post' Small Apart).
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yc15 s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ exact(YdD0 t tab keys nodes ord pos next root size stride cap _ _ a Same Small Apart).
+ destruct Arr as(_ & _ & _ & B1 & B2 & _).
rewrite Hpg in Base;injection Base as <-.
apply(YdD0 t tab hp ns os _ _ root' size stride(2*cap)_ _ a Post' Small2).
unfold Ysv;repeat split;left;lia.
Qed.

Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation set_body := (Yh guestFn_htab_set).
Theorem YhlF {F}(en u:state 64 F)tab keys nodes ord cap size stride a:
mapped en ->Ya en(strlit "dst")tab ->
Ymt en tab keys nodes ord cap size stride ->
YaG(w2n a+8)(globals en) ->YMc en tab stride a ->
reached union_body en set_body u ->YMc u tab stride a.
Proof.
intros M Dst Ready Floor Init Hit.
destruct(YapF en u tab(proj1 M)Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(YMc(Yl u)tab stride a);rewrite Eq.
refine(YcEH en(fun st=>YMc st tab stride a)
(proj1 M)_ YGa c Init Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YapF en entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
exact(YenB entry finish tab keys nodes ord key a cap size stride(Word val)rv
(Ydrj en entry tab keys nodes ord cap size stride M Dst Ready At)
(path_mapped _ _ _ _ M At)T K V Set_(YhlG en entry tab _ M Dst Floor At)R).
Qed.

Lemma YeAl {F}(en:state 64 F)tab keys nodes ord cap size stride parent a:
Ymt en tab keys nodes ord cap size stride ->
Yrn tab keys nodes ord parent stride cap ->
w2n a+8<=scratchStart ->
(forall ns,Yj en tab 40=panSem.Word ns ->w2n ns<scratchStart ->
YMc en tab stride a) ->
YMc en tab stride a.
Proof.
intros(k & n & o & pos & next & root & tag & c & Post & _ & _ & _ & _ & _ & _ & Cb & _ & _ & _ & _ & _ & _ & Place)
(Lo & ON & NK & KT & TP)Low Heap.
destruct Place as[(-> & -> & -> & -> & _)|(_ & _ & NO & (hp & _ & End & Hi))].
- apply(YdD0 en tab keys nodes ord pos next root size stride cap _ _ a Post
ltac:(change(dimword 64)with 18446744073709551616;lia)).
unfold Ysv;repeat split;left;lia.
- destruct Post as(_ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
apply(Heap n(proj2 Ns));change(w2n hp<=scratchStart)in Hi;lia.
Qed.
End Q3h.

Module Q2M.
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
Import QT QN QU QaX Qat Qmo Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNq Qb9D QY Qak.
Import Parameters.
Import QwF QaF QaJ Qa7 QgV.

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
Import QN QU QaX QhP Qat Qgk QaF.
Import alignment.

Import Qmo QJm QIe QhP.

Lemma YbkG {F} name expr tail(s t:state 64 F)fp sp ret :
code s=Yi -> FLOOKUP(globals s)Yzw=Some(ValWord fp) ->
FLOOKUP(globals s)scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> YcFY expr=true ->
evaluate(DecCall name One(strlit "scratch_alloc") [expr]tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s |+ (name,ValWord ptr) /\ memory u=memory s /\ code u=Yi /\
globals u=globals s |+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr /\ w2n ptr+w2n bytes<=w2n sp /\ aligned 3 ptr=true /\
memory t=memory last /\ globals t=globals last /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & A & L & Alloc & Run & ->).
cbn[extra.OPT_MMAP]in A;destruct(eval s expr)as[v|]eqn:V in A;try discriminate A;injection A as <-.
destruct(Yfj1 _ _ _ Arg V)as[bytes ->];unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya bytes _ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)scratch_key=Some(ValWord p))in S0;rewrite Sp in S0;injection S0 as <-.
change(FLOOKUP(globals s)Yzw=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(Ypx bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact(eq_trans Cz C)|apply Room,Order|].
unfold Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->Yj u tab i=if N.eq_dec i off then panSem.Word val else Yj s tab i.
Proof.
intros T V E i Small Off;destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ T)V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply Ydg in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(YcM _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;
destruct(Ybi _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.

Theorem Yiqb {F}(s t:state 64 F)tab fp parent ret:
code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n tab ->w2n tab+88<=w2n parent ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord tab) ->
Ya s(strlit "t")tab ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "stride")(n2w 24) ->
Ya s(strlit "cap")(n2w 4) ->Ya s(strlit "ncap")(n2w 4) ->
evaluate(QNq.table_fields,s)=(Some(panSem.Return ret),t) ->
exists keys nodes ord,ret=ValWord tab /\Yrn tab keys nodes ord parent 24 4 /\aligned 3 nodes=true /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros Code Floor Order Roof Fp Sp T KL Str Cap Ncap Run;cbv[QNq.table_fields Yccw Yh guestFn_htab_new_scratch body]in Run.
record_field tab 0(n2w 20:word 64)Run Code s0 R0 C0 Field0.
record_field tab 8(n2w 24:word 64)R0 C0 s1 R1 C1 Field1.
record_field tab 16(n2w 4:word 64)R1 C1 s2 R2 C2 Field2.
record_field tab 24(n2w 0:word 64)R2 C2 s3 R3 C3 Field3.
lazymatch type of R3 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(YbkG key e tail s3 t fp tab ret C3 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R3)as(s4 & last4 & keys & bytes4 & Value4 & Loc4 & Mem4 & C4 & Gl4 & Low4 & Span4 & Al4 & Back4 & Gb4 & R4);
assert(E4:eval s3 e=Some(ValWord(n2w 120)))by resolve_local end.
rewrite E4 in Value4;injection Value4 as <-;change(w2n keys+120<=w2n tab)in Span4.
assert(Field4:forall i,Yj s4 tab i=Yj s3 tab i)by(unfold Yj;now rewrite Mem4).
record_field tab 32(keys)R4 C4 s5 R5 C5 Field5.
lazymatch type of R5 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(YbkG key e tail s5 last4 fp keys ret C5 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R5)as(s6 & last6 & nodes & bytes6 & Value6 & Loc6 & Mem6 & C6 & Gl6 & Low6 & Span6 & Al6 & Back6 & Gb6 & R6);
assert(E6:eval s5 e=Some(ValWord(n2w 160)))by resolve_local end.
rewrite E6 in Value6;injection Value6 as <-;change(w2n nodes+160<=w2n keys)in Span6.
assert(Field6:forall i,Yj s6 tab i=Yj s5 tab i)by(unfold Yj;now rewrite Mem6).
record_field tab 40(nodes)R6 C6 s7 R7 C7 Field7.
lazymatch type of R7 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(YbkG key e tail s7 last6 fp nodes ret C7 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R7)as(s8 & last8 & ord & bytes8 & Value8 & Loc8 & Mem8 & C8 & Gl8 & Low8 & Span8 & Al8 & Back8 & Gb8 & R8);
assert(E8:eval s7 e=Some(ValWord(n2w 40)))by resolve_local end.
rewrite E8 in Value8;injection Value8 as <-;change(w2n ord+40<=w2n nodes)in Span8.
assert(Field8:forall i,Yj s8 tab i=Yj s7 tab i)by(unfold Yj;now rewrite Mem8).
record_field tab 48(ord)R8 C8 s9 R9 C9 Field9.
record_field tab 56(n2w 0:word 64)R9 C9 s10 R10 C10 Field10.
record_field tab 64(n2w 1:word 64)R10 C10 s11 R11 C11 Field11.
record_field tab 72(n2w 0:word 64)R11 C11 s12 R12 C12 Field12.
record_field tab 80(n2w 4:word 64)R12 C12 s13 R13 C13 Field13.
assert(LastT:Ya s13(strlit "t")tab)by resolve_local.
rewrite evaluate_eqn in R13;cbn[evaluate_body eval]in R13;rewrite LastT in R13;destruct(_<=?_)in R13;[injection R13 as <- <-|discriminate R13].
exists keys,nodes,ord;split;[reflexivity|split;[unfold Yrn;change((4+1)*8)with 40;change((4+1)*32)with 160;change((4+1)*24)with 120;lia|split;[exact Al6|]]].
split;[|split;[rewrite Gb4,Gb6,Gb8;change(FLOOKUP(globals s13)scratch_key=Some(ValWord ord));resolve_global|lia]].
intros i w In;unfold Yj;rewrite Back4,Back6,Back8;change(Yj s13 tab i=panSem.Word w).
assert(Small:i<88).
{ clear - In;unfold Y0Y in In;repeat destruct In as[In|In];
[..|contradiction];injection In as <- <-;reflexivity. }
rewrite(Field13 i Small eq_refl),(Field12 i Small eq_refl),(Field11 i Small eq_refl),
(Field10 i Small eq_refl),(Field9 i Small eq_refl),(Field8 i),(Field7 i Small eq_refl),
(Field6 i),(Field5 i Small eq_refl),(Field4 i),(Field3 i Small eq_refl),
(Field2 i Small eq_refl),(Field1 i Small eq_refl),(Field0 i Small eq_refl).
clear - In;unfold Y0Y in In;repeat destruct In as[In|In];
[..|contradiction];injection In as <- <-;reflexivity.
Qed.
Theorem Yg2D {F}(s t:state 64 F)fp sp ret:
code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->
evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(YbkG(strlit "t")(panLang.Const(n2w 88))Yccw s t fp sp ret C Fp Sp Order eq_refl Run)
as(entry & last & tab & bytes & Val & L & _ & Ce & G & Low & Ext & At & Mt & Gt & Tail).
injection Val as <-;change(w2n tab+88<=w2n sp)in Ext.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride & u & Str & T & ->).
assert(Str24:stride=ValWord(n2w 24)).
{ cbn[eval extra.OPT_MMAP]in Str;rewrite L,FLOOKUP_UPDATE,Key in Str;injection Str as <-;vm_compute;reflexivity. }
subst stride;destruct(returned_decl _ _ _ _ _ _ _ T)as(cap & z & Value & Guard & ->).
cbn[eval set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Value;injection Value as <-.
lazymatch type of Guard with evaluate(_,?en)=_=>set(st:=en)in Guard end.
assert(Ncap:Ya st(strlit "ncap")(n2w 4))by reflexivity.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;cbn[evaluate_body]in Guard.
assert(Tb:Ya st(strlit "t")tab /\Ya st(strlit "key_len")(n2w 20) /\Ya st(strlit "stride")(n2w 24) /\Ya st(strlit "cap")(n2w 4)).
{ unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct Tb as(Tb & K & S & P).
destruct(Yiqb st z tab fp sp ret Ce Floor Low Ext ltac:(change(FLOOKUP(globals entry)Yzw=Some(ValWord fp));rewrite G,FLOOKUP_UPDATE;exact Fp)ltac:(change(FLOOKUP(globals entry)scratch_key=Some(ValWord tab));rewrite G,FLOOKUP_UPDATE;reflexivity)Tb K S P Ncap Guard)as(keys & nodes & ord & -> & Layout & An & Fields & Cur & Fo).
exists tab,keys,nodes,ord;split;[reflexivity|split;[exact At|split;[exact An|split;[exact Layout|split;[intros i w In;unfold Yj;rewrite Mt;exact(Fields i w In)|split;[rewrite Gt;exact Cur|exact Fo]]]]]].
Qed.

Theorem Yk3G {F}(s t:state 64 F)fp sp ret:
code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->
evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w).
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yg2D s t fp sp ret C Floor Order Fp Sp Key Cap Run)
as(tab & keys & nodes & ord & Ret & At & An & Layout & Fields & _).
exists tab,keys,nodes,ord;exact(conj Ret(conj At(conj An(conj Layout Fields)))).
Qed.
End Q2M.

Module Q3c.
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
Import QT QN QU QaX Qat Qmo Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNq Qb9D QY Qak.
Theorem Ye5v {F} (s t:state 64 F)fp sp keylen cap ret :
code s=Yi -> Ya s(strlit "key_len")keylen -> Ya s(strlit "cap")cap ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab,ret=ValWord tab /\Yj t tab 24=panSem.Word(n2w 0).
Proof.
intros C Key Cap Fp Sp Ord E.
destruct(YcAK(strlit "t")(panLang.Const(n2w 88))Yccw s t fp sp ret C Fp Sp Ord eq_refl E)
as(entry & last & base & bytes & Vbytes & L & M & Cu & Gu & Low & Ext & Mt & Gt & Tail).
injection Vbytes as <-.
assert(A:YaRy entry(globals s)fp base)by exact(conj Gu(conj Fp Low)).
assert(Room:w2n base+88<=dimword 64)by(change(w2n base+88<=w2n sp)in Ext;pose proof(w2n_lt sp);lia).
unfold Yj;rewrite Mt.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & V & T & ->).
destruct(Yxb _ _ _ _ V)as(stride & ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v & z & Vc & Guard & ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")cap)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord]in Guard.
assert(Fields:exists(st:state 64 F),code st=code entry /\ globals st=globals entry /\ memory st=memory entry /\
Ya st(strlit "t")base /\ YBo table_names st /\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context[if negb ?b then _ else _]=>destruct(negb b)in Guard end.
- rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+ unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;
unfold before;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first[reflexivity|exact Key|exact Cap].
- rewrite(evaluate_eqn panLang.Skip)in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+ unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;
unfold before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first[reflexivity|exact Key|exact Cap]. }
destruct Fields as(st & Cst & Gst & Mst & Base & Scalars & Done).
assert(Ast:YaRy st(globals s)fp base)by(unfold YaRy;rewrite Gst;exact A).
pose proof(Ye5n _ _ _ _ Yhgh st z _ _ _ _ _(eq_trans Cst Cu)Ast Base Scalars Room Done)as(Ret & _).
exists base;split;[exact Ret|].
assert(Cursors:YcAI st fp base).
{ unfold YcAI;rewrite Gst,Gu,!FLOOKUP_UPDATE;auto. }
exact(Yk3L st z base fp base ret(eq_trans Cst Cu)Cursors Base Scalars ltac:(discriminate)Done).
Qed.
End Q3c.

Module QXZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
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
Import QcW QXi Qkw Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Import Qa2 ProtectedGlobal QXC Q0x Qmc QSA QRS.
Import QIe QJm QwF.
Import Q2M Qyr QaS QQ.
Definition YeUe {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab /\w2n tab+88<=w2n child /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord child 24 4 /\
forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w) /\
(Ybd t ->Yj t child 136=panSem.Word tab).

Lemma YhNT {F}:YbEv(@YeUe F)Ydcg.
Proof.
intros s t child msg ret M(fp & sp & Fp & Sp & Ord)E Msg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & rv & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Ye5v entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab & -> & Count).
destruct(Ycaq entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)
as(base & low & [= <-] & Lo & Hi & Ext & G & _).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child /\Ya pre(strlit "del")tab /\Ya pre(strlit "msg")msg)
by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew & Dw & Mw).
destruct(YbE pre u _(Var Local(strlit "del"))_ _(Ybc pre _ child(n2w 136)Ew)Dw Put)as(_ & Pub & Other).
destruct(Ybi _ _ _ _ Put)as(L & Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YP _ _ _ _ Put(YP _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yq by lia;lia).
destruct(Yb92 u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last & Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yk3G entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' & keys & nodes & ord & [= <-] & At & An & Layout & Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split.
+ unfold Yrn in *;intuition lia.
+ intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y0Y in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Yb92 u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)as(_ & Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
- intros(w & End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbD _ _(Ybw _ 1)Yauv _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x & X & Y & H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(YdUv u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+ exact Pub.
+ intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+ split;[rewrite Yq by lia;lia|reflexivity].
+ exact Tail.
Qed.
Theorem YiP0 {F}(s t:state 64 F)msg ret:
mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdS(w2n child)(globals t) /\YdJ child /\YeUe t child.
Proof.
apply(Ycnp YeUe).
apply(Ydn8 _ 4 after_bitmap eq_refl eq_refl).
exact YhNT.
Qed.



 
End QXZ.

Module Q3s.
Import Parameters.
Import Qap.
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
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import QaF QcW Qhz Qb1 QLw QaL QSA QbF QbK Q15.
Import QwF QIe QJm Q2X QRS Qmo Qaw.
Definition YlUY(tab keys nodes ord:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Y0Y keys nodes ord) /\a=(tab+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(Y0Y keys nodes ord) ->m(tab+n2w i)%w=panSem.Word w|}.
intros m n Same Read i w At;rewrite Same;[exact(Read i w At)|exists i,w;auto].
Defined.
End Q3s.

Module Q3i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QT QN QU QY QZI Qat QRS QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QXZ QSA QbF Q1i Q2k QOX QNq Qa2 QXC Qb1 QZf QfB QbA.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Yc2X {F}(t:state 64 F)(e:word 64):=exists l data tab,
Yj t e 88=panSem.Word l /\Yj t l 0=panSem.Word data /\w2n tab+88<=w2n data /\w2n data<=w2n l /\
(Ybd t ->Yj t e 136=panSem.Word tab).

Theorem Yhy2 {F}(s t:state 64 F)fp e msg rv:
mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->Yc2X t e.
Proof.
intros M(sp & Fp & Sp & Ord & Ceiling)Ev Mg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YeK1 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(YcM _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e /\Ya entry(strlit "logs")l /\Ya entry(strlit "msg")msg)by
(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs & Mge).
destruct(YbE entry u _(Var Local(strlit "logs"))_ _(Ybc entry _ e(n2w 88)Base)Logs Store)as(_ & Pub & Other).
destruct(Ybi _ _ _ _ Store)as(Loc & Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YP _ _ _ _ Store(YP _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(YcWQ u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->Yj last l i=Yj z l i).
{ intros i I;unfold Yj;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- rewrite Yq by lia;lia. }
 
destruct(YcM _ _ _ _ _ _ Tail)as(u1 & Put1 & Tail1).
destruct(Ybi _ _ _ _ Put1)as(L1 & G1).
destruct(YcM _ _ _ _ _ _ Tail1)as(u2 & Put2 & Tail2).
destruct(Ybi _ _ _ _ Put2)as(L2 & G2).
assert(M2:mapped u2)by exact(YP _ _ _ _ Put2(YP _ _ _ _ Put1 Mu)).
assert(Fp2:FLOOKUP(globals u2)Yzw=Some(ValWord fp))by(rewrite G2,G1,Gl;exact Fz).
assert(Sp2:FLOOKUP(globals u2)scratch_key=Some(ValWord data))by(rewrite G2,G1,Gl;exact Sz).
assert(E2:Ya u2(strlit "e")e)by(unfold Ya;rewrite L2,L1;exact Eu).
assert(Mg2:Ya u2(strlit "msg")msg)by(unfold Ya;rewrite L2,L1,Loc;exact Mge).
change(evaluate(Ydcg,u2)=(Some(panSem.Return rv),last))in Tail2.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail2)as(args2 & b2 & ls2 & sh2 & rv2 & z2 & last2 & [= <-] & Look2 & Call2 & Body2 & Elast).
assert(Fn2:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M2),Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?en)=_=>set(entry2:=en)in Call2 end.
destruct(Ycaq entry2 z2 fp data(n2w 20)(n2w 4)rv2(proj1 M2)eq_refl eq_refl Fp2 Sp2 Floor Call2)
as(tab & low & -> & Lo & Hi & Ext & G & _).
destruct(YcM _ _ _ _ _ _ Body2)as(u3 & Put3 & Tail3).
lazymatch type of Put3 with evaluate(_,?st)=_=>set(pre:=st)in Put3 end.
assert(Ew:Ya pre(strlit "e")e /\Ya pre(strlit "del")tab /\Ya pre(strlit "msg")msg)
by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew & Dw & Mw).
destruct(YbE pre u3 _(Var Local(strlit "del"))_ _(Ybc pre _ e(n2w 136)Ew)Dw Put3)as(_ & Pub3 & _).
destruct(Ybi _ _ _ _ Put3)as(L3 & G3).
assert(E3:Ya u3(strlit "e")e)by(unfold Ya;rewrite L3;exact Ew).
assert(M3:mapped u3)by exact(YP _ _ _ _ Put3(YP _ _ _ _ Call2 M2)).
assert(A3:scratch_below u3 fp e).
{ exists low;rewrite G3;change(globals pre)with(globals z2);rewrite G,!FLOOKUP_UPDATE;split;[exact Fp2|split;[reflexivity|lia]]. }
change(Yc2X last e).
exists l,data,tab;split;[|split;[|split;[lia|split;[lia|]]]].
- unfold Yj;rewrite Fr;[exact Pub|rewrite Yq by lia;lia].
- rewrite Fields by lia;exact D.
- intros(w & End).
assert(Gempty:FLOOKUP(globals last2)(strlit "evm_empty")=FLOOKUP(globals u3)(strlit "evm_empty")).
{ refine(YbD _ _(Ybw _ 1)Yauv _ u3 last2 _(proj1 M3)Tail3);vm_compute;reflexivity. }
subst last.
change(FLOOKUP(globals last2)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
change(memory last2(e+n2w 136)%w=panSem.Word tab).
rewrite(YdUv u3 last2 fp e(e+n2w 136)%w rv M3 A3(ex_intro _ w End)E3).
+ exact Pub3.
+ intros k[<-|[]];exists msg;unfold Ya;rewrite L3;exact Mw.
+ split;[rewrite Yq by lia;lia|reflexivity].
+ exact Tail3.
Qed.

Lemma YjxV {F}:YbEv(fun(t:state 64 F)e=>Yc2X t e)after_bitmap.
Proof.
intros s t child msg ret M(fp & sp & Fp & Sp & Ord)E Msg Room Run.
exact(Yhy2 s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.

 
Theorem YiP2 {F}(s t:state 64 F)msg ret:
mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdJ child /\Yc2X t child.
Proof.
intros M Msg Run.
destruct(Ycnp(fun(x:state 64 F)e=>Yc2X x e)s t msg ret YjxV M Msg Run)as(child & -> & _ & Cells & P).
exists child;split;[reflexivity|split;[exact Cells|exact P]].
Qed.

 
Definition Yj5O {F}(s:state 64 F)(parent:word 64):=exists l data tab,
Yj s parent 88=panSem.Word l /\Yj s l 0=panSem.Word data /\Yj s parent 136=panSem.Word tab /\w2n tab+88<=w2n data.
End Q3i.

Module QCq.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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

Import Qyr.
Definition YOS {F}(s:state 64 F)(tab a:word 64):=
(w2n tab<=w2n a /\w2n a<w2n tab+88) \/
exists nodes cap,cap<134217728 /\Yj s tab 40=panSem.Word nodes /\Yj s tab 80=panSem.Word(n2w cap) /\w2n nodes<=w2n a /\w2n a<w2n nodes+(cap+1)*32.

 
Theorem YSZ {F}(s t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:
Ymt s tab okeys onodes oord ocap size stride ->memaddrs t=memaddrs s ->
(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YOS s tab a ->memory t a=memory s a) ->
Ymt t tab okeys onodes oord ocap size stride.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)Dom Mono Keep.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & (D40 & V40) & _).
pose proof Dist as(Rt & Rn & _).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
assert(Hd:forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Oo;apply Keep;left;rewrite Yq by lia;lia. }
assert(Nd:forall j k,w2n j<=cap ->k<32 ->memory t(YbJ nodes j(n2w k))=memory s(YbJ nodes j(n2w k))).
{ intros j k Bj Kb;apply Keep;right;exists nodes,cap;split;[exact Cb|];split;[exact V40|split;[exact V80|]].
rewrite(YqO nodes j(n2w k)cap Rn Bj);[|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]].
rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia);lia. }
assert(Bd:forall i:word 64,0<w2n i<w2n next ->w2n i<=cap)by(intros i L;lia).
exists keys,nodes,ord,pos,next,root,tag,cap.
split;[split;[|split;[|split]]|].
- apply(YeFG s t);[exact Dom| |exact O].
intros j k Lj K;apply Nd;[exact(Bd j Lj)|lia].
- apply(header_transfer s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Head].
- apply(YcVX s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Lay].
- split;[rewrite Dom;exact(proj1 Rs)|unfold Yj;rewrite Hd by lia;exact(proj2 Rs)].
- split;[exact KN|split;[intros i k Bi In;rewrite Dom;exact(Mapped i k Bi In)|]].
repeat(split;[eassumption|]).
split;[exact(Mono _ Floor)|].
destruct Place as[Orig|(Sk & KE & NO & Fo)];[left;exact Orig|right;exact(conj Sk(conj KE(conj NO(Mono _ Fo))))].
Qed.
End QCq.

Module Q3C.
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
Import QaF QcW Qhz Qb1 QLw QaL QSA QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw QaS QlZ.
Import QXZ Q3i QCq Qyr QwF QZf QbA.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition YgBt {F}(s:state 64 F)(p:word 64):=exists l data tab keys nodes ord cap size stride,
Yj s p 88=panSem.Word l /\Yj s l 0=panSem.Word data /\Yj s p 136=panSem.Word tab /\
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
Ymt s tab keys nodes ord cap size stride /\Yrn tab keys nodes ord p stride cap.

 
Definition Yj09 {F}(s:state 64 F)(p a:word 64):=
a=(p+n2w 88)%w \/a=(p+n2w 136)%w \/(exists l,Yj s p 88=panSem.Word l /\a=(l+n2w 0)%w) \/
(exists tab,Yj s p 136=panSem.Word tab /\YOS s tab a).

Theorem packet_frame {F}(s t:state 64 F)p:
YgBt s p ->memaddrs t=memaddrs s ->
(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,Yj09 s p a ->memory t a=memory s a) ->YgBt t p.
Proof.
intros(l & data & tab & keys & nodes & ord & cap & size & stride & P88 & L0 & P136 & Ord & Ready & Order)Dom Mono Keep.
exists l,data,tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(left;reflexivity);exact P88|].
split;[unfold Yj;rewrite Keep by(right;right;left;exists l;split;[exact P88|reflexivity]);exact L0|].
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact Ord|split;[|exact Order]].
apply(YSZ s t tab keys nodes ord cap size stride Ready Dom Mono).
intros a A;apply Keep;right;right;right;exists tab;exact(conj P136 A).
Qed.

 
Theorem YeuK {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Ybd t ->
exists child,ret=ValWord child /\YdJ child /\Yj5O t child.
Proof.
intros Map Ev Cont K Msg E Empty.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YiP0 entry u msg val Map eq_refl New)as(child & -> & Arena & Cells & tab & fp & (sp & Fp & Sp & Ord) & Head & Fresh & Pub).
destruct(YiP2 entry u msg(ValWord child)Map eq_refl New)as(c & Eq & _ & (l & data & tab' & P88 & L0 & Ord' & Dl & P136)).
injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n tab) /\ (forall a,w2n tab<=w2n a -> memory z a=memory u a)).
{ apply(YcRd v z tab child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Ord)))) (Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(_ & Keep).
destruct Empty as(w & End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbD _ _(Ybw _ 4)YaBd _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
assert(Eu:Ybd u)by(exists w;exact End).
pose proof(Pub Eu)as T1;pose proof(P136 Eu)as T2;rewrite T1 in T2;injection T2 as <-.
pose proof(proj1 Cells)as Room.
assert(Lo:w2n tab<=w2n child)by lia.
exists child;split;[exact Result|split;[exact Cells|]].
exists l,data,tab;split;[|split;[|split;[|lia]]].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact P88|rewrite Yq by lia;lia].
- change(memory z(l+n2w 0)%w=panSem.Word data);rewrite Keep;[exact L0|rewrite Yq by(pose proof(w2n_lt l);lia);lia].
- change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact T1|rewrite Yq by lia;lia].
Qed.

Local Transparent Yi.
 



 
End Q3C.

Module QTV.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Import Qpb QV2 QabL QdN QgR Qcj Q6q.
Import Qeg.
Import QcK Qbq QcZ QbA QJ8.
Import Qag QoH Qai.


Import QIK QaL Qamn QBE Qoq.
Import QiH.
Import QAM QgW Qcd Q9y Qbjo Qnr QKb.
Import QbSL.
Import QbSM Qams QP2 QQd.
Import Q9B QxN QZf Q8r QdL QbJD QwF Qa0R Qyr Qxo QjT.
Import Q9C.

 
Definition YHP {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=
forall(x:state 64 F),memory x=memory s ->forall hp old fresh warm,
YUE x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yiy x parent(YbvN bs tx msg((old++fresh)++warm)parent).




Lemma YSk {F}(s u:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:
memory u=memory s ->YHP s parent bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Mu Own x Mx;exact(Own x(eq_trans Mx Mu)). Qed.
End QTV.

Module Qaor.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Import Qpb QV2 QabL QdN QgR Qcj Q6q.
Import Qeg.
Import QcK Qbq QcZ QbA QJ8.
Import Qag QoH Qai.


Import QIK QaL Qamn QBE Qoq.
Import QiH.
Import QAM QgW Qcd Q9y Qbjo Qnr QKb.
Import QbSL.
Import QbSM Qams QP2 QQd.
Import Q9B QxN QZf Q8r QdL QbJD QwF Qa0R Qyr Qxo QjT.
Import Q9C.
Import QTi.
Import Q9D QaS.
Import Q3h.
Import Qbb8.
Import QTV.
Lemma YddO {F}(s en:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reached Yc0 s(Yh guestFn_htab_union_into)en ->
YaG(w2n hp)(globals en).
Proof.
intros M((Ptr & _ & Limit & _) & _)Visit.
exact(YaxH s en _ hp M Ptr Limit Visit(proj1(proj2(proj2 collection_observers)))).
Qed.
End Qaor.

Module Q82.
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
Definition YbXx := Call(Some(None,None)) (strlit "htab_union_into")
[Ya7(strlit "ev")136;Ykx 136].
Definition named_union(f:funname) := bool_decide(f=strlit "htab_union_into").
Definition union_header(p:prog 64) := match p with
| Dec a One(panLang.Load One(Op Add[Var Local b;_])) (Dec i One _ _) =>
bool_decide(a=strlit "cap" /\ b=strlit "src" /\ i=strlit "i")
| _=>false end.
Definition YcEG(p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => named_union f
| _ => false end.
Definition Ydrl(p:prog 64) := match p with
| Call _ f(panLang.Load One(Op Add[Var Global k;_])::_) =>
named_union f && bool_decide(k=strlit "ev")
| _=>false end.
Definition YjYV f:=Yme f && negb(bool_decide(f=strlit "merge_tx_into_block" \/ f=strlit "incorporate_tx_into_block" \/ f=strlit "process_withdrawals")).
Example deletion_checks :
forallb(YqF union_header named_union) (functions guestAst)=true /\
forallb(YaE(YhI union_header(fun _=>false)) (fun _=>true)) (functions guestAst)=true /\
forallb(YaE(fun p=>YcEG p && negb(Ydrl p))YjYV) (functions guestAst)=true /\
YeS Ydrl root=[YbXx] /\
keeps_key(strlit "ev")Yme root=true /\
FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.
Theorem Yajn {F}(start en:state 64 F)parent dst :
code start=Yi -> YD start parent ->
reached root start union en -> Ya en(strlit "dst")dst ->
exists caller,reached root start YbXx caller /\ memory en=memory caller /\
memaddrs caller(parent+n2w 136)%w /\ dst=Y8(memory caller)parent 136.
Proof.
intros Code Ev R D. destruct deletion_checks as(Decl & Parents & Closed & Sites & Check & Fn).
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
exists caller;split;[exact At|split;[reflexivity|split;[exact Dom|]]].
unfold Ya in D;cbn[locals set_locals]in D.
change(Some(ValWord(Y8(memory caller)parent 136))=Some(ValWord dst))in D.
now injection D.
Qed.
End Q82.

Module QaVd.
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
Import Q82 Qkr.
Local Abbreviation root:=Yc0.
Definition YeGJ:=Store(Yfl(strlit "ev")96)
(Op Add[Ya7(strlit "ev")96;Ykx 96]).
Definition Yenv:=Seq YbXx(panLang.Return(Const(n2w 0))).
Definition YbXB(p:prog 64):=match p with
|Seq(Store _ _) (Seq c _) |Seq c(panLang.Return _) =>Ydrl c
|_=>Ydrl p end.
Example deletion_tail_checks:
forallb(YqF YbXB(fun _=>false)) (functions guestAst)=true /\
forallb(YaE(YhI YbXB(Yi6 YbXB)) (fun _=>true))
(functions guestAst)=true /\
YeS(Yi6 YbXB)root=[Seq Yrt Ywg;Ywg;Yenv].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.
Lemma Yenx {F}(start s:state 64 F)p:
code start=Yi ->reached root start p s ->YbXB p=true ->
exists q u,reached root start q u /\child_run q u p s /\
(q=Seq Yrt Ywg \/q=Ywg \/q=Yenv).
Proof.
intros Code R Part. destruct deletion_tail_checks as(Decl & Parents & Sites).
destruct(Ygb YbXB(Yi6 YbXB) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl R Part)
as(q & u & At & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2:discriminate Bad.
pose proof(Yc9 _ _ _ _ _ Code At Mark)as Found.
rewrite Sites in Found;exists q,u;split;[exact At|split;[exact Edge|]].
destruct Found as[<-|[<-|[<-|[]]]];auto.
Qed.

Theorem Ydrh {F}(start caller:state 64 F):
code start=Yi ->reached root start YbXx caller ->
exists s mid,reached root start(Seq Yrt Ywg)s /\
evaluate(Yrt,s)=(None,mid) /\evaluate(YeGJ,mid)=(None,caller).
Proof.
intros C R.
assert(E:reached root start Yenv caller).
{ destruct(Yenx start caller _ C R eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;assumption. }
assert(T:exists mid,reached root start Ywg mid /\evaluate(YeGJ,mid)=(None,caller)).
{ destruct(Yenx start caller _ C E eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;exists u;split;assumption. }
destruct T as(mid & Tail & Store).
destruct(Yenx start mid _ C Tail eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;exists u,mid;split;[exact A|split;assumption].
Qed.
End QaVd.

Module QaiR.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Import QxN Qbb8 Qkr Qbv Qdf Qbr QCx Qag QaV QtS Qj6 Qpp QbmP Qah Qce ProtectedGlobal Qaa.
Import QXO.
 
Theorem YaMg {F}(s t:state 64 F)parent entry cursor rv(P:footprint):
mapped s ->YG parent ->Yo s cursor ->w2n cursor<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
Yiy s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
Yiy t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l & data & count & cap & Pub & Words & Floor & Head & Pos & Fit & Top & Sep)E Log Run.
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ybny s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header & Count & End & Stored & Grew).
destruct Words as(Base & N & Cap).
assert(Slot:YaDO s l P).
{ apply(YaWR s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros -> Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YdER s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yj;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.

Theorem YbOx {F}(start s t:state 64 F)parent hp(P:footprint):
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
reached Yc0 start Yrt s ->Yiy s parent P ->
evaluate(Yrt,s)=(None,t) ->Yiy t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>Yiy u parent P /\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(YdJ8 x y parent P Mem Owned)|now rewrite Mem]. }
refine(Yb6S Yc0 start I YbgX YUN Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YUN,Yb20;cbn[fst snd];apply YadS.
- apply YaYm;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned & Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached Yc0 start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(YaxH start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YaMg en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(YmM 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YBX F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QaiR.

Module QBm.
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
Import QmT Q9M.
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
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Import Qhz QRe QR5 Qbev QaxV QKb Q9y QaSl Qm5 QbQ.
Import Q8r Qae.
Import QKd Qaf4 QfB QLD Qqq.
Import QxN Qbb8 Qkr Qbv Qdf Qbr QCx Qag QaV QtS Qj6 Qpp QbmP Qah Qce ProtectedGlobal Qaa.
Import QXO.
Import QaiR QZf QCq Qyr QwF QaS.
Lemma Y28 {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:
Yo s hp ->Ymt s tab ok onodes oo oc size stride ->
Yrn tab ok onodes oo parent stride oc ->
forall a,YOS s tab a ->
w2n a+8<=w2n hp \/ (scratchStart<=w2n a /\ w2n a<w2n tab+88).
Proof.
intros Hp(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(Low & OEnd & NEnd & KEnd & Tab)a[Header|(ns & c & Small & V & C & Range)].
- right;change(w2n Yy)with scratchStart in Hi;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-;subst c.
destruct Place as[(_ & -> & _ & -> & L & _)|(_ & _ & End & h & H & Bound & _)].
+ right;change(w2n Yy)with scratchStart in L;lia.
+ left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Definition Yxm {F}(s:state 64 F)(tab parent:word 64):footprint:=fun a=>
a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/YOS s tab a.
End QBm.

Module Qanj.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Import Qpb QV2 QabL QdN QgR Qcj Q6q.
Import Qeg.
Import QcK Qbq QcZ QbA QJ8.
Import Qag QoH Qai.


Import QIK QaL Qamn QBE Qoq.
Import QiH.
Import QAM QgW Qcd Q9y Qbjo Qnr QKb.
Import QbSL.
Import QbSM Qams QP2 QQd.
Import Q9B QxN QZf Q8r QdL QbJD QwF Qa0R Qyr Qxo QjT.
Import Q9C.
Import QTi.
Import Q9D QaS.
Import Q3h.
Import Qbb8.
Import Qaor QCq Qbl.
Import Q82.
Import QTV.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=
let dst:=Y8(memory s)parent 136 in
forall caller,reached Yc0 s YbXx caller ->
memaddrs caller(parent+n2w 136)%w ->
memory caller(parent+n2w 136)%w=memory s(parent+n2w 136)%w /\
exists keys nodes ord cap size stride,Ymt s dst keys nodes ord cap size stride /\
Yrn dst keys nodes ord parent stride cap /\
(forall a,YOS s dst a ->memory caller a=memory s a) /\
(forall ns,Yj s dst 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,YhQ bs tx msg items a ->YMc s dst stride a).
End Qanj.

Module Q1j.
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
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QbQ QYk.
Import Qpb QV2 QabL QdN QgR Qcj Q6q.
Import Qeg.
Import QcK Qbq QcZ QbA QJ8.
Import Qag QoH Qai.


Import QIK QaL Qamn QBE Qoq.
Import QiH.
Import QAM QgW Qcd Q9y Qbjo Qnr QKb.
Import QbSL.
Import QbSM Qams QP2 QQd.
Import Q9B QxN Q8r QdL QbJD QwF Qa0R Qyr Qxo QjT.
Import Q9C.
Import QTi.
Import Q9D QaS.
Import Q3h.
Import Qbb8.
Import Qaor QCq Qbl.
Import Q82.
Import QaVd QBm Qanj QZf Qkr Qad Qae.
Import QaiR QXO.

 
Definition YjZL {F}(s:state 64 F)bs tx msg items parent:=
let dst:=Y8(memory s)parent 136 in
Yiy s parent(Yxm s dst parent) /\
(forall entry,reached Yc0 s(Seq Yrt Ywg)entry ->
forall a,YzZ parent a ->memory entry a=memory s a) /\
exists keys nodes ord cap size stride,Ymt s dst keys nodes ord cap size stride /\
Yrn dst keys nodes ord parent stride cap /\
(forall ns,Yj s dst 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,YhQ bs tx msg items a ->YMc s dst stride a).

Lemma Yc0w {F}(start:state 64 F)parent hp bs tx msg items:
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
YjZL start bs tx msg items parent ->
parent_deletion_sites start bs tx msg items parent.
Proof.
intros M Fr Ev Hp Lim(Own & Pre & keys & nodes & ord & cap & size & stride & R & Order & Arrays);unfold parent_deletion_sites;intros caller Call Dom.
set(dst:=Y8(memory start)parent 136)in *.
set(P:=Yxm start dst parent).
destruct(Ydrh start caller(proj1 M)Call)as(entry & mid & At & Loop & Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y28 start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n Yy)with scratchStart in Lim.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Low:forall a,YOS start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:Yiy entry parent P)by exact(YbxB start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(YbOx start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n Yy);exact Lim)Bp
ltac:(left;reflexivity)AL Owned Loop)as(_ & Keep).
assert(Out:forall a,P a ->YzZ parent a).
{ intros a A i I E;cbn in I;
assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_ & _ & _ & _ & Check & _).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check AT))Ev)as Emid.
pose proof(Ya0E _ _ _ _ _ _(Ydy mid _ parent 96 Emid)Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|split;[|exact Arrays]]].
intros a A;apply All;now right;right.
Qed.
End Q1j.

Module QqM.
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
Open Scope N_scope.
Local Opaque evaluate.

 
Definition owned_packet {F}(s:state 64 F)(p:word 64):=exists tab keys nodes ord cap size stride,
Yj s p 136=panSem.Word tab /\Ymt s tab keys nodes ord cap size stride /\
Yrn tab keys nodes ord p stride cap /\Yiy s p(Yxm s tab p).




 
Theorem Yb5t {F}(s u:state 64 F)parent:
owned_packet s parent ->memory u=memory s ->memaddrs u=memaddrs s ->
(forall low,YaG low(globals s) ->YaG low(globals u)) ->
let dst:=Y8(memory u)parent 136 in
Yiy u parent(Yxm u dst parent) /\
exists keys nodes ord cap size stride,Ymt u dst keys nodes ord cap size stride /\
Yrn dst keys nodes ord parent stride cap.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own)Mem Dom Mono dst.
assert(Dst:dst=tab)by(unfold dst,Y8;rewrite Mem;change(theWord(Yj s parent 136)=tab);rewrite P136;reflexivity).
rewrite Dst;split.
- assert(Cells:Yxm u tab parent=Yxm s tab parent)
by(unfold Yxm,YOS,Yj;rewrite Mem;reflexivity).
rewrite Cells;exact(YdJ8 s u parent _ Mem Own).
- exists keys,nodes,ord,cap,size,stride;split;[|exact Order].
apply(YSZ s u tab keys nodes ord cap size stride R Dom Mono).
intros a _;rewrite Mem;reflexivity.
Qed.

 
Definition YdW {F}(s:state 64 F)(p a:word 64):=
(exists tab,Yj s p 136=panSem.Word tab /\Yxm s tab p a) \/
(exists l,Yj s p 88=panSem.Word l /\exists i,List.In i[0;8;16] /\a=(l+n2w i)%w).

Lemma Ya3F {F}(s t:state 64 F)tab p:
w2n tab+88<=dimword 64 ->(forall a,YOS s tab a ->memory t a=memory s a) ->
forall a,Yxm t tab p a <->Yxm s tab p a.
Proof.
intros Room Keep.
assert(H40:Yj t tab 40=Yj s tab 40)by(unfold Yj;apply Keep;left;rewrite Yq by lia;lia).
assert(H80:Yj t tab 80=Yj s tab 80)by(unfold Yj;apply Keep;left;rewrite Yq by lia;lia).
intros a;unfold Yxm,YOS;rewrite H40,H80;tauto.
Qed.

Theorem owned_packet_frame {F}(s t:state 64 F)p:
owned_packet s p ->memaddrs t=memaddrs s ->
(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YdW s p a ->memory t a=memory s a) ->owned_packet t p.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & (l & data & count & c & P88 & (V0 & V8 & V16) & Rest))Dom Mono Keep.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,Yxm s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YOS s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YSZ s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|]].
exists l,data,count,c;split;[unfold Yj;rewrite Del by(left;reflexivity);exact P88|].
split;[unfold YfF;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl & Lp & Pos & Fit & Span & Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(Ya3F s t tab p Room Bd x));exact Px|exact Wx].
Qed.
End QqM.

Module Qdp7.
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
Import QT QN QU QaX Qat Qmo Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNq Qb9D QY Qak.
Import Parameters.
Import QwF QaF QaJ Qa7 QgV.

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
Import QN QU QaX QhP Qat Qgk QaF.
Import alignment.

Import Qmo QJm QIe QhP.

Import Q2M.
Theorem Yk3H {F}(s t:state 64 F)fp sp ret:
code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->
evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof. exact(Yg2D s t fp sp ret). Qed.
End Qdp7.

Module Q1k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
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
Import QcW QXi Qkw Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Import Qa2 ProtectedGlobal QXC Q0x Qmc QSA QRS.
Import QIe QJm QwF.
Import Q2M Qyr QaS QQ.
Import QXZ Qdp7.

 
Definition YeUc {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab /\w2n tab+88<=w2n child /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w) /\scratch_below t fp ord) /\
(Ybd t ->Yj t child 136=panSem.Word tab).

Lemma YhNS {F}:YbEv(@YeUc F)Ydcg.
Proof.
intros s t child msg ret M(fp & sp & Fp & Sp & Ord)E Msg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & rv & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Ye5v entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab & -> & Count).
destruct(Ycaq entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)
as(base & low & [= <-] & Lo & Hi & Ext & G & _).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child /\Ya pre(strlit "del")tab /\Ya pre(strlit "msg")msg)
by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew & Dw & Mw).
destruct(YbE pre u _(Var Local(strlit "del"))_ _(Ybc pre _ child(n2w 136)Ew)Dw Put)as(_ & Pub & Other).
destruct(Ybi _ _ _ _ Put)as(L & Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YP _ _ _ _ Put(YP _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yq by lia;lia).
destruct(Yb92 u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last & Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yk3H entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' & keys & nodes & ord & [= <-] & At & An & Layout & Fields & Cur & Fo).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split;[unfold Yrn in *;intuition lia|split].
+ intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y0Y in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Yb92 u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)as(_ & Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
+ pose proof Layout as(L1 & L2 & L3 & L4 & L5);pose proof Ord as(O1 & O2);cbn in L2,L3,L4.
assert(Au2:scratch_below u fp ord).
{ exists ord;rewrite Gu;change(globals pre)with(globals z);split;[rewrite G,!FLOOKUP_UPDATE;auto|split;[exact Cur|lia]]. }
destruct(Yb92 u last fp ord child tab ret Mu Au2 Eu Room ltac:(lia)Tail)as(Last2 & _).
exact Last2.
- intros(w & End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbD _ _(Ybw _ 1)Yauv _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x & X & Y & H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(YdUv u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+ exact Pub.
+ intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+ split;[rewrite Yq by lia;lia|reflexivity].
+ exact Tail.
Qed.

Theorem YiPZ {F}(s t:state 64 F)msg ret:
mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdS(w2n child)(globals t) /\YdJ child /\YeUc t child.
Proof.
apply(Ycnp YeUc).
apply(Ydn8 _ 4 after_bitmap eq_refl eq_refl).
exact YhNS.
Qed.

 
Theorem Yf0o {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec tab fp,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ YdJ child /\
FLOOKUP(globals t)Yzw=Some(ValWord fp) /\w2n tab+88<=w2n child /\(Ybd t ->Yj t child 136=panSem.Word tab) /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj t tab i=panSem.Word w) /\w2n rec+104<=w2n ord).
Proof.
intros Map Ev Cont K Msg E.
destruct(YamZ s t ret(proj1 Map)E)as(_ & saved & CurSaved & EndOrder).
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YiPZ entry u msg val Map eq_refl New)as(child & -> & Arena & Cells & tab & fp & (sp & Fp & Sp & Ord) & Head & Fresh & Pub).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Fl:exists fl,(exists sp',FLOOKUP(globals u)Yzw=Some(ValWord fp) /\FLOOKUP(globals u)scratch_key=Some(ValWord sp') /\w2n fp<=w2n sp'<=w2n fl) /\
w2n fl<=w2n tab /\(scratchStart<=w2n fp ->exists keys nodes ord,fl=ord /\aligned 3 tab=true /\aligned 3 nodes=true /\Yrn tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj u tab i=panSem.Word w))).
{ destruct(N.le_gt_cases scratchStart(w2n fp))as[Floor|No].
- destruct(Fresh Floor)as(keys & nodes & ord & At & An & Geom & Fields & (sp2 & Fp2 & Sp2 & Ord2)).
exists ord;split;[exists sp2;exact(conj Fp2(conj Sp2 Ord2))|split;[unfold Yrn in Geom;cbn in Geom;lia|]].
intros _;exists keys,nodes,ord;auto.
- exists tab;split;[exists sp;exact(conj Fp(conj Sp Ord))|split;[lia|intros H;lia]]. }
destruct Fl as(fl & (sp' & Fpu & Spu & Ordu) & FlTab & FlFresh).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n fl) /\ (forall a,w2n fl<=w2n a -> memory z a=memory u a)).
{ apply(YcRd v z fl child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp' (conj Fpu(conj Spu Ordu)))) (Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved))in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
pose proof(proj1 Cells)as Room.
assert(Gfp:FLOOKUP(globals z)Yzw=FLOOKUP(globals v)Yzw).
{ refine(YbD _ _(Ybw _ 4)YaBd _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child,ptr,tab,fp;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
split;[exact(eq_trans Gfp Fp)|split;[exact Head|split]].
- intros(w & End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbD _ _(Ybw _ 4)YaBd _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[apply Pub;exists w;exact End|rewrite Yq by lia;lia].
- intros Floor;destruct(FlFresh Floor)as(keys & nodes & ord & -> & At & An & Geom & Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|split;[exact Geom|split;[|exact Gap]]]].
intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y0Y in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory z(tab+n2w i)%w=panSem.Word w);rewrite Keep;[exact(Fields i w In)|rewrite Yq by lia;lia].
Qed.
End Q1k.

Module Qjz.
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

 
Definition YAO {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,
Yj s p 136=panSem.Word tab /\Ymt s tab keys nodes ord cap size stride /\
Yrn tab keys nodes ord p stride cap /\Yiy s p(Yxm s tab p) /\
w2n r+104<=w2n ord /\(forall l,Yj s p 88=panSem.Word l ->w2n tab+88<=w2n l).

Lemma Yb5S {F}(s:state 64 F)p r:YAO s p r ->owned_packet s p.
Proof. intros(tab & keys & nodes & ord & cap & size & stride & A & B & C & D & _ & _);exists tab,keys,nodes,ord,cap,size,stride;auto. Qed.




 
Local Transparent Yi.
Theorem Yjhf input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y7 t ->Ybd t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YdJ child /\
(w2n child<=scratchEnd ->YAO t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YN _ _ Code _ _ At)|rewrite(YbN _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:YpE s)by(apply(YeD input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(YeD input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent & Ev).
destruct(Yf0o s t parent kind msg ret M Ev Prev Kind Msg Run)
as(child & rec & tab & f & -> & _ & Cur & _ & Cells & Key & Ext & Pub & Fresh).
destruct(YeuK s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
rewrite(Pub Empty)in L136;injection L136 as <-.
destruct(YeuL s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as <-.
destruct Below as(sp' & Fp' & Sp' & Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as <-.
assert(Heap:YaG sourceBase(globals t))by(exists hp;split;[exact Hpg|split;[exact Lo|rewrite YD0,<-Yc8q;exact HpHi]]).
assert(Mt:mapped t)by exact(YP _ _ _ _ Run M).
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi.
destruct(Fresh Low)as(keys & nodes & ord & Al & An & Order & Fields & Rb).
pose proof(YiR0 t tab keys nodes ord child Mt Order Fields Al An Hi Heap)as R.
pose proof(proj1 Cells)as Room.
pose proof(Y28 t child hp tab keys nodes ord 4 20 24 Hpg R Order)as Band.
exists tab,keys,nodes,ord,4,20,24;split;[exact(Pub Empty)|split;[exact R|split;[exact Order|split;[|split;[exact Rb|]]]]].
2:{ intros l2 L2;rewrite G88 in L2;injection L2 as <-;lia. }
exists l',data',0,4;split;[exact G88|split;[exact(conj G0(conj G8 G16))|]].
split;[lia|split;[exact L24|split;[lia|split;[lia|split;[lia|]]]]].
pose proof Ord as Tab.
intros x Px Wx.
assert(Wl:w2n data'<=w2n x).
{ destruct Wx as[(i & I & ->)|(Wl & _)];[|exact Wl].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
destruct Px as[->|[->|B]].
- rewrite Yq in Wl by lia;destruct Wx as[(i & I & E)|(_ & Wh)].
+ apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by lia;lia.
+ rewrite Yq in Wh by lia;lia.
- rewrite Yq in Wl by lia;destruct Wx as[(i & I & E)|(_ & Wh)].
+ apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by lia;lia.
+ rewrite Yq in Wh by lia;lia.
- destruct(Band x B)as[H|H];lia.
Qed.

 
Lemma YbXy {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:
Yo s hp ->Ymt s tab ok onodes oo oc size stride ->
Yrn tab ok onodes oo parent stride oc ->
forall a,YOS s tab a ->w2n a+8<=w2n hp \/w2n oo<=w2n a.
Proof.
intros Hp(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(Low & OEnd & NEnd & KEnd & Tab)a[Header|(ns & c & Small & V & C & Range)].
- right;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-;subst c.
destruct Place as[(_ & -> & _ & -> & L & _)|(_ & _ & End & h & H & Bound & _)].
+ right;lia.
+ left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Theorem YaXP {F}(s:state 64 F)p r hp:
YAO s p r ->Yo s hp ->YG p ->
forall a,YdW s p a ->w2n a+8<=w2n hp \/w2n r+104<=w2n a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh)Hp(Pf & Roof & _)a A.
change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Off:forall i,i<=136 ->w2n(p+n2w i)%w=w2n p+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(YbXy s p hp tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;lia].
- pose proof(Lh l L)as Tl.
destruct Own as(l' & data & count & c & L' & _ & Sl & Lp & _).
rewrite L in L';injection L' as <-.
right;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qjz.

Module Qavb.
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
Import Q3s Qaw QlZ.
Import QXZ Q3i Qyr QwF QZf QbA.

Import Q3C Q1j QLw QSA QKd QaL QfB.



Import QqM Qjz QaiR QXO Qae Qad QBm QCq QxN.
Import QbP QdK QaS Qhp QhU.
Open Scope N_scope.
Local Opaque evaluate.

Definition YgkW:=map strlit["memcpy";"lst_push"].
Definition Yjxl:=fold_left Yp4 YgkW YK9.
Example log_heap_checked:arena_check Yjxl(Yh guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdES {F} low:@Y5i(YaG low)F(Yh guestFn_log_append).
Proof.
refine(Yp8 _(Ytr low)_ _ _ log_heap_checked).
exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)YgkW
YK9(YazF low)).
Qed.

Lemma YgxM {F}(s:state 64 F)p(P Q:footprint):
(forall a,Q a ->P a) ->Yiy s p P ->Yiy s p Q.
Proof.
intros Sub(l & data & count & cap & A & B & C & D & E & G & H & Disj);exists l,data,count,cap.
repeat(split;[assumption|]);intros x Qx W;exact(Disj x(Sub x Qx)W).
Qed.

 
Theorem active_log_packet {F}(s t:state 64 F)ev rec entry cursor rv:
YAO s ev rec ->mapped s ->YG ev ->Yo s cursor ->w2n cursor<=w2n Yy ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YAO t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh)M Fr Hp Lim E Log Run.
set(P:=Yxm s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y28 s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(YaMg s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals t))
by(intros low A;exact(YdES low s t _ M A Run I)).
assert(Bd:forall a,YOS s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YSZ s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|]]]].
- apply(YgxM t ev P);[|exact Own'].
intros a A;exact(proj1(Ya3F s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yj in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
End Qavb.

Module QIY.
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
Import QfB QM6 QLD Qqq QaL Qad Qae QQ QZ QaJ QaF QY QT QN Qbd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YC1 {F}(s:state 64 F)l(P:footprint):=exists hp data n cap,
Yo s hp /\YfF s l data n cap /\0<cap /\n<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n Yy /\forall a,P a ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/ w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem YdOf {F}(s z t:state 64 F)l P key e rv value:
mapped s ->YC1 s l P ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
YC1 t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:YaDO s l P).
{ apply(YaWR s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(YbiO(YR9 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(YbMN s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
injection Value as <-.
intros writer Val Write.
destruct(YbE writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n(if n<?cap then hp else Yaa hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yaa hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yaa hp(n2w(8*cap*2))),base,(n+1),capacity;split.
+ unfold Yo;rewrite(proj2(Ybi _ _ _ _ Write));exact Frontier.
+ split.
* destruct New as(B' & N' & K');unfold YfF,Yj in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
* split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & HD & DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End QIY.

Module QDE.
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
Import Q3s Qaw.
Import QXZ Q3i QwF QZf QbA.

Import Q3C Q1j QLw QSA QKd QaL QfB.



Import QqM Qjz QaiR QXO Qae Qad QBm QCq QxN.
Import QbP QdK QaS Qhp QhU.

Import Qavb QTi Q3h Qyr Qxo QlZ.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yckw {F}(s:state 64 F)(p tab:word 64)stride:=forall l data c,
Yj s p 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w c) ->c<dimword 64 ->
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
(w2n data<scratchStart ->forall i,i<c ->YaG(w2n data+8*i+8)(globals s) /\YMc s tab stride(n2w(w2n data+8*i))).

Lemma Yh3W {F}(s:state 64 F)tab ok on oo oc size stride(a x ns:word 64)c:
Ymt s tab ok on oo oc size stride ->YMc s tab stride a ->
w2n a<=w2n x<w2n a+8 ->
c<134217728 ->Yj s tab 40=panSem.Word ns ->Yj s tab 80=panSem.Word(n2w c) ->
w2n ns<=w2n x ->w2n x<w2n ns+(c+1)*32 ->False.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & _)Clear Ax Small N40 C80 Lo Hi.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & _ & _ & Os).
destruct(Clear keys ns ord c(proj2 Ks)N40(proj2 Os)C80 Small)as(_ & Apart & _).
unfold Ysv in Apart;lia.
Qed.

Lemma ready_heap {F}(s:state 64 F)tab ok on oo oc size stride:
Ymt s tab ok on oo oc size stride ->exists hp,Yo s hp /\w2n hp<=w2n Yy.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & H & _ & B) & _).
exists hp;split;[exact H|exact B].
Qed.

Theorem Yk87 {F}(s t:state 64 F)ev tab keys nodes ord cap size stride b value ret:
Yj s ev 136=panSem.Word tab ->Ymt s tab keys nodes ord cap size stride ->
Yrn tab keys nodes ord ev stride cap ->
Yiy s ev(Yxm s tab ev) ->(forall l,Yj s ev 88=panSem.Word l ->w2n tab+88<=w2n l) ->
Yckw s ev tab stride ->mapped s ->YG ev ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t ev 136=panSem.Word tab /\Ymt t tab keys nodes ord cap size stride /\
Yiy t ev(Yxm t tab ev) /\(forall l,Yj t ev 88=panSem.Word l ->w2n tab+88<=w2n l) /\
Yckw t ev tab stride.
Proof.
intros P136 R Order Own Lh Clear M Fr T K V Run.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(Ya3G s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(Rt & Dom).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(w2n_lt ev)as Evb.
change(w2n Yy)with scratchStart in *.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
{ intros a A;apply(YaqO s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
- change(w2n Yy)with scratchStart;lia.
- unfold YEm,Ysv;repeat split;right;lia. }
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(K88:Yj t ev 88=Yj s ev 88)by(unfold Yj;apply Keep;rewrite Off by lia;lia).
assert(K136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply Keep;rewrite Off by lia;lia).
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals t))
by(intros low A;exact(YF6 low s t _ M A Run I)).
destruct Own as(l & data & count & c & L88 & (V0 & V8 & V16) & Sl & Lp & Pos & Fit & Span & Disj).
pose proof(Lh l L88)as Tl.
assert(KL:forall i,i<=16 ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;rewrite Yq by lia;lia).
assert(ClearT:Yckw t ev tab stride).
{ intros l' d' c' A88 A0 A16 Cb;rewrite K88 in A88;rewrite L88 in A88;injection A88 as <-.
rewrite KL in A0,A16 by lia.
destruct(Clear l d' c' L88 A0 A16 Cb)as(Sc & Hp);split;[exact Sc|].
intros Low i Ri;destruct(Hp Low i Ri)as(Al & Cl);split;[exact(Mono _ Al)|].
apply(YenB s t tab keys nodes ord b _ cap size stride value ret R M T K V Run);[|exact Cl].
rewrite w2n_n2w,N.mod_small;[exact Al|destruct Al as(h & _ & Hb & Hl);change(w2n Yy)with 2952790016 in Hl;change(dimword 64)with 18446744073709551616;lia]. }
destruct(ready_heap t tab keys nodes ord cap size stride Rt)as(hp2 & Hp2 & HpHi).
change(w2n Yy)with scratchStart in HpHi.
split;[unfold Yj in *;rewrite K136;exact P136|split;[exact Rt|split;[|split;[|exact ClearT]]]].
- exists l,data,count,c;split;[rewrite K88;exact L88|split;[unfold YfF;rewrite !KL by lia;exact(conj V0(conj V8 V16))|]].
repeat(split;[assumption|]).
intros x Px Wx.
destruct Px as[->|[->|B]];[exact(Disj _(or_introl eq_refl)Wx)|exact(Disj _(or_intror(or_introl eq_refl))Wx)|].
assert(Lx:w2n tab+88<=w2n x \/(w2n data<scratchStart /\w2n data<=w2n x<w2n data+8*c)).
{ destruct Wx as[(i & I & ->)|(Wl & Wh)].
- left;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- destruct(N.le_gt_cases scratchStart(w2n data))as[Sd|Hd].
+ left;pose proof(proj1(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))Sd);lia.
+ right;lia. }
destruct Lx as[Hi|(Hd & Lo & Hi)].
+ destruct(Y28 t ev hp2 tab keys nodes ord cap size stride Hp2 Rt Order x B)as[H|H];lia.
+ set(i:=(w2n x-w2n data)/8).
assert(Ix:8*i<=w2n x-w2n data<8*i+8)by(unfold i;pose proof(N.div_mod(w2n x-w2n data)8 ltac:(lia));pose proof(N.mod_lt(w2n x-w2n data)8 ltac:(lia));lia).
assert(Ic:i<c)by(unfold i in *;lia).
destruct(proj2(ClearT l data c ltac:(rewrite K88;exact L88)ltac:(rewrite KL by lia;exact V0)ltac:(rewrite KL by lia;exact V16)ltac:(change(dimword 64)with 18446744073709551616;lia))Hd i Ic)as((h & Hh & Hb) & Cl).
change(w2n Yy)with scratchStart in Hb.
assert(Aw:w2n(n2w(w2n data+8*i):word 64)=w2n data+8*i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct B as[Hdr|(ns & c2 & Small & N40 & C80 & Rlo & Rhi)].
* lia.
* apply(Yh3W t tab keys nodes ord cap size stride _ x ns c2 Rt Cl ltac:(rewrite Aw;lia)Small N40 C80 Rlo Rhi).
- intros l' A;rewrite K88 in A;exact(Lh l' A).
Qed.
End QDE.

Module QaiS.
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
Import QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw.
Import QXZ Q3i QwF QZf QbA.

Import Q3C Q1j QLw QSA QKd QaL QfB.



Import QqM Qjz QaiR QXO QBm QCq QxN.
Import QbP QdK QaS Qhp QhU.

Import Qavb QTi Q3h Qyr Qxo QlZ.

Import QN QT QU Qak QY QaX QaF QaJ Qa7 QiG.
Import Qqq QIY Qav QQ Qat QaC.
Import QM6 Qad Qae QZ Qa2 QdL QaG Qar.
Import QDE Qaf4 Qkr.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem YcWN {F}(s t:state 64 F)ev l hp n cap rv:
mapped s ->Ya s(strlit "e")ev ->Yj s ev 88=panSem.Word l ->
Yj s l 8=panSem.Word(n2w n) ->Yj s l 16=panSem.Word(n2w cap) ->n<=cap ->16*cap<dimword 64 ->
Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,Yo t stop /\w2n hp+(if n<?cap then 0 else 16*cap)<=w2n stop<=w2n Yy.
Proof.
intros M E List Len K Fit Size H Limit Run.
pose proof(proj1 M:code s=Yi)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] = _=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsV s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & End);apply YoG in End;subst last.
destruct(YbiO(YR9 s l)z l hp n cap 8 slot M H Limit
ltac:(change(dimword 64)with 18446744073709551616 in *;lia)Fit ltac:(change(dimword 64)with 18446744073709551616 in *;lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
exists(if n<?cap then hp else Yaa hp(n2w(8*cap*2)));split.
- unfold Yo in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(if n<?cap then hp else Yaa hp(n2w(8*cap*2))))).
rewrite(proj2(Ybi _ _ _ _ Put));exact Frontier.
- destruct(n<?cap);lia.
Qed.

 
Lemma YiSv {F}(s:state 64 F)tab ok on oo oc size stride p hp a:
Ymt s tab ok on oo oc size stride ->Yrn tab ok on oo p stride oc ->
Yo s hp ->w2n hp<=w2n a ->w2n a+8<=scratchStart ->YMc s tab stride a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(S1 & S2 & S3 & S4 & S5)Hp Lo Up k n o c Kc Nc' Oc Cc Small.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in Kc;rewrite(proj2 Ns)in Nc';rewrite(proj2 Os)in Oc.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in Cc.
injection Kc as <-;injection Nc' as <-;injection Oc as <-;injection Cc as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
subst c;unfold Ysv.
destruct Place as[(Ek & En & Eo & Ec & _ & _)|(Sk & KE & NO & h & H & Bound & _)].
- subst;lia.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Theorem YhCN {F}(s t:state 64 F)ev tab keys nodes ord cap size stride entry cursor rv:
Yj s ev 136=panSem.Word tab ->Ymt s tab keys nodes ord cap size stride ->
Yrn tab keys nodes ord ev stride cap ->Yiy s ev(Yxm s tab ev) ->
Yckw s ev tab stride ->mapped s ->YG ev ->Yo s cursor ->w2n cursor<=w2n Yy ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yckw t ev tab stride.
Proof.
intros P136 R Order Own Clear M Fr Hp Lim E Log Run.
set(P:=Yxm s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y28 s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(YaMg s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_ & Keep).
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I;unfold Yj;apply Keep;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Tr:forall a,YMc s tab stride a ->YMc t tab stride a).
{ intros a C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). }
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals t))
by(intros low A;exact(YdES low s t _ M A Run I)).
destruct Own as(l & data & count & c & L88 & (V0 & V8 & V16) & Sl & Lp & Pos & Fit & Span & Disj).
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ybny s t ev entry l data cursor count c rv M Hp Lim ltac:(change(w2n Yy)with scratchStart;exact Sl)Pos Fit Span
ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log L88(conj V0(conj V8 V16))Run)as(Header & Count & End & Stored & Grew).
destruct(YcWN s t ev l cursor count c rv M E L88 V8 V16 Fit Size Hp Lim Run)as(stop & Hs & Gain).
intros l' d' c' A88 A0 A16 Cb.
assert(Ll:l'=l).
{ unfold Yj in A88;rewrite Keep in A88 by(left;reflexivity);change(Yj s ev 88=panSem.Word l')in A88;rewrite L88 in A88;injection A88 as <-;reflexivity. }
subst l'.
destruct Header as(H0 & H8 & H16).
rewrite H0 in A0;injection A0 as <-.
change(w2n Yy)with scratchStart in *.
destruct(count<?c)eqn:Room.
- assert(H16':Yj t l 16=panSem.Word(n2w c))by exact H16;rewrite H16' in A16.
assert(Ec:(n2w c:word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c'.
destruct(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))as(Sc & Hc);split;[exact Sc|].
intros Low i Ri;destruct(Hc Low i Ri)as(Al & Cl);exact(conj(Mono _ Al)(Tr _ Cl)).
- assert(H16':Yj t l 16=panSem.Word(n2w(2*c)))by exact H16;rewrite H16' in A16.
specialize(Grew eq_refl);change(w2n Yy)with scratchStart in Grew.
assert(Ec:(n2w(2*c):word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c'.
split;[intros Bad;lia|intros _ i Ri].
split.
+ exists stop;split;[exact Hs|split;[lia|change(w2n Yy)with scratchStart;lia]].
+ apply Tr;apply(YiSv s tab keys nodes ord cap size stride ev cursor _ R Order Hp);
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaiS.

Module QnQ.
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


Import QqM Q1k Qjz QbS Qbq.
Open Scope N_scope.
Local Opaque evaluate.

 



Lemma Ylf root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r /\YG p.
Proof.
intros N;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E.
induction N as[ev0 root Frame Gap|root stack parent prev tail0 child rec0 Old IH Frame Below Gap];intros ev rec tail E;
injection E as E1 E2 E3;subst;[intros p r[]|].
pose proof(YaJ _ _ _ Old)as((Fp & Pg & _) & _).
intros p r[Eq|In];[injection Eq as <- <-;split;[exact Below|exact Fp]|].
destruct(IH parent prev tail0 eq_refl p r In)as(Hi & Fr);split;[lia|exact Fr].
Qed.

 
End QnQ.

Module Qf7.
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
Import QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw.
Import QXZ Q3i QwF QZf QbA.

Import Q3C Q1j QLw QSA QKd QaL QfB.



Import QqM Qjz QaiR QXO QBm QCq QxN.
Import QbP QdK QaS Qhp QhU.

Import Qavb QTi Q3h Qyr Qxo QlZ.

Import QN QT QU Qak QY QaX QaF QaJ Qa7 QiG.
Import Qqq QIY Qav QQ Qat QaC.
Import QM6 Qad Qae QZ Qa2 QdL QaG Qar.

Import QDE Qaf4 Qkr QaiS QnQ QbS Q1k.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Ycp {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,
Yj s p 136=panSem.Word tab /\Ymt s tab keys nodes ord cap size stride /\
Yrn tab keys nodes ord p stride cap /\Yiy s p(Yxm s tab p) /\
w2n r+104<=w2n ord /\(forall l,Yj s p 88=panSem.Word l ->w2n tab+88<=w2n l) /\Yckw s p tab stride.

Lemma Yev {F}(s:state 64 F)p r:Ycp s p r ->YAO s p r.
Proof. intros(tab & keys & nodes & ord & cap & size & stride & A & B & C & D & E & G & _);exists tab,keys,nodes,ord,cap,size,stride;auto 8. Qed.

Lemma YaTZ {F}(s t:state 64 F)tab stride a:
(forall i,i<88 ->Yj t tab i=Yj s tab i) ->YMc s tab stride a ->YMc t tab stride a.
Proof. intros Hdr C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). Qed.

Theorem YmX {F}(s t:state 64 F)p r:
Ycp s p r ->memaddrs t=memaddrs s ->
(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YdW s p a ->memory t a=memory s a) ->Ycp t p r.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & (l & data & count & c & P88 & (V0 & V8 & V16) & Rest) & Rb & Lh & Clear)Dom Mono Keep.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,Yxm s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YOS s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i)by(intros i I;unfold Yj;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i)by(intros i I;unfold Yj;apply Bd;left;rewrite Yq by lia;lia).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Del;left;reflexivity).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YSZ s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split]]]].
- exists l,data,count,c;split;[rewrite K88;exact P88|].
split;[unfold YfF;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl & Lp & Pos & Fit & Span & Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(Ya3F s t tab p Room Bd x));exact Px|exact Wx].
- intros l' L;rewrite K88 in L;exact(Lh l' L).
- intros l' d' c' A88 A0 A16 Cb;rewrite K88,P88 in A88;injection A88 as <-.
rewrite Hd in A0,A16 by(cbn;auto).
destruct(Clear l d' c' P88 A0 A16 Cb)as(Sc & Hc);split;[exact Sc|].
intros Lo i Ri;destruct(Hc Lo i Ri)as(Al & Cl);exact(conj(Mono _ Al)(YaTZ s t tab stride _ Hdr Cl)).
Qed.

 
Theorem Ydxa {F}(s t:state 64 F)ev rec entry cursor rv:
Ycp s ev rec ->mapped s ->YG ev ->Yo s cursor ->w2n cursor<=w2n Yy ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Ycp t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Clear)M Fr Hp Lim E Log Run.
pose proof(YhCN s t ev tab keys nodes ord cap size stride entry cursor rv P136 R Order Own Clear M Fr Hp Lim E Log Run)as ClearT.
set(P:=Yxm s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y28 s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(YaMg s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals t))
by(intros low A;exact(YdES low s t _ M A Run I)).
assert(Bd:forall a,YOS s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yj;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YSZ s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split;[|exact ClearT]]]]].
- apply(YgxM t ev P);[|exact Own'].
intros a A;exact(proj1(Ya3F s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yj in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.

Theorem Yf2n {F}(s t:state 64 F)ev rec b value ret:
Ycp s ev rec ->mapped s ->YG ev ->Ya s(strlit "t")(Y8(memory s)ev 136) ->
Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ycp t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Clear)M Fr T K V Run.
assert(Tt:Ya s(strlit "t")tab)by(unfold Y8 in T;change(theWord(Yj s ev 136))with(Y8(memory s)ev 136)in T;unfold Y8 in T;change(memory s(ev+n2w 136)%w)with(Yj s ev 136)in T;rewrite P136 in T;exact T).
destruct(Yk87 s t ev tab keys nodes ord cap size stride b value ret P136 R Order Own Lh Clear M Fr Tt K V Run)
as(P' & R' & Own' & Lh' & Clear').
exists tab,keys,nodes,ord,cap,size,stride;auto 8.
Qed.

 
Local Transparent Yi.
Theorem YbIB input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y7 t ->Ybd t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YdJ child /\
(w2n child<=scratchEnd ->Ycp t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YN _ _ Code _ _ At)|rewrite(YbN _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:YpE s)by(apply(YeD input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(YeD input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent & Ev).
destruct(Yjhf input ctxt s0 k s t kind msg ret D At Kind Msg Run Arena Empty)as(child & rec & -> & Cur & Cells & Pk).
destruct(YeuK s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
destruct(YeuL s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
destruct Below as(sp' & Fp' & Sp' & Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as <-.
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi;destruct(Pk Hi)as(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh).
rewrite P136 in L136;injection L136 as <-.
exists tab,keys,nodes,ord,cap,size,stride;split;[exact P136|split;[exact R|split;[exact Order|split;[exact Own|split;[exact Rb|split;[exact Lh|]]]]]].
intros l2 d2 c2 A88 A0 A16 Cb;rewrite G88 in A88;injection A88 as <-;rewrite G0 in A0;injection A0 as <-.
split;[intros _;exact Ord|intros Bad;lia].
Qed.

 
Definition YxP {F}(s:state 64 F)(tail:list(word 64*word 64)):=forall p r,List.In(p,r)tail ->Ycp s p r.

Theorem Yd1D {F}(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->YxP s tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r a,List.In(p,r)tail ->YdW s p a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YxP t tail.
Proof.
intros N Pk Hp Dom Mono High Heap p r In.
destruct(Ylf _ _ _ _ _ N p r In)as(Above & Fr).
apply(YmX s t p r(Pk p r In)Dom Mono).
intros a A;destruct(YaXP s p r hp(Yev s p r(Pk p r In))Hp Fr a A)as[H|H].
- exact(Heap p r a In A H).
- apply High;lia.
Qed.

 
Lemma YccB {F}(s:state 64 F)ev rec tail:Ycp s ev rec ->YxP s tail ->YxP s((ev,rec)::tail).
Proof. intros A T p r[E|In];[injection E as <- <-;exact A|exact(T p r In)]. Qed.
End Qf7.

Module QjA.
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
Import QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw.
Import QXZ Q3i QwF QZf QbA.

Import Q3C Q1j QLw QSA QKd QaL QfB.



Import QqM Qjz QaiR QXO QBm QCq QxN.
Import QbP QdK QaS Qhp QhU.

Import Qavb QTi Q3h Qyr Qxo QlZ.

Import QN QT QU Qak QY QaX QaF QaJ Qa7 QiG.
Import Qqq QIY Qav QQ Qat QaC.
Import QM6 Qad Qae QZ Qa2 QdL QaG Qar.

Import QDE Qaf4 Qkr QaiS QnQ QbS Q1k.

Import Qf7 Qaq.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yef {F}(s:state 64 F)(p b:word 64)(len:N):=exists tab keys nodes ord cap,
Yj s p 136=panSem.Word tab /\Yj s tab 32=panSem.Word keys /\Yj s tab 40=panSem.Word nodes /\
Yj s tab 48=panSem.Word ord /\Yj s tab 80=panSem.Word(n2w cap) /\cap<134217728 /\w2n nodes<scratchStart /\
b=keys /\w2n keys+len=w2n ord+(cap+1)*8.

 
Theorem YIC {F}(s:state 64 F)p r hp a:
YAO s p r ->YG p ->Yo s hp ->YdW s p a ->w2n a+8<=w2n hp ->
exists b len,Yef s p b len /\YA b len a.
Proof.
intros(tab & ok & on & oo & oc & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp A Below.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof R as(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Order as(S1 & S2 & S3 & S4 & S5).
pose proof(ready_heap s tab ok on oo oc size stride R)as(h & Hh & HhLim).
unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
change(w2n Yy)with scratchStart in *.
pose proof(w2n_lt p)as Pb.
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|[Hdr|(ns & c & Small & V & C & Lo & Up)]]].
+ exfalso;assert(w2n(p+n2w 88)%w=w2n p+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia);lia.
+ exfalso;assert(w2n(p+n2w 136)%w=w2n p+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia);lia.
+ exfalso;lia.
+ pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
rewrite(proj2 Ns)in V;injection V as <-;subst c.
destruct Place as[(Ek & En & Eo & Ec & _ & _)|(Sk & KE & NO & h2 & H2 & Bound & _)].
* exfalso;subst;lia.
* unfold Yo in Hp;rewrite Hp in H2;injection H2 as <-.
exists keys,(w2n ord+(cap+1)*8-w2n keys);split.
-- exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[lia|split;[reflexivity|lia]]]]]]]].
-- unfold YA;lia.
- exfalso;destruct Own as(l' & data & count & c & L' & _ & Sl & Lp & _).
rewrite L in L';injection L' as <-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

 
Theorem YccC {F}(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->YxP s tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->memory t a=memory s a) ->
YxP t tail.
Proof.
intros N Pk Hp Dom Mono High Seg.
apply(Yd1D s t root stack ev rec tail hp N Pk Hp Dom Mono High).
intros p r a In A Below.
destruct(Ylf _ _ _ _ _ N p r In)as(_ & Fr).
destruct(YIC s p r hp a(Yev s p r(Pk p r In))Fr Hp A Below)as(b & len & Rs & Cw).
exact(Seg p r b len In Rs a Cw).
Qed.
End QjA.

Module Qdp8.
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
Import QcW Qhz Qb1 QbF QbK Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s Qaw.
Import QXZ Q3i QwF QZf QbA.

Import Q3C Q1j QLw QSA QKd QaL QfB.



Import QqM Qjz QaiR QXO QBm QCq QxN.
Import QbP QdK QaS Qhp QhU.

Import Qavb Qyr Qxo QlZ.

Import QN QT QU Qak QY QaX QaF QaJ Qa7 QiG.
Import Qqq QIY Qav QQ Qat QaC.
Import QM6 Qad Qae QZ Qa2.

Import QDE Qaf4 Qkr QaiS QnQ QbS Q1k.


Import Qf7 Qaq.
Import Qmy Qar Qhy Qe2.

Import QSr Ql2 Q9D QTi QdL Qbb QaA Qage Qa9 QaT QaR QaG.

Import QjA Q3h Qbf.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem YjqA {F}(s:state 64 F)(bs tx msg fence first hp:word 64)rows owns(p tab ok on oo:word 64)oc size stride:
YcS s hp owns rows ->Yo s hp ->w2n hp<=w2n Yy ->
w2n bs+80<=w2n tx ->w2n tx+72<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n hp ->
Yj s p 136=panSem.Word tab ->Ymt s tab ok on oo oc size stride ->Yrn tab ok on oo p stride oc ->
(forall b len,Yef s p b len ->owns b len /\w2n msg+176<=w2n b) ->
forall a,YhQ bs tx msg rows a ->YaG(w2n a+8)(globals s) /\YMc s tab stride a.
Proof.
intros Gr Hp Lim B1 B2 B3 B4 B5 P136 R Order Res a A.
assert(Below:w2n a+8<=w2n hp).
{ destruct A as[Bc|[Tc|[Mc|(r & b & len & I & Seg & W)]]];unfold YA in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Limit);lia. }
split;[exists hp;split;[exact Hp|split;[lia|exact Lim]]|].
change(w2n Yy)with scratchStart in Lim.
apply(YeAl s tab ok on oo oc size stride p a R Order ltac:(lia)).
intros ns N40 Low k n o c K N O C Small.
pose proof R as(keys & nodes & ord & pos & next & root & tag & cap & (O0 & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O;rewrite V80 in C.
injection K as <-;injection N as <-;injection O as <-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
rewrite(proj2 Ns)in N40;injection N40 as <-.
destruct Place as[(Ek & En & Eo & Ec & Hl & _)|(Sk & KE & NO & h & H & Bound & _)].
- exfalso;change(w2n Yy)with scratchStart in Hl;lia.
- assert(Seg0:Yef s p keys(w2n ord+(cap+1)*8-w2n keys)).
{ exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[exact Low|split;[reflexivity|lia]]]]]]]]. }
destruct(Res _ _ Seg0)as(Own & Mlow).
destruct A as[Bc|[Tc|[Mc|(r & b & len & I & Seg & W)]]];unfold YA in *;unfold Ysv.
+ lia.
+ lia.
+ lia.
+ pose proof(proj2(proj1 Gr r I)keys _ b len Own Seg)as Ap;unfold YS in Ap;lia.
Qed.


 
End Qdp8.

Module QaA6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaG Qbf QaR Qar Qaq Qa4 QdL Qa9 Qbb Qbm Qcq QcV QaT Qad Qae QaO QaI Qbx QbM.
Open Scope N_scope.

Theorem Y8S {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) ->
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YZ t bs tx msg fence first after.
Proof.
intros Cover(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold YA in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:YcS s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready & Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide d size Segment)as(_ & _ & End).
unfold YS;right;lia. }
apply(Yki s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QaA6.

Module Qdp9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaG Qbf QaR Qar Qaq Qa4 QdL Qa9 Qbb Qbm Qcq QcV QaT Qad Qae QaO QaI Qbx QbM.
Open Scope N_scope.

Import QaA6 Qbb QaA Qage Qa9 QaT QaR QaG QdL.
 
Theorem YkKc {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) ->
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YZ t bs tx msg fence first after.
Proof.
intros Cover(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:YcS s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready & Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide d size Segment)as(_ & _ & End).
unfold YS;right;lia. }
apply(Yki s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qdp9.

Module Q6O.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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
Import Q3h QXo.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem Yiqa {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret hp:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->Yo s hp ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i) \/
exists ns os stop cap,2<=cap /\cap<134217728 /\Yj s tab 80=panSem.Word(n2w cap) /\YaOi t tab hp ns os stop cap stride /\
Yj t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M Hp T K V Run.
destruct(YavG cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall pos' next' root' live' tag',Y76 t tab keys nodes ord pos' next' root' size stride cap live' tag' ->
forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i).
{ intros pos' next' root' live' tag' Post' i I.
destruct Post as(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _).
destruct Post' as(_ & Head' & (_ & _ & _ & _ & _ & _ & _ & _ & Ks' & Ns' & _ & Os') & _).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- rewrite(proj2 Ks),(proj2 Ks');reflexivity.
- rewrite(proj2 Ns),(proj2 Ns');reflexivity.
- rewrite(proj2 Os),(proj2 Os');reflexivity.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(YdD3 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & _)).
left;exact(Same _ _ _ _ _ Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
pose proof Post as(O & Head & Lay & Rs).
destruct Floor as(h & Hpg & Lo & Up).
unfold Yo in Hp;rewrite Hp in Hpg;injection Hpg as <-.
assert(PlaceX:(w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hp in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yc15 s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hp Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)
as(Dt & [Post'|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Same _ _ _ _ _ Post').
+ right;exists ns,os,hp',cap;split;[exact C2|split;[exact Cb|]];split;[exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Arr|]].
destruct Post' as(_ & Head' & _).
exact(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.

Import Qdp8 Qdp9 Ql2 QjA Qbb QaA Qage Qa9 QaT QaR QaG QdL Qxo.

 
Theorem YhwN {F}(s t:state 64 F)bs tx msg fence first owns p tab keys nodes ord cap size stride b value ret:
YZ s bs tx msg fence first owns ->YG p ->Yj s p 136=panSem.Word tab ->
Ymt s tab keys nodes ord cap size stride ->Yrn tab keys nodes ord p stride cap ->
(forall b len,Yef s p b len ->owns b len /\w2n msg+176<=w2n b) ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
let after:=fun b len=>owns b len \/Yef t p b len in
YZ t bs tx msg fence first after /\
(forall b len,Yef t p b len ->after b len /\w2n msg+176<=w2n b).
Proof.
intros Rt Fr P136 R Order Res M T K V Run after.
pose proof Rt as(hp & _ & _ & _ & H & Ah & Hi & B1 & B2 & B3 & B4 & B5 & _).
destruct(Yoy s t hp ret M H Ah Hi Run)as(G & stop & Hs & As & Span).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(K136:Yj t p 136=Yj s p 136).
{ unfold Yj;apply(YaqO s t tab keys nodes ord b _ cap size stride value ret R M T K V Run).
- change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YEm,Ysv;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;right;lia. }
pose proof(Yiqa s t tab keys nodes ord b cap size stride value ret hp R M H T K V Run)as Cls.
assert(Cover:(forall b len,Yef t p b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) /\
(forall b len,Yef t p b len ->w2n msg+176<=w2n b)).
{ split;intros b0 len(tab' & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len);
rewrite K136,P136 in Q136;injection Q136 as <-;
(destruct Cls as[Same|(ns & os & st & c0 & C2 & Cb0 & C80s & Arr & C80t)];
[assert(Rs:Yef s p k len)by(exists tab,k,n,o,c;rewrite <-!Same by(cbn;auto);auto 12);destruct(Res _ _ Rs)as(Ow & Ml)|]).
- left;exact Ow.
- destruct Arr as(A32 & A40 & A48 & L1 & L2 & L3 & L4 & _ & _ & _ & Hst).
change(Yj t tab 32=panSem.Word hp)in A32;change(Yj t tab 48=panSem.Word os)in A48.
rewrite K32 in A32;injection A32 as ->;rewrite O48 in A48;injection A48 as ->.
rewrite C80 in C80t;assert(Ec:(n2w(2*c0):word 64)=n2w c)by congruence;apply(f_equal(@w2n 64))in Ec;
rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
unfold Yo in Hst,Hs;rewrite Hs in Hst;injection Hst as <-.
right;lia.
- exact Ml.
- destruct Arr as(A32 & _).
change(Yj t tab 32=panSem.Word hp)in A32;rewrite K32 in A32;injection A32 as ->;lia. }
destruct Cover as(Cover & Msg).
split.
- apply(YkKc s t bs tx msg fence first hp stop owns after);
[intros b0 len[Old|New];[now left|exact(Cover b0 len New)]|exact Rt|exact H|exact Hs|exact As|exact Span
|exact(G(strlit "bs")(or_introl eq_refl))|exact(G(strlit "ts")(or_intror(or_introl eq_refl)))
|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
intros o f w Bo Fo Wo Gr a A.
destruct(YjqA s bs tx msg fence first hp _ owns p tab keys nodes ord cap size stride Gr H Hi B1 B2 B3 B4 B5 P136 R Order Res a A)as(Al & Cl).
exact(YaUJ s t tab keys nodes ord b a cap size stride value ret R M T K V Run Al Cl).
- intros b0 len S;split;[right;exact S|exact(Msg b0 len S)].
Qed.
End Q6O.

Module QK1.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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
Import QjA Qf7 Qjz QnQ QbS Qaq QhU Qxo.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YF1 {F}(s:state 64 F)p r b len a:
YAO s p r ->Yef s p b len ->YA b len a ->YaG(w2n a+8)(globals s).
Proof.
intros(tab & ok & on & oo & oc & size & stride & P136 & R & Order & _)(tab' & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len) (Lo & Hi).
rewrite P136 in Q136;injection Q136 as <-.
destruct R as(keys & nodes & ord & pos & next & root & tag & cap & (O0 & Head & Lay & Rs) & _ & _ & _ & _ & _ & _ & Cb' & _ & _ & _ & _ & _ & _ & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ns)in N40;injection N40 as <-;rewrite(proj2 Os)in O48;injection O48 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C80;injection C80 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
destruct Place as[(_ & _ & _ & _ & Hl & _)|(_ & _ & _ & h & H & Bound & Top)].
- exfalso;change(w2n Yy)with scratchStart in Hl;lia.
- exists h;split;[exact H|split;[lia|exact Top]].
Qed.

 
Theorem YhwM {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret hp:
nested_frames root stack((ev,rec)::tail) ->YxP s tail ->Yo s hp ->
Ymt s tab keys nodes ord cap size stride ->Yrn tab keys nodes ord ev stride cap ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->YMc s tab stride a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YxP t tail.
Proof.
intros N Pk Hp R Order M T K V Sep Run.
destruct(Ya3G s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(_ & Dom).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(YccC s t root stack ev rec tail hp N Pk Hp Dom).
- intros low A;exact(YF6 low s t _ M A Run I).
- intros a A;apply(YaqO s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
+ destruct(YaJ _ _ _ N)as((Fe & _) & _);pose proof Fe as(Pf & _);change(w2n Yy)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
+ unfold YEm,Ysv;repeat split;right;lia.
- intros p r b0 len In Rs a Cw.
exact(YaUJ s t tab keys nodes ord b a cap size stride value ret R M T K V Run
(YF1 s p r b0 len a(Yev s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.

 
Theorem YhwL {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret:
nested_frames root stack((ev,rec)::tail) ->YxP s tail ->
Ymt s tab keys nodes ord cap size stride ->Yrn tab keys nodes ord ev stride cap ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->YMc s tab stride a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall p r b0 len,List.In(p,r)tail ->Yef t p b0 len ->forall a,YA b0 len a ->YMc t tab stride a.
Proof.
intros N Pk R Order M T K V Sep Run p r b0 len In Rt a Cw.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct(Ylf _ _ _ _ _ N p r In)as(Above & Fr).
pose proof(Yev s p r(Pk p r In))as(tab' & ok & on & oo & oc & size' & stride' & P136 & R' & Order' & _ & Rb & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(YaJ _ _ _ N)as((Fe0 & Gap0 & _) & _).
assert(Keep:forall x,w2n ev+280<=w2n x ->w2n x<w2n p+280 ->memory t x=memory s x).
{ intros x A B;apply(YaqO s t tab keys nodes ord b x cap size stride value ret R M T K V Run).
- destruct(YaJ _ _ _ N)as((Fe & _) & _);pose proof Fe as(Pf & _);change(w2n Yy)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
- destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
unfold YEm,Ysv;repeat split;right;lia. }
assert(Hdr:forall i,i<=136 ->Yj t tab' i=Yj s tab' i /\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yef s p b0 len).
{ destruct Rt as(tb & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(Hdr 136 ltac:(lia)))in Q136;rewrite P136 in Q136;injection Q136 as <-.
rewrite(proj1(Hdr 32 ltac:(lia)))in K32;rewrite(proj1(Hdr 40 ltac:(lia)))in N40;
rewrite(proj1(Hdr 48 ltac:(lia)))in O48;rewrite(proj1(Hdr 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YenB s t tab keys nodes ord b a cap size stride value ret R M T K V Run
(YF1 s p r b0 len a(Yev s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.

Import QjT QLZ QTi QDE QbA.
 



 
Theorem YlFD {F}(s t:state 64 F)ev rec tab rv:
mapped s ->YG ev ->Ya s(strlit "dst")tab ->Yj s ev 136=panSem.Word tab ->Ycp s ev rec ->
evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->Ycp t ev rec.
Proof.
intros M Fr Dst P136 Pk Run.
set(P:=fun st:state 64 F=>Ycp st ev rec /\Yj st ev 136=panSem.Word tab).
enough(H:P(Yl t))by exact(proj1 H).
refine(YbAB s P(proj1 M)_ t rv Run(conj Pk P136)).
intros entry finish v At Set_(Pe & Q136).
destruct(YapF s entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Tl:Ya entry(strlit "t")(Y8(memory entry)ev 136)).
{ unfold Y8;change(memory entry(ev+n2w 136)%w)with(Yj(Yl entry)ev 136);rewrite Q136;exact T. }
pose proof(Yf2n entry finish ev rec key(Word val)v Pe Me Fr Tl K V Set_)as Pf.
split;[exact Pf|].
destruct Pf as(tab' & _ & _ & _ & _ & _ & _ & P' & _).
destruct Pe as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P0 & R0 & O0 & _).
change(Yj entry ev 136=panSem.Word tab)in Q136;change(Yj entry ev 136=panSem.Word tab0)in P0;rewrite Q136 in P0;injection P0 as E0;subst tab0.
destruct(Ya3G entry finish tab _ _ _ key _ _ _(Word val)v R0 Me T K V Set_)as(_ & _).
pose proof O0 as(_ & _ & _ & _ & Top).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite(YaqO entry finish tab _ _ _ key _ _ _ _(Word val)v R0 Me T K V Set_);[exact Q136| |].
- change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(L1 & L2 & L3 & L4 & L5);lia.
- unfold YEm,Ysv;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(_ & A1 & A2 & A3 & A4);repeat split;right;lia.
Qed.
End QK1.

Module Qt3.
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
Open Scope N_scope.
Local Opaque Yi evaluate.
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
Import QjA Qf7 Qjz QnQ QbS Qaq QhU Qxo.

Import QK1 Qcc Qbh QqM QBm QCq.
Open Scope N_scope.
Local Opaque evaluate.

Lemma YeXm {F}(s:state 64 F)tab ok on oo oc size stride:
Ymt s tab ok on oo oc size stride ->Yj s tab 8=panSem.Word(n2w stride) /\stride<1048576.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & _) & _ & _ & _ & _ & _ & _ & _ & Sb & _).
split;[exact(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))|exact Sb].
Qed.

 
Definition Yba8 {F}(s:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall tab stride,
Yj s ev 136=panSem.Word tab ->Yj s tab 8=panSem.Word(n2w stride) ->stride<1048576 ->
forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->YMc s tab stride a.

Definition YtC {F}(s:state 64 F)(ev rec:word 64)(tail:list(word 64*word 64)):=Ycp s ev rec /\YxP s tail /\Yba8 s ev tail.



Lemma Yk7l {F}(s:state 64 F)ev tail tab keys nodes ord cap size stride:
Yba8 s ev tail ->Yj s ev 136=panSem.Word tab ->Ymt s tab keys nodes ord cap size stride ->
forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->YMc s tab stride a.
Proof. intros Sep P136 R;destruct(YeXm s tab keys nodes ord cap size stride R)as(S8 & Sb);exact(Sep tab stride P136 S8 Sb). Qed.

 
Theorem YcuL {F}(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,w2n rec+104<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef s p b len ->forall a,YA b len a ->memory t a=memory s a) ->
YtC t ev rec tail.
Proof.
intros N(Act & Tl & Sep)Hp Dom Mono High Seg.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
split;[|split].
- apply(YmX s t ev rec Act Dom Mono).
intros a A;destruct(YaXP s ev rec hp(Yev s ev rec Act)Hp Fe a A)as[H|H].
+ destruct(YIC s ev rec hp a(Yev s ev rec Act)Fe Hp A H)as(b & len & Rs & Cw).
exact(Seg ev rec b len(or_introl eq_refl)Rs a Cw).
+ exact(High a H).
- apply(YccC s t root stack ev rec tail hp N Tl Hp Dom Mono).
+ intros a A;apply High;lia.
+ intros p r b len In;exact(Seg p r b len(or_intror In)).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(Ylf _ _ _ _ _ N p r In)as(Above & Fr).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i)
by(intros i I;unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(Yev s p r(Tl p r In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i /\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yef s p b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YaTZ s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.

 
Theorem YQP {F}(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YdW s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->memory t a=memory s a) ->
YtC t ev rec tail.
Proof.
intros N(Act & Tl & Sep)Hp Dom Mono Own High Seg.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
split;[exact(YmX s t ev rec Act Dom Mono Own)|split].
- exact(YccC s t root stack ev rec tail hp N Tl Hp Dom Mono High Seg).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(Ylf _ _ _ _ _ N p r In)as(Above & Fr).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply Own;left;exists tab0;split;[exact P136|right;left;reflexivity]).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i I;unfold Yj;apply Own;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Hdr in T8 by lia.
pose proof(Yev s p r(Tl p r In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i /\Yj t p i=Yj s p i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yef s p b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YaTZ s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.

Import QBm QDE Qjz.
 
Theorem YP4 {F}(s:state 64 F)(ev rec base:word 64)cap(hp:word 64):
YAO s ev rec ->YG ev ->Yo s hp ->scratchStart<=w2n base ->w2n base+32*cap<=w2n ev ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*cap<=w2n rec+104 ->
forall a,YdW s ev a ->w2n a+8<=w2n base \/w2n base+32*cap<=w2n a.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp Lo Hi Place a A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
pose proof(Lh l L88)as Tl.
assert(Pl:w2n l+24<=w2n base \/w2n base+32*cap<=w2n rec+104)by(destruct Place as[P|P];[left;exact(P l L88)|right;exact P]).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y28 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H].
+ left;lia.
+ destruct(YbXy s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- rewrite L88 in L';injection L' as <-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Import QFV QdS Qb8 Qcf QdX Qpf.
 
Theorem YheO {F}(s t:state 64 F)root stack ev rec tail i j sp hp rv:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->mapped s ->
Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yaw s ev rec ->
(forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YtC t ev rec tail.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev & R & Empty & Placed) & Bank & Record)Place Run.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(YaEC s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(YQP s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaG in *;rewrite G;exact A.
- intros a A;apply Keep;unfold Ylg.
destruct(YP4 s ev rec b(w2n c)hp(Yev s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ylg;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ylg.
destruct(YF1 s p r b0 len a(Yev s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
Qed.
End Qt3.

Module Qdqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QT QN QU QY QZI Qat QRS QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QXZ QSA QbF Q1i Q2k QOX QNq Qa2 QXC Qb1 QZf QfB QbA.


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
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import Qbtd Qbhr.

Import QQ Qcpt QbF QRS QbIN QcBI Qajz Qag6.
Import Q3i QbV1.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Theorem Yhy1 {F}(s t:state 64 F)fp sp e msg rv:
mapped s ->FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->exists l,Yj t e 88=panSem.Word l /\w2n l+24<=w2n sp.
Proof.
intros M Fp Sp Ord Ceiling Ev Mg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YeK1 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(YcM _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e /\Ya entry(strlit "logs")l /\Ya entry(strlit "msg")msg)by
(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs & Mge).
destruct(YbE entry u _(Var Local(strlit "logs"))_ _(Ybc entry _ e(n2w 88)Base)Logs Store)as(_ & Pub & Other).
destruct(Ybi _ _ _ _ Store)as(Loc & Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YP _ _ _ _ Store(YP _ _ _ _ Call M))).
exists l;split;[|lia].
change(memory last(e+n2w 88)%w=panSem.Word l);rewrite(proj2(YcWQ u last fp data e(e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)).
exact Pub.
Qed.

 
Theorem Yhzf {F}(s t:state 64 F)e msg fp sp ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->exists l,Yj t e 88=panSem.Word l /\w2n l+24<=w2n sp.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybc s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(Yc6t entry z len rv Map eq_refl Call)as Fit.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e /\ Ya next(strlit "msg")msg /\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YP _ _ _ _ Put(YP _ _ _ _ Call Map:mapped next))).
assert(Fu:FLOOKUP(globals u)Yzw=Some(ValWord fp)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact Fp. }
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord bm)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yhy1 u last fp bm e msg ret MapU Fu Su Low ltac:(lia)Eu Mu Room End)as(l & Pl & Hl).
exists l;split;[exact Pl|lia].
Qed.


Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbMF Qb1v QbF.
Import Qb72.
Import QaDg QaES QbV1 QbIN.
Import Qb1B QcfH.
 
Theorem Yjd5 {F} (s t:state 64 F)e msg sm fm ret:
mapped s ->Ybd s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(YaHk,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\Yj t e 8=panSem.Word base /\Yj t e 16=panSem.Word(n2w 0) /\Yj t e 232=panSem.Word(n2w 32) /\Yj t e 128=panSem.Word(n2w 0) /\
exists l,Yj t e 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y2T s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz & Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as <-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YyY in L2.
destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(Yya(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set(stack:=Ypx(n2w 1024)hi)in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\
Ya entry(strlit "mem_mark")fm /\ Ya entry(strlit "stack_mark")sm /\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(YcM _ _ _ _ _ _ Stores)as(x & Put & T1).
destruct(Ybi _ _ _ _ Put)as[Lx Gx].
destruct(YbE entry x _(local_arg "stack_mark")_ sm(Ybc _ _ _(n2w 208)De0)Sm0 Put)as(_ & W208 & Ox).
assert(Kx:Ya x(strlit "e")e /\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcM _ _ _ _ _ _ T1)as(y & Put8 & T2).
destruct(Ybi _ _ _ _ Put8)as(Ly & Gy).
destruct(YbE x y _(local_arg "stk")_ stack(Ybc _ _ _(n2w 8)Ex)Sx Put8)as(_ & W8 & Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcM _ _ _ _ _ _ T2)as(w & Put232 & Tail).
destruct(Ybi _ _ _ _ Put232)as(Lw & Gw).
destruct(YbE y w _(panLang.Const(n2w 32))_(n2w 32) (Ybc _ _ _(n2w 232)Ey)eq_refl Put232)as(_ & W232 & Ow).
assert(Keys:Ya w(strlit "e")e /\ Ya w(strlit "msg")msg /\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew & Sw & Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(Ybg6 _ _ _ _ Tail(YP _ _ _ _ E Map))).
destruct(Yf6u _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as(u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as(f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p)in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as(oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:Ybd u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
destruct Au as(lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:Yj w e 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yj w e 128=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YgV2 _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
destruct(Yhzf u last e msg lowF stack ret(MapU Mw)Eu Mu Fptr Sptr Ord Bound Bounds End)as(l & L88 & Lb).
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yj last e 8=panSem.Word stack /\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0) /\
exists l,Yj last e 88=panSem.Word l /\w2n l+24<=w2n stack).
cut(Yj last e 8=panSem.Word stack /\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0));
[intros(A1 & A2 & A3 & A4);exact(conj A1(conj A2(conj A3(conj A4(ex_intro _ l(conj L88 Lb))))))|].
rewrite !K,!Keep by(unfold YbhN;auto).
repeat split;[unfold Yj;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.


Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qb1B Qb1.
Import QVD.
 
Theorem YiP5 {F} (s t:state 64 F)msg ret:
mapped s ->Ybd s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\Yj t child 8=panSem.Word base /\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0) /\
exists l,Yj t child 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;destruct(YdPi _ _ _ _ _ _ _ _ SM Look M)as(Gu & Cu & Smark).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc' & ls' & sh' & m' & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YdPi mid _ _ _ _ _ _ _ FM Look' M')as(Gv & Cv & Fmark).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YyY in Look''.
destruct(_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp & fp & S0 & F0 & Above & Room & -> & Mz & Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as <-;injection Smark as <-.
set(e:=Ypx(n2w 280)sp)in *;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "stack_mark")sp /\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De & Sr & Stack & Mark).
assert(Al:aligned 3 e=true)by(unfold e,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(YWH _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry)by(exact(Ybg6 _ _ _ _ Rest(YP _ _ _ _ E Map))).
assert(Em:Ybd entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:YdJ e).
{ apply YkS.
- exact(YbcS _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbcS _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(Yjd5 entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base & Limit & FinalArena & Slot & Height & Cap & Output & Logs).
pose proof(proj1 Cells)as End;exists fp,sp,e,base.
cut(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord e /\w2n e+280<=dimword 64 /\w2n fp<=w2n e /\(w2n fp<=w2n sp ->w2n e+280<=w2n sp) /\
w2n base+1024<=w2n e /\child_arena last'' base /\Yj last'' e 8=panSem.Word base /\Yj last'' e 16=panSem.Word(n2w 0) /\Yj last'' e 232=panSem.Word(n2w 32) /\Yj last'' e 128=panSem.Word(n2w 0));
[intros(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10(conj A11(conj A12 Logs))))))))))))|].
repeat split;assumption || reflexivity.
Qed.

Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qmo QgB QXi Qa2.
Import QbRw QcW.
Import QVD QcBK.
Import QyW.

 
Theorem YiQc {F} (s t:state 64 F)parent kind msg ret :
mapped s ->Ybd s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base l,ret=ValWord child /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n base /\
w2n base+1024<=w2n child /\Yj t child 8=panSem.Word base /\Yj t child 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Ev Cont K Msg E.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YiP5 entry u msg val Map Empty eq_refl New)as(fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output & (l & L88 & Lb)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply(Yf0u v z child parent kind msg base ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Below & NewArena) & Keep).
exists child,ptr,base,l;split;[exact Result|split;[exact Cur|split;[exact Below|split;[exact Size|split;[|split;[|exact Lb]]]]]].
- change(memory z(child+n2w 8)%w=panSem.Word base);rewrite Keep;[exact Base|rewrite Yq by lia;lia].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact L88|rewrite Yq by lia;lia].
Qed.
End Qdqa.

Module QOF.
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
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import QdX Qvk QoL.
Import Qpf Qi6 QoK Q8F Qma.
Import Qahd QQY Qp2 QzD.

Import QQ4.

 
Definition YBC {F}(s:state 64 F)(ev rec l:word 64):=forall base cap,
Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
w2n l+24<=w2n base \/w2n base+32*w2n cap<=w2n rec+104.

Lemma Yklg {F}(s t:state 64 F)child rec l r:
mapped s ->YG child ->YD s child ->Yge s child ->YtW s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YBC s child rec l ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->YBC t child rec l.
Proof.
intros M Fc Ev(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart)Width Place Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(YczK s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
intros b c Bb Cc;rewrite Bt in Bb;injection Bb as <-;rewrite Ct in Cc;injection Cc as <-;exact(Place base cap B C).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(YaBr s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]).
intros b c Bb Cc;rewrite Bn in Bb;injection Bb as <-;rewrite Cn in Cc;injection Cc as <-;rewrite Sz;right;lia.
* destruct(Yaap s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_ & _ & Eq).
intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite(f_equal fst Eq:memory t=memory s)in Bb,Cc;exact(Place b c Bb Cc).
Qed.

Import Qdqa.
Theorem Ydwp {F} (s t:state 64 F)parent kind msg ret :
mapped s ->Ybd s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec l,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
Yj t child 88=panSem.Word l /\YBC t child rec l.
Proof.
intros M Em Ev Cont K Msg E.
destruct(YiQc s t parent kind msg ret M Em Ev Cont K Msg E)as(child & rec & base & l & R & Cur & _ & _ & B8 & L88 & Lb).
exists child,rec,l;split;[exact R|split;[exact Cur|split;[exact L88|]]].
intros b c Bb Cc;rewrite B8 in Bb;injection Bb as <-;left;exact Lb.
Qed.
End QOF.

Module Q06.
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
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.


Import QQ4 QOF Qt3 QK1 QjA Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.

Lemma Ydgu {F}(s:state 64 F)ev rec hp a:
YAO s ev rec ->YG ev ->Yo s hp ->YdW s ev a ->
w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n Yy)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Below:forall a,w2n a<w2n ev ->forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
{ intros x X i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[]]]];lia);lia. }
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]].
+ right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+ right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+ destruct(Y28 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(YbXy s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|].
right;split;[lia|apply Below;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;rewrite Li;split;[destruct I as[<-|[<-|[<-|[]]]];lia|apply Below;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.






 



Import QeN QiY QaE.
 



Import QhH Qel Qgw.
Lemma YaMR {F}(s:state 64 F)ev rec hp a:
YAO s ev rec ->YG ev ->Yo s hp ->scratchStart<=w2n rec ->YdW s ev a ->Yen ev rec a.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp Rlow A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n Yy)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x /\w2n x<w2n ev)) ->Yen ev rec x).
{ intros x X;split;[intros i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);lia|intro E;subst x;rewrite R32 in X;lia]. }
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]].
+ split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+ split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+ apply Gen;destruct(Y28 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(YbXy s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
apply Gen;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Theorem YerB {F}(s t:state 64 F)root stack ev rec tail hp err rv:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->mapped s ->
Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->YtC t ev rec tail.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
destruct(Ynl s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys & Keep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Yen ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(YQP s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(YaMR s ev rec hp a(Yev s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YF1 s p q b len a(Yev s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb;lia.
Qed.
End Q06.

Module Qk5.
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
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import Qjp QjL QbS Qq7 Qbh Qeq Qbq.

Import QN4 QpG QsG QoK QAC Q8F QGr Qgb.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ytw {F}(s:state 64 F)(ev a:word 64):=forall base cap,
Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a.
Definition Yls(ev rec a:word 64):=(w2n a+8<=scratchStart \/w2n rec+104<=w2n a) /\
forall i,List.In i[0;8;16;64;104;184;232] ->a<>(ev+n2w i)%w.

 
Lemma YBk {F} stmt(s:state 64 F)ev rec a value:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yls ev rec a ->
forall site f args,YcE f=true ->YJ site f args ->
YcC stmt s(fun x=>YZn x ev rec /\Ytw x ev a /\memory x a=value)site f args.
Proof.
intros M Fr Gap(Lev & Away)site f args Check Here x p ls rt o z At(Words & Ba & Old)Enter Body Good.
split;[exact(Ybri stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);
destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
assert(Transfer:forall y:state 64 F,memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w ->memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w ->Ytw y ev a).
{ intros y K8 K232 base cap B C;unfold Yj in B,C;rewrite K8 in B;rewrite K232 in C;exact(Ba base cap B C). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(YvH _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
assert(Keep:forall addr,(forall i,List.In i Y3P ->addr<>(ev+n2w i)%w) ->memory z addr=memory x addr).
{ intros addr Ap.
pose proof(YAI p en ev _ _ addr(proj1 Mx)Ex(Yyb _ _ Globals)
(YvH _ _ Calls)Foot Ap)as Safe.
exact(YgH p en addr(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body). }
split.
+ apply Transfer;apply Keep;intros i I;apply Fd;[cbn;auto|cbn in I|-*;tauto|cbn;auto|cbn in I|-*;tauto].
+ apply Keep;intros i I;apply Away;cbn in I|-*;tauto.
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QB3.YEh L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(YBw en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp rv Ex Read Body)as(_ & _ & K).
split;[apply Transfer;apply K;[apply(Fd 8 ltac:(cbn;auto)16 ltac:(cbn;auto))|apply(Fd 232 ltac:(cbn;auto)16 ltac:(cbn;auto))]|apply K,Away;cbn;auto 8].
+ pose proof(YNo en z tag ex(proj1 Mx)Body)as Eq.
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hp & Lo & Floor & Ordered & Top).
destruct Bank as(base' & cap' & top' & B' & C' & Hp' & Below & Apart).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hp in Hp';injection Hp' as <-.
pose proof(Ba base cap B C)as Bb.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
* destruct(YczK en z ev base sp cap fp top rv Mx Fr Ex B S C Room(proj2 Limit)Low Fit Hp Lo Floor Ordered Top Width Body)as(_ & Bt & Ct).
pose proof(YWG en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
split.
-- intros b c Bz Cz;rewrite Bt in Bz;injection Bz as <-;rewrite Ct in Cz;injection Cz as <-;exact Bb.
-- apply Keep;[unfold Ylg;lia|apply Away;cbn;auto].
* destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YaBr en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above & New).
pose proof(Yczw en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as Heap.
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
split.
++ intros b c Bz Cz;rewrite Bn in Bz;injection Bz as <-;rewrite Cn in Cz;injection Cz as <-.
assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]).
rewrite Sz;destruct Lev;lia.
++ destruct Lev as[H|H];[exact(Heap a H)|apply Above;[lia|intros i I;apply Away;destruct I as[<-|[<-|[<-|[]]]];cbn;auto 8]].
-- destruct(Yaap en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] & _);discriminate Bad.
+ change(tag=strlit "EvmErr")in Good;subst tag;destruct(YNP en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_ & _ & Eq).
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
Qed.

Theorem YatQ {F}stmt(s t:state 64 F)ev rec fuel r a:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
YZn s ev rec ->Ytw s ev a ->Yls ev rec a ->evaluate(stmt,s)=(r,t) ->YaU r ->
memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Ba Cls Run Flow.
set(P:=fun x:state 64 F=>YZn x ev rec /\Ytw x ev a /\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YhF x y ev rec Eq Stack)|split;[exact(Yal6 x y ev rec Eq Bank)|exact(ProofBatch0066.QAj.Ya85 x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem]. }
exact(proj2(proj2(YtX stmt s P Transfer _(Yoq stmt s P Transfer YcE
(YBk stmt s ev rec a(memory s a)M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Ba eq_refl))Run Flow))).
Qed.

Import Qt3 Q06 QOF Qf7 Qjz QjA QK1 QqM QbS QBl Qni QdO Qjg QBm QDE.

Lemma YaL4 {F}(s:state 64 F)ev rec hp a:
YAO s ev rec ->YG ev ->Yo s hp ->YdW s ev a ->
w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\w2n a<w2n ev) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh)Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y28 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(YbXy s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;left;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Theorem Yg96 {F}stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
YZn s ev rec ->Yj s ev 88=panSem.Word l ->YBC s ev rec l ->
evaluate(stmt,s)=(r,t) ->YaU r ->YtC t ev rec tail.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
pose proof Live as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Ysx stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->Ytw s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,Yls ev rec a ->Ytw s ev a ->memory t a=memory s a)
by(intros a K A;exact(YatQ stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yls ev rec a).
{ intros a[X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(YQP s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YOW YaOk Yie Ylu];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YP4 s ev rec base(w2n cap)hp(Yev s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YaL4 s ev rec hp a(Yev s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YF1 s p q b len a(Yev s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.

 
Lemma Y1I {F} stmt(s:state 64 F)ev rec l:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
forall site f args,YcE f=true ->YJ site f args ->
YcC stmt s(fun x=>YZn x ev rec /\YBC x ev rec l /\Yj x ev 88=panSem.Word l)site f args.
Proof.
intros M Fr Gap site f args Check Here x p ls rt o z At(Words & Pl & L88)Enter Body Good.
split;[exact(Ybri stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
pose proof Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;88;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;
destruct J as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !Off in E by lia;lia. }
assert(Transfer:forall y:state 64 F,(forall j,List.In j[8;88;232] ->memory y(ev+n2w j)%w=memory x(ev+n2w j)%w) ->
YBC y ev rec l /\Yj y ev 88=panSem.Word l).
{ intros y K;split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite K in Bb,Cc by(cbn;auto);exact(Pl b c Bb Cc)|unfold Yj;rewrite K by(cbn;auto);exact L88]. }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(YvH _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
apply Transfer;intros j J.
pose proof(YAI p en ev _ _(ev+n2w j)%w(proj1 Mx)Ex(Yyb _ _ Globals)
(YvH _ _ Calls)Foot ltac:(intros i I;apply Fd;[exact J|cbn in I|-*;tauto]))as Safe.
exact(YgH p en _(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QB3.YEh L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(YBw en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp rv Ex Read Body)as(_ & _ & K).
apply Transfer;intros j J;apply K;apply(Fd j J 16 ltac:(cbn;auto)).
+ pose proof(f_equal fst(YNo en z tag ex(proj1 Mx)Body):memory z=memory en)as Mem.
apply Transfer;intros j J;rewrite Mem;reflexivity.
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yklg en z ev rec l o Mx Fr Ex St Bank Width Pl Body Good)as Pz.
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hp & Lo & Floor & Ordered & Top).
split;[exact Pz|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
* pose proof(YWG en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
unfold Yj;rewrite Keep;[exact L88|unfold Ylg;rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia].
* destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YaBr en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above & _).
unfold Yj;rewrite Above;[exact L88|rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Off in E by lia;lia].
-- destruct(Yaap en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] & _);discriminate Bad.
+ change(tag=strlit "EvmErr")in Good;subst tag;destruct(YNP en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_ & _ & Eq).
unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);exact L88.
Qed.

Theorem YbQI {F}stmt(s t:state 64 F)ev rec l fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
YZn s ev rec ->YBC s ev rec l ->Yj s ev 88=panSem.Word l ->evaluate(stmt,s)=(r,t) ->YaU r ->
YBC t ev rec l /\Yj t ev 88=panSem.Word l.
Proof.
intros Check M Fr Gap Live Pl L88 Run Flow.
set(P:=fun x:state 64 F=>YZn x ev rec /\YBC x ev rec l /\Yj x ev 88=panSem.Word l).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack & Bank & Record) & Px & Lx);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YhF x y ev rec Eq Stack)|split;[exact(Yal6 x y ev rec Eq Bank)|exact(ProofBatch0066.QAj.Ya85 x y Eq Record)]]|].
split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Px b c Bb Cc)|unfold Yj in *;now rewrite Mem]. }
exact(proj2(YtX stmt s P Transfer _(Yoq stmt s P Transfer YcE
(Y1I stmt s ev rec l M Fr Gap)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Pl L88))Run Flow)).
Qed.
End Qk5.

Module Qatv.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qnp Qhn Qax Qct Qcu Qlb QbO QfC Qf1 Qao QaS QJ Qaf QN QT Qae Qad.

Import Qagf Qow Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.




 



Import Qyr QTi Qxo QY Qak QZ.
 
Lemma Yeyc {F}(s:state 64 F)tab ok on oo oc size stride a:
Ymt s tab ok on oo oc size stride ->
(forall keys ord cap,Yj s tab 32=panSem.Word keys ->Yj s tab 48=panSem.Word ord ->
Yj s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->w2n keys<=w2n ord ->w2n a+8<=w2n keys \/w2n ord+(cap+1)*8<=w2n a) ->
forall ns,Yj s tab 40=panSem.Word ns ->w2n ns<scratchStart ->YMc s tab stride a.
Proof.
intros R Apart ns N40 Heap keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
rewrite(proj2 Ns)in N40;injection N40 as <-.
change(w2n Yy)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & _)];[lia|].
destruct(Apart keys' ord' cap'(proj2 Ks)(proj2 Os)V80 Cb ltac:(nia))as[Lo|Hi'];unfold Ysv;repeat split;lia.
Qed.
End Qatv.

Module QajH.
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
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QPC Qaf1 Qcf.
Import Qni.
Import QNL.
Section SwapInvariantMem.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya0 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yd9(effect_function YcE fuel)stmt=true ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YG ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma YheK(s t:state 64 F)item sp r:
mapped s ->YG ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->YaU r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YjRe(s t:state 64 F)item r:
mapped s ->YG ev ->Ya s(strlit "item")item ->
P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YP _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yhv _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(YheK x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(YheK x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem YdbW b(s t:state 64 F)r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(Ycck b Range)as L.
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(YayQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YayQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Yccm b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YcC5 b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(YjRe en u _ result M Fr A(data s en eq_refl eq_refl Live)Body G)as Lu.
apply(data u t End);[|exact Lu].
rewrite(proj1(evaluate_invariants _ _ _ _ Run)).
exact(eq_sym(proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
End SwapInvariantMem.
End QajH.

Module QMF.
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
Import QdN QO3 QQX.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import Qjp QjL Qq7 Qbh Qeq Qbq.

Import QN4 QoK QAC Q8F QGr Qgb.

Import Qk5 QajH QMD QFV Qt3 Q06 QOF Qf7 Qjz QK1 QDE QbS Qb8 Qcf QdX QdS QaS Qad QsG QpG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YPz {F}(x:state 64 F)ev rec tail:YtC x ev rec tail ->exists hp,Yo x hp.
Proof.
intros((tab & keys & nodes & ord & cap & size & stride & _ & R & _) & _).
destruct(ready_heap x tab keys nodes ord cap size stride R)as(hp & H & _);exists hp;exact H.
Qed.

Lemma Yc01 {F}(x y:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->
YtC x ev rec tail ->YtC y ev rec tail.
Proof.
intros N D A Px;destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof(f_equal fst D:memory y=memory x)as Mem;pose proof(f_equal snd D:globals y=globals x)as Gl.
apply(YcuL x y root stack ev rec tail hp N Px Hp A);[intros low L;unfold YaG in *;rewrite Gl;exact L|intros;rewrite Mem;reflexivity|intros;rewrite Mem;reflexivity].
Qed.

 
Theorem YlrP {F} b(s t:state 64 F)root stack ev rec tail l r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
Yaw s ev rec ->YtC s ev rec tail ->YBC s ev rec l ->Yj s ev 88=panSem.Word l ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yaw t ev rec /\YtC t ev rec tail /\YBC t ev rec l /\Yj t ev 88=panSem.Word l.
Proof.
intros Range O M N Live Ps Pl L88 Run Flow.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>Yaw x ev rec /\YtC x ev rec tail /\YBC x ev rec l /\Yj x ev 88=panSem.Word l).
change(P t).
refine(YdbW ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A(Sx & Px & Plx & Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(Yei x y ev rec D Sx)|split;[exact(Yc01 x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yj in *;rewrite Mem;exact Lx].
- intros x(Sx & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx(Sx & Px & Plx & Lx)E Good.
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Sx as(St & Bk & R).
split;[exact(YXv stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(Yg96 stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(YbQI stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj(Sx & Px & Plx & Lx)E.
destruct(YPz x ev rec tail Px)as(hp & Hp).
destruct(YbzV x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(YaEC x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ylg;rewrite Off by lia;lia).
split;[exact Sy|split].
+ apply(YheO x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1].
+ split;[intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yj in *;rewrite Fk by lia;exact Lx].
- exact(conj Live(conj Ps(conj Pl L88))).
Qed.

Import Qfq QeO QfF QhH Qel QaK Qay QaH Qr9.
 
Theorem YlrJ {F}(s t:state 64 F)root stack ev rec tail l b:
144<=b<=159 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
Yaw s ev rec ->YtC s ev rec tail ->YBC s ev rec l ->Yj s ev 88=panSem.Word l ->
evaluate(Yz,s)=(None,t) ->
Yaw t ev rec /\YtC t ev rec tail /\YBC t ev rec l /\Yj t ev 88=panSem.Word l.
Proof.
intros Range Fetch M N Live Ps Pl L88 Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Yaw z ev rec /\YtC z ev rec tail /\YBC z ev rec l /\Yj z ev 88=panSem.Word l).
{ intros z r Run Good;exact(YlrP b en z root stack ev rec tail l r Range eq_refl M N Live Ps Pl L88 Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Plz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(Ycz z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Gl:globals t=globals u)by exact(f_equal(@globals 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YPz z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:YtC u ev rec tail)
by exact(YerB entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yc01 u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QMF.

Module QajV.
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
Import extra.
Import QQ QG QaV Qag.
Import Qchn Q2A QUY QLs Qcf Qni QgZ.
Import QyP Qsg.
Section ExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya0 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ybez;Yavw;YamN] ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YG ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(YaYb a b,x)=(r,u) ->YaU r ->P u.
Local Lemma Same_mem(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)). Qed.
Theorem Yf4Y(x t:state 64 F)key a b i j mx r:
mapped x ->YG ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(Ybfn key a b,x)=(r,t) ->Yaf r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(YaR9 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[YaR9 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ybrr key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ybrr;change(match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(YaR9 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ybfn in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same_mem x(empty_locals x)eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(YaYb a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ybez u t r(or_introl eq_refl) (YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem YlrW(s t:state 64 F)imm r:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->P s ->
evaluate(Yat5,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Yat5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(YdqQ en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(YbzW,?st)]=>set(x:=st)in E end.
destruct(evaluate(YbzW,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf4Y x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.

Theorem YlrZ(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(YaLn,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold YaLn in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(Ye4 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Yat5,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yat5,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(YlrW x last imm res Mu Fr Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.



Theorem YiEV(s t:state 64 F)i j r:
mapped s ->YG ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(Ybrf,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ybrf in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(YcSg false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ybrh,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ybrh,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "mx")(YVb false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Ya9i false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf4Y x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YVb false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.

Theorem YiE3(s t:state 64 F)imm r:
mapped s ->YG ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(Ybrg,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ybrg in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yavw,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Checked Yavw s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ydul s x _ _ Q R Branch)as Facts.
pose proof(Ydum imm Small)as Fit;unfold YbYD in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(YiEV x t _ _ r(YP _ _ _ _ Branch M)Fr I J Bi Bj(Same_mem s x E Live)Run Flow).
Qed.

Theorem YiER(s t:state 64 F)imm r:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(Ybre,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ybre in Run;destruct(YafS _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(YafS _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(YafS _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(YafS _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4 & E4 & F4).
destruct(YafS _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same_mem t5 t ltac:(congruence)).
exact(YiE3 s5 t5 imm r M Fr Small eq_refl eq_refl(Same_mem s s5 eq_refl Live)E5 Flow).
Qed.

Lemma YiEN(s t:state 64 F)imm r:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(Yaq7,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Yaq7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YamN,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Checked YamN s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[YamN Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(YiER s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem YiEZ(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(YaG4,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold YaG4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YP _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(Ydf(arithmetic_reader 1)(YbP 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(YdnD en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(Yaq7,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yaq7,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(YiEN x last imm res Mu Fr Nval Small(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.


End ExtendedSwapsMem.

Section ChargedExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya0 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yd9(effect_function YcE fuel)stmt=true ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YG ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(YaYb a b,x)=(r,u) ->YaU r ->P u.
Local Lemma YfCK stmt s t r:In stmt[Ybez;Yavw;YamN] ->
mapped s ->YG ev ->P s ->evaluate(stmt,s)=(r,t) ->YaU r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem YctG(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaLn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(YlrZ ev rec P Stack Data YfCK Positions x t r(YP _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YctF(s t:state 64 F)r:
mapped s ->YG ev ->P s ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaG4,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(YiEZ ev rec P Stack Data YfCK Positions x t r(YP _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwapsMem.


Lemma YcZj {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros(cost & Route)Look Op M Move Body Run Flow.
destruct(YkK _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold YkV in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QajV.

Module QeJ.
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
Import QlM.
Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.

Import QN4 QoK QAC Q8F QGr Qgb.

Import Qk5 QajH Qt3 Q06 QOF Qf7 Qjz QK1 QDE QaS.

Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QbF Qkt Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS Qeq QHv QJR.
Import Qgw Qk7 QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL Qjf Qfq QeO QfF QhH Qel QaK Qay QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition xinv {F}(ev rec:word 64)tail l(x:state 64 F):=
Yaw x ev rec /\YtC x ev rec tail /\YBC x ev rec l /\Yj x ev 88=panSem.Word l.

Lemma Yhz {F}(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N D A(Sx & Px & Plx & Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(Yei x y ev rec D Sx)|split;[exact(Yc01 x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yj in *;rewrite Mem;exact Lx].
Qed.

Lemma YbBs {F}stmt(x y:state 64 F)root stack ev rec tail l fuel rr:
nested_frames root stack((ev,rec)::tail) ->Yd9(effect_function YcE fuel)stmt=true ->mapped x ->
xinv ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaU rr ->xinv ev rec tail l y.
Proof.
intros N Checked Mx(Sx & Px & Plx & Lx)E Good.
destruct(YaJ _ _ _ N)as((Fx & Gap & _) & _).
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Sx as(St & Bk & R).
split;[exact(YXv stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(Yg96 stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(YbQI stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
Qed.

Lemma YdfM {F}(x y:state 64 F)root stack ev rec tail l i j sp rv:
nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->
Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l x ->
evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinv ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Sx & Px & Plx & Lx)E.
destruct(YaJ _ _ _ N)as((Fx & Gap & _) & _).
pose proof Fx as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(YPz x ev rec tail Px)as(hp & Hp).
destruct(YbzV x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(YaEC x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ylg;rewrite Off by lia;lia).
split;[exact Sy|split].
+ apply(YheO x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1].
+ split;[intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yj in *;rewrite Fk by lia;exact Lx].
Qed.

 
Lemma YlTL {F}(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinv ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
xinv ev rec tail l t.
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
apply(Yhz u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(YdfM en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

 
Theorem YfWH {F} exchange(s t:state 64 F)root stack ev rec tail l:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(en:=YaY s(n2w(YJL exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinv ev rec tail l z).
{ intros z r Run Good;destruct(YaVl exchange)as(Route & Look).
apply(YcZj en z _ _ _(xinv ev rec tail l)r Route Look eq_refl M
(fun x y D A=>Yhz x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinv ev rec tail l entry)by exact Live.
destruct exchange;
[refine(YctF ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|
refine(YctG ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinv ev rec tail l x)=>proj1(proj1 w))
|exact(fun x y D A=>Yhz x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>YlTL x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>YbBs stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YJL exchange))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as(Lz & Pz & Plz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(Ycz z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YPz z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:YtC u ev rec tail)
by exact(YerB entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yc01 u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QeJ.

Module QR8.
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
Import Qdi Qca.
Import QLO QAj.
Import Qkc Qbh Qeq QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qau Qa5 Qaj Qcy Qaw Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL Qjf QhH Qel.

Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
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
Import Qgw QpG Qia.
Import QeJ Qfq Qbc QQ QjA Qaq Qt3 Qf7 Qjz QK1 QbS QaS Qad Qb8.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yzc {F}(x y:state 64 F):mapped x ->mapped y ->memaddrs y=memaddrs x.
Proof. intros(_ & A)(_ & B);rewrite A,B;reflexivity. Qed.

 
Theorem YlTK {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinv ev rec tail l s ->evaluate(YOc,s)=(r,t) ->Yaf r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good.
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
pose proof(YbBs YPi u z root stack ev rec tail l 2 r N immediate_tail_checked Mu Lu Tail Flow)as Lz.
apply(Yhz z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply Yzc;[exact(YP _ _ _ _ Tail Mu)|exact(YP _ _ _ _ Run M)].
Qed.

Import Qa0 QgZ QXb QZL QZY Qah Qcf Qaaw QFU Qav6 QE6 Qx9 Qdi Qca QeO QfF QhH Qel QaK Qay QaH Q06.

Lemma YlTI {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinv ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(YbBs(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(YbBs(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(YlTK u t root stack ev rec tail l hp nbytes r(YP _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.

Theorem YlTJ {F} b(s t:state 64 F)root stack ev rec tail l hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinv ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinv ev rec tail l t.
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
pose proof(YlTI en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(Yhz u t root stack ev rec tail l N End);[|exact Lu].
apply Yzc;[exact(YP _ _ _ _ Body M)|exact(YP _ _ _ _ Run M)].
Qed.

 
Lemma YbS2 {F}(z t:state 64 F)root stack ev rec tail l exn:
mapped z ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yve,z)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Mz N(Lz & Pz & Plz & Lxz)Er Handler.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(Yg9 z t exn(proj1 Mz)Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(Ycz z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YPz z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:YtC u ev rec tail)
by exact(YerB entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yc01 u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
- intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
- unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem YlTM {F}(s t:state 64 F)root stack ev rec tail l hp b:
95<=b<=127 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinv ev rec tail l z).
{ intros z r Run Good;exact(YlTJ b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(YbS2 caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import Qb8 Qer QMF QBL Qjf QMD Qr9.
 
Theorem YlTN {F}(s t:state 64 F)root stack ev rec tail l op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinv ev rec tail l z).
{ intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(YbBs leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(YbS2 caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

 
Theorem YlTG {F}(s t:state 64 F)root stack ev rec tail l hp b:
Ypr b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(YfWH false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(YfWH true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
pose proof Live as(Ls & Ps & Pl & L88).
exact(YlrJ s t root stack ev rec tail l b(conj Lo Up)Fetch M N Ls Ps Pl L88 Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(YlTM s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(YlTN s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QR8.

Module Qaer.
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
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QwQ QdW QeO QaK Qac.
Import QAA QaUo QJ.
Theorem YRV {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s /\code entry=Yi /\ reached(Yh guestFn_frame_start)s prologue entry /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v /\Yl before=Yl z) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\Yl handler=Yl z /\code handler=Yi /\evaluate(Y6L,handler)=(None,before))) /\
evaluate(Y9g,before)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:reached(Yh guestFn_frame_start)s prologue entry)by(exact(Yf0F s C Tick)).
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] => destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y6L in B2 end.
destruct(evaluate(Y6L,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _(Yih Y6L eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End Qaer.

Module QMG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Ast.
Import QlO QdX Qah8 Qjn QVl QU4 Qdd QdH Qa2 ProtectedGlobal QhJ Qah QqC Qj5 QN QQ QG Qaa QJ QU QY Qap QZ.
Open Scope N_scope.

Lemma YaC0 {F}(s t:state 64 F)ev:
Yge s ev ->
(forall a,YaaX ev a ->memory t a=memory s a) ->
(exists fp top,FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\scratchStart<=w2n fp /\w2n fp<=w2n top<=w2n ev) ->
Yge t ev.
Proof.
intros(base & sp & cap & oldfp & oldtop & B & S & C & Size & Limit & Floor & Fit & _)Cells
(fp & top & Fp & Top & Lower & Order & Upper).
assert(W:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Cells;exists i;auto).
exists base,sp,cap,fp,top;rewrite !W by(cbn;auto);repeat split;try assumption;lia.
Qed.

Lemma Yg8M {F}(s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->Yge s ev ->globals t=globals s ->
(forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a) ->Yge t ev.
Proof.
intros Fr Gap St G Keep;apply(YaC0 s t ev St).
- intros a W;apply Keep;pose proof(proj2(Yaoa ev rec a Fr Gap W))as Above.
intro E;subst a;rewrite Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- destruct St as(b & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Lo & Ord & Hi).
exists fp,top;rewrite G;auto.
Qed.

Lemma Yen5 {F}(s t:state 64 F)ev raised v:
code s=Yi ->Yge s ev ->evaluate(YaX,s)=(Ydq raised v,t) ->
(forall a,YaaX ev a ->memory t a=memory s a) ->Yge t ev.
Proof.
intros C Stack Run Cells;apply(YaC0 s t ev Stack Cells).
destruct Stack as(b & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
assert(Initial:YdS(w2n ev)(globals s))by(exists fp,top;auto).
assert(Marks:YbnW s(w2n ev)0)by(intros st sh tail R _;exact(YaGC s st _ _ C Initial R eq_refl)).
destruct(YcN9 s(w2n ev)0 C Marks(YaX,s)(reached_root _ _)depth_locally_safe _ _ Run
ltac:(destruct raised;exact Logic.I)(N.le_0_l _)Initial)as(f & p & Fz & Tz & Bounds).
pose proof(YbD _ _(@Yms _ _)_ depth_keeps_frame_floor s t _ C Run)as K.
rewrite K,Fp in Fz;injection Fz as <-;exists fp,p;rewrite K;auto.
Qed.
End QMG.

Module QLP.
Import QY.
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
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qp2 Qji QcY Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qdd Qc6 QAf QhJ QKw QhG QhL QdX Qam QZ Qak QQ QbF Qbq QQ8 Qab QbB QaF QaJ.
Definition YctO {F}(s t:state 64 F)ev:=
forall a,YaaX ev a ->memory t a=memory s a.
End QLP.

Module QcXS.
Import Base Classical.
Import words.
Import string.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qag QQ QdW QVj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Continuation.
Context {F:Type}.
Definition Yh8B(r:option(result 64)) := match r with
| None => True | Some(panSem.Return v) => v=ValWord(n2w 0) | _=>False end.
Definition YaQq(p:prog 64):=forall(s t:state 64 F)r,mapped s ->
evaluate(p,s)=(r,t) ->Yh8B r ->Yx t=Yx s.
Lemma Yfk0 p:Ylk Ya45 p=true ->YaQq p.
Proof. intros A s t r M E _;exact(Yf6 _ Yanq p A s t r(proj1 M)E). Qed.
Lemma zero_seq a b:YaQq a ->YaQq b ->YaQq(Seq a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[x|]u]eqn:H;[injection E as <- <-;exact(A _ _ _ M H Z)|].
exact(eq_trans(B u t r(YP _ _ _ _ H M)E Z)(A s u None M H Logic.I)).
Qed.
Lemma zero_if g a b:YaQq a ->YaQq b ->YaQq(If g a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as _ <-;reflexivity].
destruct(negb _);[exact(A _ _ _ M E Z)|exact(B _ _ _ M E Z)].
Qed.
Lemma zero_dec x sh e p:YaQq p ->YaQq(Dec x sh e p).
Proof.
intros P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as _ <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;lazymatch type of B with evaluate(_,?st)=_=>exact(P st u o M B Z)end.
Qed.
Lemma zero_bind key sh f args p:Ya45 f=true ->YaQq p ->YaQq(DecCall key sh f args p).
Proof.
intros A P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _ <-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as _ <-;reflexivity].
destruct(clock s=?0);[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
pose proof(Yanq _ A _ _ _ _ L(set_locals ls(dec_clock s))u o(proj1 M)B)as Eq.
destruct o as[res|];[destruct res|];try solve[injection E as _ <-;exact Eq].
destruct(_ && _)%bool;[|injection E as _ <-;exact Eq].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>exact(eq_trans(P st y z(YP _ _ _ _ B M)Y Z)Eq)end.
Qed.
Lemma YjVf f args(s t:state 64 F)v:
evaluate(Call(Some(None,None))f args,s)<>(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try discriminate;destruct(negb _);discriminate.
Qed.
Lemma YlT2 g f args:YaQq(Seq(If g(Call(Some(None,None))f args)Skip)(panLang.Return(Const(n2w 1)))).
Proof.
intros s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If g _ _,s))as[[o|]u]eqn:H.
- injection E as <- <-;destruct o;try contradiction;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[exfalso;eapply YjVf;exact H|].
rewrite evaluate_eqn in H;discriminate.
- rewrite evaluate_eqn in E;injection E as <- <-;discriminate Z.
Qed.
Theorem Ykix:YaQq YjT.
Proof.
apply zero_dec;apply zero_seq;[apply zero_if;[apply zero_bind;[reflexivity|apply zero_if;[apply YlT2|apply Yfk0;reflexivity]]|apply Yfk0;reflexivity]|apply Yfk0;reflexivity].
Qed.
End Continuation.
End QcXS.

Module QbSN.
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
Import Qbe QrV Qd1 Qbv QaV Qbr Qao.
Import QaX QcXS Qv5 QfI.
Definition transfer_writer f:=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
End QbSN.

Module QcXT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak QbD Qaf QU.
Import QhG QaJ QaF QZ Qdu QdQ Qav.
Local Opaque evaluate Yi guestAst.
Import QY Qah Qdc Qce Ql1 QdW Qag.
Definition YfQK:=let fs:=call_closure 5000[] [strlit "run_precompile";strlit "precompile_index"]in fun f=>memb f fs.
Example dispatch_journal_check:
List.forallb(entry_ok(strlit "journal_n")YfQK)(functions guestAst)=true /\
keeps_key(strlit "journal_n")YfQK YjT=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlBR {F}(s t:state 64 F)ev msg r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 112=panSem.Word msg ->Yj s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run Good.
destruct(Yaor s t ev msg r Ev Ptr Run Good)as(Dp & Dm).
destruct(YeNi s t ev msg r Ev Dp Ptr Dm NoTransfer Run)as(u & Tail & End).
rewrite(f_equal snd End:globals t=globals u).
exact(Yao _ _(proj1 dispatch_journal_check)(YjT,YBV s msg)C(proj2 dispatch_journal_check)r u Tail).
Qed.
End QcXT.

Module QbJE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak QbD Qaf QU.
Import QhG QaJ QaF QZ Qdu QdQ Qav.
Local Opaque evaluate Yi guestAst.
Import QY Qah Qdc Qce Ql1 QdW Qag.
Import Qaer QcXT QwQ QAA Qac.
Definition YegN:=let fs:=call_closure 5000[] [strlit "frame_exception"]in fun f=>memb f fs.
Example catch_journal_checked:
List.forallb(entry_ok(strlit "journal_n")YegN)(functions guestAst)=true /\
keeps_key(strlit "journal_n")YegN Y6L=true /\
keeps_key(strlit "journal_n")YegN Y9g=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlBS {F}(s t:state 64 F)ev msg ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 112=panSem.Word msg ->Yj s msg 136=panSem.Word(n2w 0) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(YRV _ _ _ C Run)as(en & z & before & last & Entry & Code & Inside & Path & Tail & End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,Yl u=Yl v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite <-(Same _ _ Entry);apply(YlBR en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact NoTransfer. }
assert(Cb:code before=Yi).
{ rewrite <-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(Yao _ _(proj1 catch_journal_checked)(Y9g,before)Cb(proj2(proj2 catch_journal_checked))_ _ Tail).
change(J before=J s).
destruct Path as[(v & B & _ & S)|(err & handler & B & _ & S & Ch & H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(Yao _ _(proj1 catch_journal_checked)(Y6L,handler)Ch(proj1(proj2 catch_journal_checked))_ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End QbJE.

Module QbOa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak QbD Qaf QU.
Import QhG QaJ QaF QZ Qdu QdQ Qav.
Local Opaque evaluate Yi guestAst.
Theorem YktG {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycq x ->exists w,eval x(Ya7(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord w).
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(Ygb _ _ _ D P QG.entry_call start x Ycq Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply YbUx in Mark;subst p;unfold YaK7 in Edge;inversion Edge;subst.
destruct(Ygb _ _ _ D1 P1 QG.entry_call start z YaK7 Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply Ycbe in Mark;subst p.
assert(Mem:exists w,Ya z(strlit "snapshot")w /\FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord w)).
{ unfold Yaec in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
match goal with H:shape_of ?a=One |- _=>destruct(Ye4 a H)as[w ->];exists w end.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
lazymatch goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>
pose proof(Yuw _ _ _ _ B)as Val;
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YN _ _ Code _ _ R)B)as Data;
change(FLOOKUP(globals last)(strlit "journal_n")=Some(ValWord w));rewrite(f_equal snd Data:globals last=globals st);exact Val end. }
destruct Mem as(w & Val & Journal);exists w.
assert(Store:evaluate(Ytn,z)=(None,x))by assumption.
assert(G:=proj2(Ybi _ _ _ _ Store)).
split;[|rewrite G;exact Journal].
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Store as E;rewrite evaluate_eqn in E;cbn[Ytn evaluate_body Yfl eval extra.OPT_MMAP]in E;
destruct(FLOOKUP(globals z)(strlit "cur_cont"))as[[[rec]| |]|]eqn:H;try discriminate E;eexists;reflexivity. }
destruct Rec as(rec & Cur).
destruct(YbE z x(Yfl(strlit "cur_cont")24)(Var Local(strlit "snapshot"))_ w(Ydy z _ rec 24 Cur)Val Store)as(Domain & W & _).
apply(YNt x _(rec+n2w 24)%w _);[apply Ydy;now rewrite G|rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact Domain|exact W].
Qed.
End QbOa.

Module QbJF.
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
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QhH Qa7V Qa3Y QaK QaUY Qbtx QeG QdW.
Lemma Ykog {F}(s t:state 64 F)child rec ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros M Ev Cur Quiet Run.
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
pose proof(f_equal snd Same:globals before=globals s)as Gt;split.
+ exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "cur_cont"))Gt)Cur).
+ exact(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt).
- pose proof(YadW s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(YJQ st u child rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
assert(K:FLOOKUP(globals u)(strlit "journal_n")=FLOOKUP(globals st)(strlit "journal_n")).
{ refine(YbD _ _(Ybw _ 5)Ymd _ st u _(proj1 Mst)Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Before;change(Yx before=Yx u)in Before;injection Before as Bm Bg.
rewrite Bg;split;[exact Cu|exact(eq_trans K(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))]. }
destruct Pre as(R & K);destruct(YIT _ _ _ _ R Tail)as(Gl & Writes).
injection End as Mt Gt;now rewrite Gt,Gl.
Qed.

Definition YbIO {F}(s:state 64 F)rec :=
exists w,Yj s rec 24=panSem.Word w /\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem Ykoi {F}(s t:state 64 F)child rec ret:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG child ->
w2n rec+104<=w2n child ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YbIO s rec ->YbIO t rec.
Proof.
intros M Empty Ev Cur Fr Gap Q Run(w & At & Key).
destruct(Yag8 _ _ _ _ _ M Empty Ev Cur Fr Gap Q Run)as(_ & Keep).
pose proof(Ykog _ _ _ _ _ M Ev Cur Q Run)as Journal.
exists w;split;[|exact(eq_trans Journal Key)].
unfold Yj in *;rewrite Keep;[exact At|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq;assert(i<=192)by(repeat destruct In as[<-|In];try contradiction;lia).
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbJF.

Module QmS.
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
Import QaV Qap Qaer QhH Qce Qah.
Example prologue_keeps_active_pair:
keeps_key(strlit "ev")Yme prologue=true /\keeps_key(strlit "cur_cont")Yme prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YYN {F}(s t:state 64 F)ev rec a ret:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->Yen ev rec a ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\memory t a=memory s a.
Proof.
intros M Empty Ev Cur Fr Gap Away Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\memory before a=memory s a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z),
(Keep en z _ Site Entry B Logic.I),(f_equal memory Entry:memory en=memory s);exact(conj(proj2(Bind _ B))eq_refl).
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
destruct(Ynl st u ev rec err rv[]eq_refl Mst Em V R Fr Gap Loc Hand)as(_ & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(Safe a Away),(f_equal memory Hst:memory st=memory z),(Keep en z _ Site Entry B eq_refl),(f_equal memory Entry:memory en=memory s);auto. }
destruct Pre as(R & Word);destruct(YIT _ _ _ _ R Tail)as(G & W).
rewrite(f_equal globals End:globals t=globals last),(f_equal memory End:memory t=memory last),G.
split;[exact R|];destruct W as[->|(_ & Safe)];[exact Word|rewrite Safe by exact(proj2 Away);exact Word].
Qed.
End QmS.

Module Qn1.
Import QY.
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
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qp2 Qji QcY Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qdd Qc6 QAf QhJ QhG QhL QdX Qam QZ Qak QQ QbF Qbq QQ8 Qab QbB QaF QaJ.
Import QLP QdH Qay QaH Qb1 Qm3 QhH QaV Qs9 Qag QeG Qav QKw QdW QcW QbZ.

Definition YcN8 {F}(start:state 64 F)lower:=forall s en fin ev rec v,
reached QG.entry_call start preparation s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG ev ->w2n rec+104<=w2n ev ->
reached preparation s YaX en ->Yx en=Yx s ->
evaluate(YaX,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
YctO en fin ev.

Import QmS Qv5 Qd1 Qbr Qbe Qcv QaN Qao Qbv QiU.
End Qn1.

Module QZg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP Yi(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi guestAst.

Import QaoX QaHp QZ QaE QaTH QdS QlO Qn1 QLP Q9j Qbq QQ8 Qaj Qau Qaa QaN Qai Qaw QbZ.
Definition YdkO(ev a:word 64):=exists i,List.In i[24;32;40] /\ a=(ev+n2w i)%w.
Definition YbMm(ev a:word 64):=YaaX ev a \/YdkO ev a.
Lemma Yb6O ev a:YbMm ev a ->
exists i,List.In i[8;16;232;24;32;40] /\ a=(ev+n2w i)%w.
Proof. intros[(i & I & ->)|(i & I & ->)];exists i;split;auto;cbn in *;tauto. Qed.
Lemma YdrA {F}(s t:state 64 F)ev a e off:
YG ev ->YD s ev ->YbMm ev a ->(off=192 \/ off=200) ->
QaHp.word_locals s ->word_value e=true ->
evaluate(Store(Yfl(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_ & Bound & _)Current Field O Loc One Run.
destruct(Yb6O _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YKr _ e s t None(ev+n2w off)%w 8(Ydy s _ ev off Current)
ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Ydfk s e v Loc One V);reflexivity)Run)as(_ & Keep).
apply Keep;unfold Ylg;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.


Theorem YirB {F}(en t:state 64 F)ev msg ret a:
mapped en ->YD en ev ->Yj en ev 112=panSem.Word msg ->YdJ ev ->YG ev ->
w2n msg+176<=scratchStart ->YbMm ev a ->
(forall p s,reached YaX en p s ->QaHp.word_locals s) ->Ya3L en a ->
evaluate(YaX,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(Yb6O _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@Yl7 F a(memory en a)).
assert(Plan:YdX YaX en P YaX).
{ refine(YxF YaX en P(Yws a(memory en a))
YXo YaYj _ _ YaX direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold YXo in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(Yws _ _ s z);[|exact Prior].
exact(Ydf no_reads YgZ p Pure s z outcome(proj1 Ms)Eval).
+ apply YaC4 in Stores;unfold P,Yl7 in *.
pose proof(proj2(Yam _ _(proj1 active_writer_table)YaX en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YKN _ _ _ _ _ Eval Flow)as ->.
* rewrite(YdrA s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
* rewrite(YdrA s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YaQ9 en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YeC s ev 72 w Current Slot Read)as Value.
destruct(YbE s z _ _ _ _(Ybc s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YvO in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,Yl7 in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yws _ _ s z);[|exact Prior].
exact(Ydf _ YgZ(Yh guestFn_frame_state_gas_used)
eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.







Lemma YdqO {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->QaHp.word_locals s ->QaHp.word_locals t.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E W;[injection E as <-;exact W|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;exact(IH _ _ E W).
Qed.
End QZg.

Module Qa01.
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
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH.
Lemma Yiuy {F}(en s t:state 64 F)ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->
reached YaF en(Store a e)s ->Yavh a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold Yavh in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(Yepm en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(YKT Y3e YnV dispatch_frame_nested YaF FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w & ->).
destruct(YaqU a e Frame)as(i & Inside & ->).
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfl(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(Ydy s _ ev i(eq_trans G Ev))in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i Inside). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(YBi _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem YcOE input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
YdJ ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,List.In i[48;56;80;64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall p args,YJ p(strlit "compute_jumpdests")args ->
YcC YaF en(Yl7 addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f YbBI ->YJ p f args ->
YcC YaF en(Yl7 addr(memory en addr))p f args) ->
evaluate(YaF,en)=(r,t) ->Yaf r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@Yl7 F addr(memory en addr))end.
assert(Keep:YdX YaF en P YaF).
{ refine(YxF _ _ P(Yws addr(memory en addr))Yc8L Yc8K _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold Yc8L in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure s z o(YN _ _ C _ _ Visit)E)Val).
+ apply Yepb in Copy;subst p.
refine(YaYm YaF en P(Yws addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(Yepc start u b ls rt addr M
(Yad _ _ _ D)(Yn _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YN _ _ C _ _ At)as Cu;unfold P,Yl7 in *;
rewrite(YgH b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,Yl7 in *;
rewrite(Yiuy en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor(fun i H=>Away i(in_or_app[48;56;80] [64;72;184;192]i(or_introl H)))Visit Direct E);exact Val.
- intros p f args H Here;unfold Yc8K in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(Yeh YY2 Yajs dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:YeI b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaT YY2 Yajs dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,Yl7 in *;rewrite(YgH b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i H;apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror H)). }
pose proof(YSz s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,Yl7 in *;rewrite(YgH b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold YeUZ in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Qa01.

Module Q5T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdH QJ QT QN QQ QY QrW Qb1 QaE QfU QAV.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qyc Qbk.
Definition Ybqj(p:prog 64):=match p with
|Dec a _ _(Dec b _ _(Dec c _ _(DecCall d _ _ _ _)))=>
bool_decide(a=strlit "msg") && bool_decide(b=strlit "te") &&
bool_decide(c=strlit "benv") && bool_decide(d=strlit "written")
|_=>false end.
Definition Ycui f:=negb(bool_decide(f=strlit "set_delegation")).
Example delegation_body_cut:
forallb(cut_entry YbdM Ybqj Ycui)(functions guestAst)=true /\
Ye0 YbdM Ybqj Ycui YaX=true /\
Ye0 YbdM Ybqj Ycui Ycy=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YbFs {F}(en entry:state 64 F)ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->Yj en ev 112=panSem.Word msg ->
reached YaX en Ycy entry ->exists te count,
Yj en msg 8=panSem.Word te /\Yj en te 152=panSem.Word count /\count<>n2w 0.
Proof.
intros M E Cells Message At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init End At)as(q & x & Call & Site & _).
destruct(Yj en msg 8)as[te]eqn:T;destruct(Yj en te 152)as[count]eqn:N.
exists te,count;split;[reflexivity|split;[exact N|]].
intros ->;assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YafO en x ev msg te q(proj1 M)E Dom Message T N Site);congruence.
Qed.
End Q5T.

Module QW2.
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
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.

Import QWv Q5T.
Definition Ydiv {F}(en:state 64 F)msg addr:=
forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached YaX en Ycy entry ->forall site s f args b ls rt,
reached Ycy entry site s ->YJ site f args ->YbdN f=true ->
QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Theorem YcUe input ctxt s0 k en ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaX en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
YdJ ev ->Yj en ev 112=panSem.Word msg ->scratchStart<=w2n addr ->
(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Ydiv en msg addr ->
forall site s args b ls rt,reached YaX en site s ->YJ site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Ev Cells Msg Floor Away Data site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof(YN _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Body:reached YaX en Ycy entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YbFs en entry ev msg Me Ev Cells Msg Body)as(te & count & Te & N & Pos).
pose proof(Yn _ _ _ _ _ _ Root Body)as Hit.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
apply(YfNp input ctxt s0 k entry ev addr D Hit(eq_trans G Ev)Floor Away).
intros p u f xs q loc sh V Call Sel H;destruct(YcNN f Sel)as[Id|[Id|Other]];[subst f|subst f|exact(Data te count Te N Pos entry Body p u f xs q loc sh V Call Other H)].
- exact(YcST start u p xs q loc sh addr M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Hit V)Call H Floor).
- exact(YckO input ctxt s0 k entry p u xs q loc sh addr D Hit V Call H Floor).
Qed.
End QW2.

Module Qeo.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import QG QJ Qaf QfU Qao Qag QbRN QZc QcT Qer.
Definition YdO1 {F}(start:state 64 F):Prop:=
forall en site s xs b ls rt,reached QG.entry_call start YaF en ->
reached YaF en site s ->YJ site(strlit "htab_set")xs ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->
forall field h tab key,YDl(set_locals ls(dec_clock s))field h tab key ->
Ya2y(set_locals ls(dec_clock s))tab \/YaZt(set_locals ls(dec_clock s))tab.
End Qeo.

Module Q95.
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
Local Example log_floor_checks:
YjK[]log_body=true /\YhO log_body=true /\
excludes_site YlV Yl9 log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeGN {F}(en s:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
reached log_body en p s ->YaY9 p=true ->
YaG floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct log_floor_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached log_body en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(Ym0 log_body en floor Code NoReset YaY9
(proj2(proj2(proj2 ProofBatch0064.QaIk.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma Ygk1 {F}(en entry caller:state 64 F)root p floor span key target:
code en=Yi ->YaG floor(globals en) ->
reached log_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
YMy caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YN _ _ Code _ _ From)as EntryCode.
refine(Ycrb root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(YeGN en state floor _ Code Alloc
(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Definition Yadx(p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;panLang.Const off])_=>bool_decide(k=strlit "log") && (w2n off<=?32)
|_=>false end.
Definition YgkD(p:prog 64):=match p with
|panLang.Call _ f[Var Local k;_;panLang.Const n]=>bool_decide(f=strlit "memcpy") &&bool_decide(k=strlit "log_address") &&(w2n n=?20)
|_=>false end.
Theorem YeGZ {F}(en caller:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
lreach log_body en p caller ->Yadx p=true ->YMy caller(strlit "log")40 floor.
Proof. intros C A At Hit;exact(Ygk1 en en caller _ p floor 40(strlit "log")Yadx C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Theorem YjwR {F}(en caller:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
lreach log_body en p caller ->YgkD p=true ->YMy caller(strlit "log_address")24 floor.
Proof. intros C A At Hit;exact(Ygk1 en en caller _ p floor 24(strlit "log_address")YgkD C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.

Import QaU.


Import QU QZ.
Import Parameters.
Theorem YjxS {F}(en caller:state 64 F)floor off value dst:
code en=Yi ->YaG floor(globals en) ->
lreach log_body en(Store(increment(strlit "log")off)value)caller ->w2n off<=32 ->
eval caller(increment(strlit "log")off)=Some(ValWord dst) ->floor<=w2n dst /\w2n dst+8<=scratchStart.
Proof.
intros C A At Small Address.
assert(Test:Yadx(Store(increment(strlit "log")off)value)=true).
{ change((true && (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Small. }
destruct(YeGZ en caller floor _ C A At Test)as(base & Ptr & Low & High).
rewrite(Ybc caller _ base off Ptr)in Address;injection Address as <-.
replace(w2n(base+off)%w)with(w2n base+w2n off);[change(w2n Qae.Yy)with scratchStart in High;lia|].
symmetry;rewrite <-(n2w_w2n off)at 1;rewrite Yq by(change(w2n Qae.Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.

Import extra.
Theorem YjwQ {F}(en caller:state 64 F)floor src dst from len:
code en=Yi ->YaG floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "log_address");src;panLang.Const(n2w 20)])caller ->
extra.OPT_MMAP(eval caller)[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]=Some[ValWord dst;ValWord from;ValWord len] ->
floor<=w2n dst /\w2n dst+w2n len<=scratchStart.
Proof.
intros C A At Args;destruct(YjwR en caller floor _ C A At eq_refl)as(base & Ptr & Low & High).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Ptr;rewrite Ptr in Args;destruct(eval caller src);[|discriminate];injection Args as <- _ <-.
change(w2n(n2w 20:word 64))with 20;change(w2n Qae.Yy)with scratchStart in High;lia.
Qed.
End Q95.

Module QbJG.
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
Local Abbreviation YJJ:=(Yh guestFn_emit_transfer_log).
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao Qdy.
Local Example emitter_floor_checks:
YjK[]YJJ=true /\YhO YJJ=true /\
excludes_site YlV Yl9 YJJ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YizS {F}(en s:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->
reached YJJ en p s ->YaY9 p=true ->
YaG floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct emitter_floor_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached YJJ en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(Ym0 YJJ en floor Code NoReset YaY9
(proj2(proj2(proj2 ProofBatch0064.QaIk.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma YcO7 {F}(en entry caller:state 64 F)root p floor span key target:
code en=Yi ->YaG floor(globals en) ->
reached YJJ en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
YMy caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YN _ _ Code _ _ From)as EntryCode.
refine(Ycrb root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(YizS en state floor _ Code Alloc
(Yn _ _ _ _ _ _ From(Yac _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Import Q95.
Definition Ydtj(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "memzero")
|_=>false end.
Definition YclN(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be32")
|_=>false end.

Theorem YcPb {F}(en caller:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->lreach YJJ en p caller ->
(Yadx p=true ->YMy caller(strlit "log")40 floor) /\
(Ydtj p=true ->YMy caller(strlit "topics")96 floor) /\
(YclN p=true ->YMy caller(strlit "data")32 floor).
Proof.
intros C A At;repeat split;intros Hit.
- exact(YcO7 en en caller _ p floor 40(strlit "log")Yadx C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(YcO7 en en caller _ p floor 96(strlit "topics")Ydtj C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(YcO7 en en caller _ p floor 32(strlit "data")YclN C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
Qed.

Definition YclO(k:varname)(p:prog 64):=match p with
|Store _(Var Local name)=>bool_decide(name=k)|_=>false end.
Lemma YizX {F}(en caller:state 64 F)floor p:
code en=Yi ->YaG floor(globals en) ->lreach YJJ en p caller ->
(YclO(strlit "topics")p=true ->YMy caller(strlit "topics")96 floor) /\
(YclO(strlit "data")p=true ->YMy caller(strlit "data")32 floor).
Proof.
intros C A At;split;intros Hit.
- exact(YcO7 en en caller _ p floor 96(strlit "topics") (YclO(strlit "topics"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "topics")96(YclO(strlit "topics"))false YJJ=true);vm_compute;reflexivity)At Hit).
- exact(YcO7 en en caller _ p floor 32(strlit "data") (YclO(strlit "data"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "data")32(YclO(strlit "data"))false YJJ=true);vm_compute;reflexivity)At Hit).
Qed.
End QbJG.

Module QcFz.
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
Local Abbreviation YJJ:=(Yh guestFn_emit_transfer_log).
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao Qdy.
Import QbJG Q95 QEY QaU QlG Qbc QapV QnG Qbw QZ QU Qat Qmt Qae.
Import finite_map.
Import lemmas.
Import QND QaF QbK Qd1 Qbr.
Local Definition put off value:prog 64:=Store(increment(strlit "log")(n2w off))value.
Local Example record_stores:collect_sites Yadx YJJ=
[put 0(Var Global(strlit "vm_system_address"));put 8(Var Local(strlit "topics"));put 16(Const(n2w 3));put 24(Var Local(strlit "data"));put 32(Const(n2w 32))].
Proof. reflexivity. Qed.

Theorem Yeql {F}(en x t:state 64 F)floor q r a:
code en=Yi ->Yhq en(strlit "vm_system_address") ->YaG floor(globals en) ->
lreach YJJ en q x ->Yadx q=true ->evaluate(q,x)=(r,t) ->YaU r ->
w2n a+8<=floor ->memory t a=memory x a.
Proof.
intros C Sys Floor Site Mark Run Flow Low.
destruct(proj1(YcPb en x floor q C Floor Site)Mark)as(base & Log & Bound & High).
assert(Put:forall off val w,off<=32 ->eval x val=Some(ValWord w) ->q=put off val ->memory t a=memory x a).
{ intros off val w Lim Value ->;unfold put in Run.
pose proof(YKN _ _ _ _ _ Run Flow)as Normal;subst r.
apply(proj2(proj2(YbE x t _ _ _ w(Ybc _ _ base(n2w off)Log)Value Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(change(w2n Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YizX en x floor q C Floor Site)as(Topics & Data).
destruct(Yqg _ _ _ _ _(Yac _ _ _ _ Site)Sys)as(address & Addr).
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite record_stores in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Put 0(Var Global(strlit "vm_system_address"))address ltac:(lia)Addr eq_refl).
- destruct(Topics eq_refl)as(w & V & _);exact(Put 8(Var Local(strlit "topics"))w ltac:(lia)V eq_refl).
- exact(Put 16(Const(n2w 3)) (n2w 3)ltac:(lia)eq_refl eq_refl).
- destruct(Data eq_refl)as(w & V & _);exact(Put 24(Var Local(strlit "data"))w ltac:(lia)V eq_refl).
- exact(Put 32(Const(n2w 32)) (n2w 32)ltac:(lia)eq_refl eq_refl).
Qed.
End QcFz.

Module QcFA.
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
Local Abbreviation YJJ:=(Yh guestFn_emit_transfer_log).
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao Qdy.
Import QbJG Q95 QEY QaU QlG Qbc QapV QnG Qbw QZ QU Qat Qmt Qae.
Import finite_map.
Import lemmas.
Local Definition YcDy(off:N):exp 64:=if off=?0 then Var Local(strlit "topics")else increment(strlit "topics")(n2w off).
Local Definition copy_at off src len:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[YcDy off;src;Const(n2w len)].
Local Definition zero_at off len:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[YcDy off;Const(n2w len)].
Local Example topic_calls:
collect_sites Ydtj YJJ=[copy_at 0(Var Global(strlit "transfer_topic"))32;zero_at 32 12;copy_at 44(Var Local(strlit "sender"))20;zero_at 64 12;copy_at 76(Var Local(strlit "recipient"))20].
Proof. reflexivity. Qed.

Local Lemma Yhin {F}(s:state 64 F)base off:
Ya s(strlit "topics")base ->eval s(YcDy off)=Some(ValWord(base+n2w off)%w).
Proof. intros Ptr;unfold YcDy;destruct(N.eqb_spec off 0)as[->|Diff];[rewrite(proj1 WORD_ADD_0);exact Ptr|exact(Ybc _ _ _ _ Ptr)]. Qed.

Local Example topic_decls:
FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)) /\
FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YlzE {F}(x z:state 64 F)src off size body ls rt v a base:
code x=Yi ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yy ->off+size<=96 ->
entry_call x(strlit "memcpy")[YcDy off;src;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(dst & -> & Addr & D).
destruct(Ydi x _ _ _ _ _ _ _ _ 2%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(n & _ & Len & Nw).
rewrite(Yhin x base off Ptr)in Addr;injection Addr as <-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as <-.
change(w2n Yy)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(YVH _ z _ size v D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run);left;lia.
Qed.
Local Lemma YlzI {F}(x z:state 64 F)off size body ls rt v a base:
code x=Yi ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yy ->off+size<=96 ->
entry_call x(strlit "memzero")[YcDy off;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(dst & -> & Addr & D).
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(n & _ & Len & Nw).
rewrite(Yhin x base off Ptr)in Addr;injection Addr as <-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as <-.
change(w2n Yy)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(en:=set_locals ls(dec_clock x))in *.
assert(Below:w2n a+8<=w2n(base+n2w off)%w)by lia.
pose proof(Ya6l en(base+n2w off)%w size a D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia) (or_introl Below))as Sep.
exact(YgH(Yh guestFn_memzero)en a C Sep(_,en)(reached_root _ _)eq_refl _ _ Run).
Qed.
Theorem YclQ {F}(en x z:state 64 F)floor q f args body ls rt v a:
code en=Yi ->YaG floor(globals en) ->lreach YJJ en q x ->Ydtj q=true ->
YJ q f args ->entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n a+8<=floor ->memory z a=memory x a.
Proof.
intros C Floor Site Mark Here Enter Run Low.
destruct(proj1(proj2(YcPb en x floor q C Floor Site))Mark)as(base & Ptr & Bound & High).
pose proof(YcV _ _ _ _ C Site)as Cx.
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite topic_calls in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]];destruct Here as[Fname Arg];subst f args.
all:first[refine(YlzE x z _ _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia|
refine(YlzI x z _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia].
Qed.
End QcFA.

Module QatN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbP QdK QaS Qhp.
Import Qae QhU Qm5 Qad QQ Qay QaH Qnr Qak QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import QjF ProtectedGlobal Qa2 QbU QcU QaR Qbo Qqq Qj7 QZ QY Qab.
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation append:=(Yh guestFn_log_append).
Local Definition helpers:=map strlit["memcpy";"memzero";"bswap64";"st_be32";"st_be64";"u256_to_be32";"u256_is_zero";"lst_push";"log_append"].
Local Definition table:=fold_left Yp4 helpers YK9.
Local Definition YgRo:=map strlit["bs";"ts";"bal_accounts";"bal_idx_accts"].
Local Example log_effects:forallb(fun p=>arena_check table p &&forallb(fun k=>call_global_check k(preserves_key k 8)p)YgRo)[emitter;append]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yffe {F}(s t:state 64 F)b hp ret:
List.In b[emitter;append] ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(b,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
exists top,table_heap_frame s t hp top /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts").
Proof.
intros In M Ptr Al Limit E Words;pose proof log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena & Keys).
assert(Frontier:@Y5i(YaG(w2n hp))F b).
{ refine(Yp8 _(Ytr(w2n hp))_ _ _ Arena).
exact(YoB Yp4(@YtB(YaG(w2n hp))F)
(@YCI(YaG(w2n hp))(Ytr(w2n hp))F)helpers YK9(YazF(w2n hp))). }
assert(Alignment:@Y5i YEs F b).
{ refine(Yp8 _ Y6U _ _ _ Arena).
exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)helpers YK9 YaMd). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top & End & Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w & W & Alw);rewrite End in W;injection W as <-.
assert(Names:forall k,List.In k YgRo ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbD k _(Ybw k 8)_(proj1(forallb_forall _ _)Keys k K)s t _(proj1 M)E). }
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exists top;split;[constructor|split];try assumption;apply Names;cbn;tauto.
Qed.

Import Qap QU Qaf.
Import lemmas.
End QatN.

Module Qarc.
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
Local Abbreviation YJJ:=(Yh guestFn_emit_transfer_log).
Import Qax Qct Qcu Qlb QbO QfC Qf1 Qao Qdy.
Import QbJG Q95 QEY QaU QlG Qbc QapV QnG Qbw QZ QU Qat Qmt Qae.
Import finite_map.
Import lemmas.
Import QND QaF QbK Qd1 Qbr.
Import QcFz QcFA QatN QacU QcU QaR Qbo Qad Qqw Qis QeV Qd7 QY Qj7 Qqq QfI Qag Qac QQ.
Import Parameters.
Local Abbreviation append:=(Yh guestFn_log_append).
Local Definition names:=map strlit["u256_is_zero";"alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition allows f:=existsb(fun k=>bool_decide(k=f))names.
Local Definition leaf q:=Ysa q ||Yadx q.
Local Example log_checked:YeM leaf allows YJJ=true /\forallb Yeu names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Yckx:collect_sites YclN YJJ=[Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "amount");Var Local(strlit "data")]].
Proof. reflexivity. Qed.
Definition YcQA {F}(en:state 64 F):=forall q x args b ls rt,
lreach YJJ en q x ->YJ q(strlit "log_append")args ->entry_call x(strlit "log_append")args b ls rt ->
let call:=set_locals ls(dec_clock x)in exists ev log l data,b=append /\Ya call(strlit "e")ev /\Ya call(strlit "log")log /\
Yj call ev 88=Word l /\Yj call l 0=Word data /\Yj call l 8=Word(n2w 0) /\Yj call l 16=Word(n2w 4) /\
scratchStart<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev.

Theorem Yfff {F}(en t:state 64 F)hp ret:
mapped en ->Yhq en(strlit "vm_system_address") ->Yo en hp ->w2n hp<=w2n Yy ->
YcQA en ->evaluate(YJJ,en)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros M Sys H Max Layout Run a Low.
assert(Floor:YaG(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 F=>memory x a=memory en a).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y D Prev;unfold P in *;now rewrite(f_equal fst D:memory y=memory x). }
refine(Yawx YJJ en P Same leaf allows _ _ YJJ(proj1 log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+ exact(ProofBatch0063.Qis.YcYJ YJJ en P Same(proj1 M)q Pure).
+ intros x r y At Prior Ex Flow;unfold P in *;rewrite(Yeql en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(k & K & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
destruct(YcG x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 log_checked)f K)Enter Ex Flow)as(value & ->).
unfold P in *;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct Enter as(vs & _ & L & _);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@YsA F 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+ destruct Enter as(vs & _ & L & _);rewrite C in L;exact(f_equal(fun m=>m a)(Ya16 vs b ls rt(dec_clock x)y value L C Ex)).
+ refine(YclQ en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ refine(YclQ en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ assert(Mark:YclN q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(proj2(proj2(YcPb en x(w2n hp)q(proj1 M)Floor At))Mark)as(data & D & B & High).
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite Yckx in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter encode_decl eq_refl eq_refl)as(out & -> & Ep & Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as <-.
apply(proj2(YaSo(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yy);lia)Ex));left;lia.
+ destruct(Layout q x args b ls rt At Here Enter)as(ev & log & l & data & -> & Ev & Lg & L & D & N & Cap & Above & Gap & Span).
apply(YcfH(set_locals ls(dec_clock x))y ev log l data(n2w 0)(n2w 4)value C Ev Lg L D N Cap ltac:(vm_compute;reflexivity)Ex a).
* intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);change(w2n Yy)with scratchStart in Max;lia.
* rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst a;change(w2n Yy)with scratchStart in Max;lia.
Qed.

Import Q4L QcU.
Theorem YkET {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Yhq en(strlit "vm_system_address") ->
YcQA en ->evaluate(YJJ,en)=(Some(panSem.Return ret),t) ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg M Init Owned Room Before Sys Layout Run.
pose proof(proj1 Init)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Yfff en t h ret M Sys Ptr Max Layout Run)as Words.
destruct(Yffe en t YJJ h ret(or_introl eq_refl)M Ptr Al Max Run Words)as(top & Frame & Names & Ix).
split;[exact(YgJ en t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M Init Owned Room Frame Names Ix)|].
intros a A;apply Words;pose proof(Before a A);pose proof(Fits _ _ Owned);lia.
Qed.
End Qarc.

Module Qdqb.
Import Base.
Import words.
Import mlstring.
Import panLang.
Import panSem.
Import QaM QJ Qa3 QN QT.

Open Scope N_scope.

Section LinearPrefix.
Variables(mark atom:prog 64->bool) (binding:funname->bool).

Fixpoint lexical_spine_frame_check(p:prog 64):bool:=
if mark p then true else
match p with
| Seq a b=>atom a &&lexical_spine_frame_check b
| Dec _ _ _ b=>lexical_spine_frame_check b
| DecCall _ _ f _ b=>binding f &&lexical_spine_frame_check b
|_=>false
end.

Context {F:Type}(root:prog 64)(start:state 64 F)(cell:word 64).
Hypothesis atoms:forall p s t,
lreach root start p s ->atom p=true ->
evaluate(p,s)=(None,t) ->memory t cell=memory s cell.
Hypothesis calls:forall k sh f args tail s b ls rt value mid,
lreach root start(DecCall k sh f args tail)s ->binding f=true ->
QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
memory mid cell=memory s cell.

Theorem YjsF p(s finish:state 64 F)target:
lexical_spine_frame_check p=true ->lreach root start p s ->
caller_path mark target finish p s ->memory finish cell=memory s cell.
Proof.
intros Check Visit Path;induction Path as[
|key sh e body st val Unmarked Eval Shape Tail IH
|left right st mid Unmarked Eval Tail IH
|key sh f args body st pc ls rt val mid Unmarked Entry Eval Shape Ret Tail IH].
- reflexivity.
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
assert(At:lreach root start body(set_var key val st)).
{ exact(lrs _ _ _ _ _ _ Visit(l_dec _ _ _ _ _ _ Eval Shape)). }
exact(IH Check At).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Left & Right).
pose proof(atoms left st mid(lrs _ _ _ _ _ _ Visit(l_seql _ _ _))Left Eval)as Before.
exact(eq_trans(IH Right(lrs _ _ _ _ _ _ Visit(l_seqr _ _ _ _ Eval)))Before).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Call & Rest).
pose proof(calls key sh f args body st pc ls rt val mid Visit Call Entry Eval)as Before.
exact(eq_trans(IH Rest(lrs _ _ _ _ _ _ Visit(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Eval Shape Ret)))Before).
Qed.
End LinearPrefix.
End Qdqb.

Module QacF.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaQn Qe4 Qbs Q8d QadL QeT Qav QaY QfI Qag Qcv QaaY QaX QaJ Qam Qac QJ Qao Qaf QN QT QU QG Qcw.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition YbuN:=Yh guestFn_move_ether.
Local Definition Ycf3 key:list(exp 64):=
[panLang.Load YgM(Op asm.Add[Var Local key;Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition YdEw key addr tail:prog 64:=
DecCall key One(strlit "get_account")[Var Local addr]tail.
Local Definition YciU key addr:prog 64:=
panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local addr;Var Local key].
Local Definition YjJP:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YgOR:prog 64:=
panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")(Ycf3(strlit "r")).
Local Definition YeXN:prog 64:=
YdEw(strlit "r")(strlit "recipient")
(Seq(Y7w(strlit "r"))(Seq YgOR
(Seq(YaqB(strlit "r"))(Seq(YciU(strlit "r")(strlit "recipient"))YjJP)))).
Local Definition Yk7f:prog 64:=
DecCall(strlit "nb")YgM(strlit "u256_sub")(Ycf3(strlit "s"))
(Seq(YaqB(strlit "s"))(Seq(YciU(strlit "s")(strlit "sender"))YeXN)).
Local Definition YdmB:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition Yk7i:prog 64:=
DecCall(strlit "lt")One(strlit "u256_lt")(Ycf3(strlit "s"))
(Seq YdmB(Seq(Y7w(strlit "s"))Yk7f)).

Local Example move_ether_shape:
YbuN=YdEw(strlit "s")(strlit "sender")Yk7i.
Proof. reflexivity. Qed.

Local Example get_account_decl:
FLOOKUP Yi(strlit "get_account")=
Some([(strlit "addr",One)],(Yh guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example commit_decl:
FLOOKUP Yi(strlit "modify_state_commit")=
Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example add_decl:
FLOOKUP Yi(strlit "u256_add")=
Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_u256_add,YgM)).
Proof. vm_compute;reflexivity. Qed.
Local Example move_decl:
FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",YgM)],(YbuN,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi YbuN.

Definition YczC {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->
reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Local Lemma Ygkf {F} root(start s t:state 64 F)key addr tail ret a:
code s=Yi ->YczC root start a ->
reached root start(YdEw key addr tail)s ->
evaluate(YdEw key addr tail,s)=(Some(panSem.Return ret),t) ->
exists en last:state 64 F,reached root start tail en /\
evaluate(tail,en)=(Some(panSem.Return ret),last) /\memory en a=memory s a /\
memory t a=memory last a.
Proof.
intros Code Summary At Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof(Yai s _ _ _ _ _ _ _ _ Code get_account_decl Lookup)as ->.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,last end.
split;[exact Post|split;[exact Tail|split;[|exact(f_equal(fun x=>memory x a)Frame)]]].
exact(Summary _ _ mid value(or_introl eq_refl)Read Get).
Qed.

Local Lemma YfFA {F} root(start s t:state 64 F)key addr a:
code s=Yi ->YczC root start a ->
reached root start(YciU key addr)s ->
evaluate(YciU key addr,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Summary At Run.
destruct(YcW s t None(strlit "modify_state_commit")[Var Local addr;Var Local key]Run)
as(body & ls & rt & value & out & Enter & Body & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code commit_decl Lookup)as ->.
assert(Visit:reached root start(Yh guestFn_modify_state_commit)
(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter)). }
change(memory(Yl t)a=memory s a);rewrite Frame.
exact(Summary _ _ out value(or_intror eq_refl)Visit Body).
Qed.

Local Lemma YbOB {F} root(start s t:state 64 F)p q ret:
no_return p=true ->reached root start(Seq p q)s ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(panSem.Return ret),t) /\
reached root start p s /\reached root start q mid.
Proof.
intros No At Run.
destruct(Ydl _ _ _ _ _
(fun s t value E=>no_return_sound(p,s)No _ _ E value eq_refl)Run)as(mid & First & Rest).
exists mid;split;[exact First|split;[exact Rest|split]].
- exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)).
Qed.

Local Lemma YhF0 {F}(s t:state 64 F):
evaluate(YdmB,s)=(None,t) ->memory t=memory s.
Proof.
unfold YdmB;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body].
- repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
- intros[= <-];reflexivity.
Qed.

Local Lemma Ykzt input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start root scope ->
YczC root scope a ->scratchStart<=w2n a ->
reached root scope YeXN s ->
evaluate(YeXN,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run.
pose proof(YN QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(Ygkf root scope s t _ _ _ ret a
(YN root scope ScopeCode _ _ At)Summary At Run)as(en & final & En & Tail & Before & Exit).
destruct(YbOB _ _ _ _(Y7w(strlit "r"))_ ret eq_refl En Tail)
as(mid & Copy & Next & AtCopy & AtNext).
destruct(YdAD input ctxt initial k(strlit "r")en mid a D(Yn _ _ _ _ _ _ Root AtCopy)
(YN root scope ScopeCode _ _ AtCopy)Above Copy)as(base & Bound & Fit & Copied).
destruct(YbOB _ _ _ _ YgOR _ ret eq_refl AtNext Next)
as(sum & Add & StoreTail & AtAdd & AtStore).
pose proof(YN root scope ScopeCode _ _ AtAdd)as Cm.
destruct(YcW mid sum(Some(strlit "nb"))(strlit "u256_add")(Ycf3(strlit "r"))Add)
as(body & ls & rt & value & out & (vs & Args & Lookup & Clock) & Pure & Frame & Bind).
rewrite Cm in Lookup.
pose proof(@YsA _ 8(strlit "u256_add")eq_refl vs body ls rt
Lookup(set_locals ls(dec_clock mid))out _ Cm Pure)as Same.
assert(SumMemory:memory sum=memory mid).
{ change(memory(Yl sum)=memory mid);rewrite Frame;exact(f_equal fst Same). }
assert(Ptr:Ya sum(strlit "r")base).
{ unfold Ya in *;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Bound. }
destruct(YbCk mid sum(strlit "nb")(strlit "u256_add")(Ycf3(strlit "r"))
_ _ _ ltac:(rewrite Cm;exact add_decl)Add)as(word & Value & Shape).
destruct(YbOB _ _ _ _(YaqB(strlit "r"))_ ret eq_refl AtStore StoreTail)
as(updated & Write & CommitTail & _ & CommitAt).
pose proof(YbAH sum updated(strlit "r")base word a
Ptr Value Shape Fit Above Write)as Record.
destruct(YbOB _ _ _ _(YciU(strlit "r")(strlit "recipient"))_ ret eq_refl CommitAt CommitTail)
as(committed & Commit & Return & Reached & _).
pose proof(YfFA root scope updated committed(strlit "r")(strlit "recipient")a
(YN root scope ScopeCode _ _ Reached)Summary Reached Commit)as Cmtd.
change(evaluate(panLang.Return(Const(n2w 0)),committed)=(Some(panSem.Return ret),final))in Return.
apply YoG in Return;subst final.
rewrite Exit;change(memory committed a=memory s a).
rewrite Cmtd,Record,SumMemory,Copied,Before;reflexivity.
Qed.

Theorem YkQ2 input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start root scope ->
YczC root scope a ->scratchStart<=w2n a ->
reached root scope YbuN s ->
evaluate(YbuN,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run;rewrite move_ether_shape in At,Run.
pose proof(YN QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(Ygkf root scope s t _ _ _ ret a
(YN root scope ScopeCode _ _ At)Summary At Run)as(en & final & En & Tail & Before & Exit).
destruct(YeE _ _ _ _ _ _ _ _ _ _ En Tail)
as(vs & body & ls & rt & flag & out & last & A & L & _ & Pure & AtTest & TestTail & Last & _).
pose proof(YN root scope ScopeCode _ _ En)as Ce.
rewrite Ce in L.
pose proof(@YsA _ 8(strlit "u256_lt")eq_refl vs body ls rt
L(set_locals ls(dec_clock en))out _ Ce Pure)as TestMem.
lazymatch type of TestTail with evaluate(_,?state)=_=>set(tested:=state)in * end.
destruct(YbOB _ _ _ _ YdmB _ ret eq_refl AtTest TestTail)
as(passed & Test & Continue & _ & Passed).
destruct(YbOB _ _ _ _(Y7w(strlit "s"))_ ret eq_refl Passed Continue)
as(copied & Copy & Sub & AtCopy & AtSub).
destruct(YdAD input ctxt initial k(strlit "s")passed copied a D(Yn _ _ _ _ _ _ Root AtCopy)
(YN root scope ScopeCode _ _ AtCopy)Above Copy)as(base & Bound & Fit & CopyMem).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtSub Sub)
as(vs1 & b1 & ls1 & rt1 & word & result & post & A1 & L1 & _ & Pure1 & AtStore & StoreTail & End & _).
pose proof(YQ1(strlit "nb")YgM(strlit "u256_sub") (Ycf3(strlit "s"))_ copied last ret vs1 b1 ls1 rt1 word result Sub A1 L1 Pure1)as Shape.
pose proof(YN root scope ScopeCode _ _ AtSub)as Cs.
rewrite Cs in L1.
pose proof(@YsA _ 8(strlit "u256_sub")eq_refl vs1 b1 ls1 rt1
L1(set_locals ls1(dec_clock copied))result _ Cs Pure1)as SubMem.
lazymatch type of StoreTail with evaluate(_,?state)=_=>set(bound:=state)in * end.
assert(Ptr:Ya bound(strlit "s")base).
{ unfold bound,Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Value:FLOOKUP(locals bound)(strlit "nb")=Some word).
{ unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbOB _ _ _ _(YaqB(strlit "s"))_ ret eq_refl AtStore StoreTail)
as(updated & Write & CommitTail & _ & CommitAt).
pose proof(YbAH bound updated(strlit "s")base word a
Ptr Value Shape Fit Above Write)as StoreMem.
destruct(YbOB _ _ _ _(YciU(strlit "s")(strlit "sender"))_ ret eq_refl CommitAt CommitTail)
as(committed & Commit & Recip & Reached & R).
pose proof(YfFA root scope updated committed(strlit "s")(strlit "sender")a
(YN root scope ScopeCode _ _ Reached)Summary Reached Commit)as CommitMem.
rewrite Exit;change(memory(Yl final)a=memory s a);rewrite Last.
change(memory(Yl last)a=memory s a);rewrite End.
change(memory post a=memory s a).
rewrite(Ykzt input ctxt initial k root scope committed post ret a D Code Root Summary Above R Recip),
CommitMem,StoreMem.
change(memory result a=memory s a).
pose proof(f_equal fst SubMem)as SubSame.
change(memory result=memory copied)in SubSame.
rewrite SubSame,CopyMem,(YhF0 _ _ Test).
pose proof(f_equal fst TestMem)as TestSame.
change(memory out=memory en)in TestSame.
change(memory out a=memory s a);rewrite TestSame;exact Before.
Qed.




Import QeV QaV Qaa.

Local Example move_ether_quiet:Yeu(strlit "move_ether")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YjdT input ctxt initial k site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->
reached QG.entry_call start site caller ->
YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
(reached QG.entry_call start YbuN(set_locals ls(dec_clock caller)) ->
YczC YbuN(set_locals ls(dec_clock caller))a) ->
scratchStart<=w2n a ->
forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->
Yaf outcome ->memory t a=memory caller a.
Proof.
intros D start Code Visit Called Entry Summary Above outcome t Run Flow.
pose proof(YN _ _ Code _ _ Visit)as CallerCode.
destruct outcome as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso.
pose proof(Yrw caller(strlit "move_ether")args body ls rt CallerCode Entry move_ether_quiet)as Quiet.
exact(Yjh(body,set_locals ls(dec_clock caller))CallerCode Quiet _ _ Run payload eq_refl). }
pose proof Entry as(vs & Args & Lookup & Tick).
pose proof(Yai caller _ _ _ _ _ _ _ _ CallerCode move_decl Lookup)as ->.
assert(Edge:child_run site caller YbuN(set_locals ls(dec_clock caller))).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit Edge)as Actual.
exact(YkQ2 input ctxt initial k YbuN
(set_locals ls(dec_clock caller))(set_locals ls(dec_clock caller))t ret a
D Code Actual(Summary Actual)Above(reached_root _ _)Run).
Qed.
End QacF.

Module QkG.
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

Definition YcD6(p:prog 64):bool:=
match p with Call _ f _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Definition YcD4:=
let fs:=call_closure 5000[](Qdc.callees prologue)in fun f=>existsb(fun g=>bool_decide(g=f))fs.
Local Definition YcD7 f:=
prologue_reads f ||bool_decide(f=strlit "move_ether").

Local Example transfer_prefix_checked:
forallb(YaE YcD6 YcD4)(functions guestAst)=true /\
reached_prefix_check YcD6 YcD4
(arithmetic_read_only prologue_reads)YcD7 prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YgHo {F}(start en:state 64 F)a:Prop:=
forall site s args body ls rt,
reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
reached QG.entry_call start(Yh guestFn_move_ether)(set_locals ls(dec_clock s)) ->
YczC(Yh guestFn_move_ether)(set_locals ls(dec_clock s))a.

Import Qdu.
Definition Yw2 {F}(en:state 64 F)a:=forall site caller args body ls rt,
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->forall outcome t,
evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->Yaf outcome ->memory t a=memory caller a.

Lemma YlB5 input ctxt initial k en a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start prologue en ->scratchStart<=w2n a ->
YgHo start en a ->Yw2 en a.
Proof.
intros D start Pro High Sites p s args b ls sh At Here Enter.
exact(YjdT input ctxt initial k p s args b ls sh a D
(evaluate_decls_functions _ guestAst initial D)(Yn _ _ _ _ _ _ Pro At)Here Enter
(Sites p s args b ls sh At Here Enter)High).
Qed.

Theorem YlB0 input ctxt initial k en s site a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->
Yw2 en a ->scratchStart<=w2n a ->
reached prologue en site s ->YcD6 site=true ->
memory s a=memory en a.
Proof.
intros D start Root Transfer Above Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YN _ _ C0 _ _ Root)as C.
pose proof(transfer_prefix_checked)as(Closed & Prefix).
refine(reached_prefix_sound YcD6 YcD4
(arithmetic_read_only prologue_reads)YcD7 prologue en
(Yl7 a(memory en a))(Yws a(memory en a))_ _ Closed prologue Prefix
en site s C(reached_root _ _)eq_refl Visit Here).
- intros p Pure u outcome t At Prior Run Flow.
apply(Yws _ _ u t);[|exact Prior].
exact(Ydf prologue_reads Yaos p Pure u t outcome
(YN _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold YcD7 in Summary;apply orb_true_iff in Summary as[Pure|Move].
+ pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(YN _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(Yws _ _ u t);[|exact Prior].
exact(Yaos f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+ apply bool_decide_spec in Move;subst f;unfold Yl7 in *.
rewrite(Transfer p u args body ls rt At Called Enter outcome t Run Flow).
exact Prior.
Qed.







Theorem YlB1 input ctxt initial k en site s ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->YG ev ->YgE en ev a ->
(forall cell,w2n a<w2n cell ->Yw2 en cell) ->
scratchStart<=w2n a ->reached prologue en site s ->YcD6 site=true ->
YgE s ev a.
Proof.
intros D start Root Record Logs Transfer Above Visit Here.
apply(YtZ en s ev a Record Logs).
intros cell Later;assert(High:scratchStart<=w2n cell)by lia.
exact(YlB0 input ctxt initial k en s site cell D Root
(Transfer cell Later)High Visit Here).
Qed.
End QkG.

Module Qch5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qax QaU Qch Qbk Qdc QkG QdW Qaf Qao QJ QN Qam.

Open Scope N_scope.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition emitting f:=bool_decide(f=emit_name).

Local Definition emit_mark(p:prog 64):bool:=
match p with
| DecCall k One f[Var Local amount] (Seq(If _(panLang.Return _)Skip)
(DecCall log One alloc[Const bytes]_)) =>
bool_decide(k=strlit "z")&&bool_decide(f=strlit "u256_is_zero")&&
bool_decide(amount=strlit "amount")&&bool_decide(log=strlit "log")&&
bool_decide(alloc=strlit "alloc")&&bool_decide(bytes=n2w 40)
| _=>false
end.

Local Definition append_mark(p:prog 64):bool:=
match p with
| Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
| _=>false
end.

Local Definition Yfsi(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>emitting f|_=>false end.

Local Definition YkiF:=
Eval vm_compute in call_closure 5000[](Qdc.callees prologue).
Local Definition Yc2J f:=existsb(fun n=>bool_decide(n=f))YkiF.

Local Example append_needs_emit:
forallb(cut_entry emit_mark append_mark Yc2J)(functions guestAst)=true /\
Ye0 emit_mark append_mark Yc2J prologue=true /\
YeS emit_mark prologue=[emit_body].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example append_emit_incoming:
forallb(YqF emit_mark emitting)(functions guestAst)=true /\
forallb(YaE(YhI emit_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI emit_mark(fun _=>false))(fun _=>true)prologue=true /\
emit_mark prologue=false /\
forallb(YaE Yfsi Yc2J)(functions guestAst)=true /\
excludes_site Yfsi Yc2J prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi guestAst.

Theorem YeTJ {F}(en s:state 64 F)site xs:
code en=Yi ->reached prologue en site s ->YJ site(strlit "log_append")xs ->
exists p caller args ls rt,
reached prologue en p caller /\YcD6 p=true /\
YJ p emit_name args /\QJ.entry_call caller emit_name args emit_body ls rt /\
reached emit_body(set_locals ls(dec_clock caller))site s.
Proof.
intros Code Visit Called.
assert(Target:append_mark site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct append_needs_emit as(Closed & Start & Sites).
assert(Past:Ye0 emit_mark append_mark Yc2J site=false).
{ destruct site;cbn[append_mark Ye0]in *;try discriminate Target;
rewrite Target;cbn[negb andb];try reflexivity.
rewrite orb_false_r;apply bool_decide_spec in Target;subst m0.
unfold emit_mark;
repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x;try reflexivity end;rewrite ?Bool.andb_false_r;reflexivity. }
destruct(Yft _ _ _ Closed _ _ _ _ Code Start Past Visit)as(q & inner & Mark & Prefix & Suffix).
pose proof(Yc9 _ _ _ _ _ Code Prefix Mark)as Member.
rewrite Sites in Member;destruct Member as[<-|[]].
destruct append_emit_incoming as(Decl & Parents & Root & Off & NoBound & Clean).
destruct(Ygb emit_mark(fun _=>false)emitting Decl Parents prologue en inner _
Code Root Off Prefix Mark)
as(p & caller & Path & _ & [No|(f & args & ls & rt & Name & Here & Entry & ->)]);
[discriminate No|].
apply bool_decide_spec in Name;subst f.
exists p,caller,args,ls,rt;split;[exact Path|split;[|auto]].
pose proof(YaT _ _ NoBound prologue en p caller Code Clean Path)as Ordinary.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];
[reflexivity|discriminate Ordinary].
Qed.

Definition YauG(p:prog 64):bool:=
match p with Seq head tail=>append_mark head&&negb(append_mark tail)|_=>false end.

Local Example append_parent_checked:
forallb(YqF append_mark(fun _=>false))(functions guestAst)=true /\
forallb(YaE(YhI append_mark YauG)(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI append_mark YauG)(fun _=>true)emit_body=true /\
append_mark emit_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YeV0 {F}(en s:state 64 F)site xs:
code en=Yi ->reached emit_body en site s ->YJ site(strlit "log_append")xs ->
exists p,reached emit_body en p s /\YauG p=true.
Proof.
intros Code Visit Called.
assert(Mark:append_mark site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct append_parent_checked as(Decl & Parents & Root & Off).
destruct(Ygb append_mark YauG(fun _=>false)Decl Parents
emit_body en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YauG]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YauG;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
End Qch5.

Module Qacl.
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
Import QbL QfI QT QU Qax QaJ QaF Qbi QbK Qat Qch5 Qaf Qao QJ Qac Qaa QN QLN QG Qae.

Open Scope N_scope.

Local Definition YJJ:=Yh guestFn_emit_transfer_log.
Definition YaU3:=
match YJJ with
| DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ suffix)))=>suffix
| _=>Skip
end.
Local Definition YcO8:prog 64:=Store(increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address")).
Local Definition Ydth:prog 64:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq YcO8 YaU3).
Local Definition YcPa:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip.
Local Example emitter_prefix_shape:
YJJ=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq YcPa Ydth).
Proof. reflexivity. Qed.

Local Definition YecH f:=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "u256_is_zero")
||bool_decide(f=strlit "trap_with").
Local Example before_payload_closed:
forallb(YaE YauG YecH)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque YJJ YaU3 evaluate.

Local Lemma YfSN {F} key sh f args tail(en s:state 64 F)q:
code en=Yi ->YecH f=true ->
YauG(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en q s ->YauG q=true ->
exists b ls rt value done_,
QJ.entry_call en f args b ls rt /\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return value),done_) /\
child_run(DecCall key sh f args tail)en tail(set_var key value(set_locals(locals en)done_)) /\
reached tail(set_var key value(set_locals(locals en)done_))q s.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ before_payload_closed _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaT _ _ before_payload_closed body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No;congruence.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Step|exact Rest]]].
Qed.

Local Lemma YfSP {F} first tail(en s:state 64 F)q:
code en=Yi ->YauG(Seq first tail)=false ->
excludes_site YauG YecH first=true ->
reached(Seq first tail)en q s ->YauG q=true ->
exists mid,evaluate(first,en)=(None,mid) /\reached tail mid q s.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaT _ _ before_payload_closed _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma YizR {F}(s t:state 64 F):
evaluate(YcPa,s)=(None,t) ->t=s.
Proof.
intro Run;unfold YcPa in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;
try(destruct(_<=?_)in Run);congruence.
Qed.

Theorem YeV1 input ctxt initial k en q s a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start YJJ en ->
scratchStart<=w2n a ->reached YJJ en q s ->YauG q=true ->
exists entry log,
reached QG.entry_call start YaU3 entry /\
reached YaU3 entry q s /\
Ya entry(strlit "log")log /\w2n log+40<=scratchStart /\
memory entry a=memory en a.
Proof.
intros D start Code Visit High Within Mark.
pose proof(YN _ _ Code _ _ Visit)as Ce.
rewrite emitter_prefix_shape in Visit,Within.
destruct(YfSN(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq YcPa Ydth)en s q Ce eq_refl eq_refl Within Mark)
as(b & ls & rt & value & tested & TestEntry & Test & Step & Rest).
pose proof TestEntry as(vs & Args & Lookup & Tick);rewrite Ce in Lookup.
pose proof(@YsA _ 2(strlit "u256_is_zero")eq_refl vs b ls rt
Lookup(set_locals ls(dec_clock en))tested _ Ce Test)as Pure.
assert(TestMem:memory tested=memory en)by exact(f_equal fst Pure).
lazymatch type of Rest with reached _ ?st _ _=>set(guard_entry:=st)in * end.
assert(Cguard:code guard_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)Ce).
destruct(YfSP YcPa Ydth guard_entry s q Cguard eq_refl eq_refl Rest Mark)
as(mid & Guard & Reserve).
assert(AtReserve:reached QG.entry_call start Ydth mid).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit Step)(seq_right_run _ _ _ _ Guard)). }
pose proof(YN _ _ Code _ _ AtReserve)as Cm.
destruct(YaBO input ctxt initial k(strlit "log")One[Const(n2w 40)]
(Seq YcO8 YaU3)mid D AtReserve)as(hp & Ptr & _ & Upper & _).
destruct(YfSN(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq YcO8 YaU3)mid s q Cm eq_refl eq_refl Reserve Mark)
as(body & sl & sh & v & allocated & AllocEntry & Allocation & AllocStep & Body).
pose proof AllocEntry as(values & Operands & L & Clock);injection Operands as <-.
rewrite Cm in L;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(YdK(set_locals sl(dec_clock mid))allocated(n2w 40)v Cm Narg Allocation)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yaa hp(n2w 40)))in Room.
change(w2n(Yaa hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with reached _ ?st _ _=>set(first_store:=st)in * end.
assert(Cstore:code first_store=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm).
destruct(YfSP YcO8 YaU3 first_store s q Cstore eq_refl eq_refl Body Mark)
as(entry & StoreRun & Suffix).
pose proof(reached_child _ _ _ _ _ _ AtReserve AllocStep)as AtStore.
assert(AtWord:reached QG.entry_call start YcO8 first_store)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:Yhq first_store(strlit "vm_system_address")).
{ apply(Yqg _ _ _ _ _ AtWord).
change(Yhq initial(strlit "vm_system_address")).
refine(YZA _ guestAst _ initial false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address & Address).
assert(Destination:Ya first_store(strlit "log")hp).
{ unfold first_store,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbE first_store entry(increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address"))(hp+n2w 0)%w address
(Ybc first_store _ hp(n2w 0)Destination)Address StoreRun)as(_ & _ & Keep).
assert(Outside:a<>hp)by(intro Eq0;apply(f_equal w2n)in Eq0;lia).
exists entry,hp;split;[exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun))|].
split;[exact Suffix|split;[|split;[lia|]]].
- unfold Ya in *;rewrite(proj1(Ybi _ _ _ _ StoreRun));exact Destination.
- rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory allocated a=memory en a);rewrite Same.
change(memory mid a=memory en a);rewrite(YizR _ _ Guard).
exact(f_equal(fun m=>m a)TestMem).
Qed.

Import Qj7 Qko Qap QkG QdW.

Theorem YlBE input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start prologue en ->
YG ev ->YgE en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->Yw2 en cell) ->
(forall entry log p s cell,
reached QG.entry_call start YaU3 entry ->
Ya entry(strlit "log")log ->w2n log+40<=scratchStart ->
scratchStart<=w2n cell ->reached YaU3 entry p s ->
YauG p=true ->memory s cell=memory entry cell) ->
forall site s xs,reached prologue en site s ->YJ site(strlit "log_append")xs ->
YgE s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer Payload site s xs Visit Append.
pose proof(YN _ _ Code _ _ Root)as Ce.
destruct(YeTJ en s site xs Ce Visit Append)
as(p & caller & args & ls & rt & AtCall & MarkCall & Here & Enter & Inside).
pose proof(YlB1 input ctxt initial k en p caller ev a
D Root Record Fresh Transfer Above AtCall MarkCall)as Initial.
apply(YtZ caller s ev a Record Initial).
intros cell Later.
set(entered:=set_locals ls(dec_clock caller))in *.
assert(Centered:code entered=Yi)by exact(YN prologue en Ce _ _ AtCall).
assert(Invoke:child_run p caller YJJ entered).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtCall)Invoke)as Actual.
destruct(YeV0 entered s site xs Centered Inside Append)as(q & Before & Mark).
assert(High:scratchStart<=w2n cell)by lia.
destruct(YeV1 input ctxt initial k entered q s cell
D Code Actual High Before Mark)as(t & log & Start & Path & Log & Fit & Prefix).
rewrite(Payload t log q s cell Start Log Fit High Path Mark),Prefix;reflexivity.
Qed.







Import QaB.

Local Definition Yfgt p:=
YauG p &&negb(Ylj "log_append" p).

Local Example emitter_append_form_checked:
forallb(YaE Yfgt(fun _=>true))(functions guestAst)=true /\
excludes_site Yfgt(fun _=>true)YaU3=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yeqk {F}(en s:state 64 F)p:
code en=Yi ->reached YaU3 en p s ->
YauG p=true ->Ylj "log_append" p=true.
Proof.
intros Code Visit Mark;destruct emitter_append_form_checked as(Closed & Safe).
pose proof(YaT _ _ Closed _ _ _ _ Code Safe Visit)as Form.
unfold Yfgt in Form;rewrite Mark in Form;apply Bool.negb_false_iff;exact Form.
Qed.
End Qacl.

Module Qaai.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qh7 QvK QlG QEh QFa QCg QtL Qzm Qvl QbXk QeV Qdc Qd7 Qag Qac QfI QLN QcA QJ Qao Qaf Qaa QG QN QT Qbw Qax QnV Ql5 Qa3 Qcr Ql1 SiteEm QbU QdP QbK Qat Qe4 Qav QaJ QaF Qeq QU Qae QbL Qcw.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition Ydtd:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))
(panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition YcT9:prog 64:=
Store(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])(Var Global(strlit "vm_system_address")).
Local Definition YNY:=
match emit_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Local Definition YfpG:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq YcT9 YNY).
Local Example emit_lexical_path:
emit_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq Ydtd YfpG).
Proof. reflexivity. Qed.

Local Definition summarized(_:funname):bool:=true.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition ordinary(_:funname):bool:=false.
Local Definition YbYh f args :=
if bool_decide(f=strlit "log_append")then Some[]
else wreq1 f args.
Local Definition emit_calls:=map strlit["alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition YeG1:senv:=[(strlit "log",One)].
Local Definition Yglf:renv:=[(strlit "log",40)].
Local Definition Yeqe:=
let fs:=call_closure 5000[] [emit_name]in fun f=>memb f fs.
Local Definition Yfsj p:=negb(Ya4H p).
Local Definition Yfni(p:prog 64):bool:=
match p with Store dst _=>match Yi5 dst with Some _=>true|_=>false end|_=>false end.

Local Example emit_checked:
chk summarized YbYh no_span ordinary[]YeG1 Yglf[]YNY=true /\
forallb(fun f=>memb f emit_calls)(Qcr.callees YNY)=true /\
forallb(fun p=>negb(Yfni p))(Qcr.subs YNY)=true /\
excludes_site Yfsj Yeqe YNY=true /\
YoO YNY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example emit_handlers_checked:
forallb(YaE Yfsj Yeqe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_quiet:Yeu emit_name=true.
Proof. vm_compute;reflexivity. Qed.

Local Example Yql:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_decl:
FLOOKUP Yi emit_name=
Some([(strlit "sender",One);(strlit "recipient",One);
(strlit "amount",Comb[One;One;One;One])],(emit_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[Yeqe].
Local Opaque Yi emit_body YNY.

Local Lemma Yfps {F}(en:state 64 F)b entry p s:
act summarized YNY en b entry p s ->lreach YNY en p s.
Proof. destruct 1;[assumption|discriminate]. Qed.

Local Lemma Yhju input ctxt initial k scope origin en base a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin YNY en ->
code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s,reached YNY en p s ->Ya4H p=true) /\
(forall p s,lreach YNY en p s ->local_store_frame a p s) /\
(forall p s f actual bd als art,lreach YNY en p s ->
YJ p f actual ->f<>strlit "log_append" ->
QJ.entry_call s f actual bd als art ->
YnE a s bd als).
Proof.
intros Decls Parent Actual Code Base Span Above.
assert(Alloc:forall key sh es tail s,
lreach YNY en(DecCall key sh(strlit "alloc")es tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros key sh es tail s At.
destruct(YaBO input ctxt initial k key sh es tail s Decls
(Yn _ _ _ _ _ _ Parent(Yn _ _ _ _ _ _ Actual(Yac _ _ _ _ At))))
as(hp & Ptr & _ & Upper & _);exists hp;auto. }
destruct emit_checked as(Syntax & Names & NoActive & Handlers & Safe).
assert(Hd:scratchStart<dimword 64)by(pose proof Yql;lia).
assert(Globals:forall p s,lreach YNY en p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Checked:forall p s,lreach YNY en p s ->
exists se env ix,chk summarized YbYh no_span ordinary[]se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(Ydm6 summarized YbYh no_span ordinary[]scratchStart YNY en
Code Hd(N.le_refl _)Alloc Globals YeG1 Yglf[]p s Syntax
ltac:(intros key size ptr[Eq|Bad]Read;[|contradiction];
injection Eq as <- <-;unfold Ya in Base;rewrite Base in Read;
injection Read as <-;exact Span)(okIx_nil en)
ltac:(intros key shape Eq;unfold YeG1 in Eq;cbn[sget]in Eq;
destruct(bool_decide _)eqn:Hit;[|discriminate Eq];apply bool_decide_spec in Hit;
subst key;injection Eq as <-;exists(ValWord base);exact(conj Base eq_refl))
At). }
split.
{ intros p s At.
pose proof(YaT _ _ emit_handlers_checked _ _ _ _ Code Handlers At)as No.
apply Bool.negb_false_iff;exact No. }
split.
- intros p s Lex.
destruct(Checked p s Lex)as(se & env & ix & Valid & Room & Indices & Shapes).
destruct p;try exact Logic.I.
+ intros dst v Address Value.
pose proof(proj1(forallb_forall _ _)NoActive _
(lreach_sub _ _ _ _ Lex))as Off.
apply Bool.negb_true_iff in Off.
assert(No:Yi5 e=None).
{ cbn[Yfni]in Off;destruct(Yi5 e);congruence. }
apply YWe;exact(N.le_trans _ _ _
(Yd0h summarized YbYh no_span ordinary[]scratchStart se env ix e e0
s dst v Hd Valid No Room Indices(Globals _ _ Lex)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(Yee5 summarized YbYh no_span ordinary[]scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ Lex)Address);lia.
- intros p s f actual bd als art Lex Called Apart Enter.
pose proof(YcV YNY en p s Code Lex)as Cs.
pose proof(YqT _ _
(proj1(forallb_forall _ _)Names f(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Called)))as Known.
destruct(Checked p s Lex)as(se & env & ix & Valid & Room & Indices & Shapes).
destruct(Yd4V summarized YbYh no_span ordinary[]scratchStart env ix f actual s Hd
(Ychu summarized YbYh no_span ordinary[]se env ix p f actual Valid Called)
eq_refl Room Indices(Globals _ _ Lex))as(rs & Need & Fits).
cbn[emit_calls map In]in Known;destruct Known as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ intros outcome last Eval _;exact(Yani s last(strlit "alloc")
actual bd als art outcome Cs eq_refl Enter Eval a).
+ apply(YEA s _ actual bd als art a Cs Enter).
exact(Ybo2 s actual bd als art scratchStart rs Cs Enter
Need Fits Yql a Above).
+ apply(YEA s _ actual bd als art a Cs Enter).
exact(Ybo3 s actual bd als art scratchStart rs Cs Enter
Need Fits Yql a Above).
+ apply(YEA s _ actual bd als art a Cs Enter).
exact(YbD4 s(strlit "u256_to_be32")actual bd als art
scratchStart rs ltac:(cbn[YcAo map In];auto)Cs Enter
Need Fits(N.le_refl _)Hd a Above).
+ contradiction Apart;reflexivity.
Qed.

Local Lemma YlBV input ctxt initial k scope origin en t base ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin YNY en ->
code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
YJ p(strlit "log_append")actual ->code s=Yi ->
QJ.entry_call s(strlit "log_append")actual bd als art ->
YnE a s bd als) ->
evaluate(YNY,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Decls Parent Actual Code Base Span Above Log Run.
destruct(Yhju input ctxt initial k scope origin en base a
Decls Parent Actual Code Base Span Above)as(Handlers & Stores & Calls).
refine(YaFb summarized YNY en a Code
(proj2(proj2(proj2(proj2 emit_checked))))Handlers _ _(Some(panSem.Return ret))t Run Logic.I).
- intros b entry p s At;exact(Stores p s(Yfps en b entry p s At)).
- intros b entry p s f actual bd als art At Called Sum Enter.
pose proof(Yfps en b entry p s At)as Lex.
destruct(decide(f=strlit "log_append"))as[->|Apart].
+ exact(Log p s actual bd als art(Yn _ _ _ _ _ _ Actual(Yac _ _ _ _ Lex))
Called(YcV YNY en p s Code Lex)Enter).
+ exact(Calls p s f actual bd als art Lex Called Apart Enter).
Qed.

Local Lemma YfSI {F}(s t:state 64 F)r:
evaluate(Ydtd,s)=(r,t) ->memory t=memory s.
Proof.
unfold Ydtd;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= _ <-];reflexivity].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];
try destruct(_<=?_);intros[= _ <-];reflexivity.
Qed.

Theorem YeAZ input ctxt initial k scope origin site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin site caller ->
YJ site emit_name args ->code caller=Yi ->
QJ.entry_call caller emit_name args body ls rt ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
YJ p(strlit "log_append")actual ->code s=Yi ->
QJ.entry_call s(strlit "log_append")actual bd als art ->
YnE a s bd als) ->
YnE a caller body ls.
Proof.
intros Decls Parent Visit Here Code Entry Above Log r t Run Flow.
destruct(YcG caller t emit_name args body ls rt r
Code emit_quiet Entry Run Flow)as(ret & ->).
pose proof Entry as(vs & Operands & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code,emit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
set(en:=set_locals ls(dec_clock caller)).
set(start:=set_clock k initial)in *.
assert(Actual:reached scope origin emit_body en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller emit_name args _ ls rt Here Entry)). }
rewrite emit_lexical_path in Actual,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Actual Run)
as(values & body & als & art & test & z & finish & Args & Look & _ & Pure & Rest & Tail & LastFrame & _).
change(memory(Yl t)a=memory caller a);rewrite LastFrame.
change(code en=Yi)in Code.
rewrite Code in Look.
pose proof(@YsA _ 2(strlit "u256_is_zero")eq_refl values
body als art Look(set_locals als(dec_clock en))z _ Code Pure)as Arithmetic.
assert(Before:memory z=memory caller)by exact(f_equal fst Arithmetic).
lazymatch type of Tail with evaluate(_,?st)=_=>set(guard_entry:=st)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Ydtd,guard_entry))as[[outcome|]mid]eqn:Guard.
{ injection Tail as _ <-;change(memory mid a=memory caller a).
rewrite(YfSI guard_entry mid _ Guard);exact(f_equal(fun m=>m a)Before). }
assert(AtAlloc:reached scope origin YfpG mid).
{ exact(reached_child _ _ _ _ _ _ Rest(seq_right_run _ _ _ _ Guard)). }
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)
(eq_trans(evaluate_code_invariant _ _ _ _ Pure)Code)). }
change(reached scope origin
(DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)](Seq YcT9 YNY))mid)in AtAlloc.
destruct(YaBO input ctxt initial k(strlit "log")One[Const(n2w 40)]
(Seq YcT9 YNY)mid Decls(Yn _ _ _ _ _ _ Parent AtAlloc))as(hp & Ptr & _ & Upper & _).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtAlloc Tail)
as(xs & b & sl & sh & value & alloc & after & Aa & Ll & _ & Allocation & AtStore & Body & AfterFrame & _).
change(memory(Yl finish)a=memory caller a);rewrite AfterFrame.
injection Aa as <-.
rewrite Cm in Ll.
destruct(YdY _ _ _ _ _ _ _ _ Yet Ll)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(YdK(set_locals sl(dec_clock mid))alloc(n2w 40)value Cm Narg Allocation)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yaa hp(n2w 40)))in Room.
change(w2n(Yaa hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(allocated:=st)in * end.
destruct(Ydl _ _ _ _ _
(fun s t value E=>Qcw.no_return_sound(YcT9,s)eq_refl _ _ E value eq_refl)Body)
as(next & StoreRun & End).
assert(AtWord:reached scope origin YcT9 allocated)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:Yhq allocated(strlit "vm_system_address")).
{ apply(Yqg _ _ _ _ _(Yn _ _ _ _ _ _ Parent AtWord));change(Yhq initial(strlit "vm_system_address")).
refine(YZA _ guestAst _ initial false _ Decls _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address & Address).
assert(Destination:Ya allocated(strlit "log")hp).
{ unfold allocated,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(AtNext:reached scope origin YNY next)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun)).
destruct(YbE allocated next(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])
(Var Global(strlit "vm_system_address")) (hp+n2w 0)%w address
(Ybc allocated _ hp(n2w 0)Destination)Address StoreRun)as(_ & _ & Keep).
assert(Outside:a<>hp).
{ intro Eq0;apply(f_equal w2n)in Eq0;lia. }
assert(DestinationNext:Ya next(strlit "log")hp).
{ unfold Ya in *;rewrite(proj1(Ybi _ _ _ _ StoreRun));exact Destination. }
assert(CodeNext:code next=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm)). }
change(memory after a=memory caller a).
rewrite(YlBV input ctxt initial k scope origin next after hp ret a Decls
Parent AtNext CodeNext DestinationNext ltac:(lia)Above Log End).
rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory alloc a=memory caller a);rewrite Same.
change(memory mid a=memory caller a).
rewrite(YfSI guard_entry mid None Guard).
exact(f_equal(fun m=>m a)Before).
Qed.

Import Qfs Qdqb QaB.

Local Definition append_mark:=Ylj "log_append".
Local Definition Yfqv f:=bool_decide(f=strlit "alloc").
Local Definition YeaN(p:prog 64):bool:=
match p with
|Store _ _=>true
|Call(Some(None,None))f _=>negb(bool_decide(f=strlit "log_append"))
|_=>false end.

Local Definition YeaO:=
let fs:=call_closure 5000[](Qcr.callees YNY)in fun f=>memb f fs.

Local Example emit_append_prefix_checked:
forallb(YaE append_mark YeaO)(functions guestAst)=true /\
checked_spine append_mark YeaO YNY=true /\
lexical_spine_frame_check append_mark YeaN Yfqv YNY=true.
Proof.
Local Transparent YNY.
vm_compute;repeat split;reflexivity.
Qed.

Local Lemma Yeqf input ctxt initial k scope origin en base a p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin YNY en ->
code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->reached YNY en p s ->append_mark p=true ->
memory s a=memory en a.
Proof.
intros D Parent Actual Code Base Span Above At Mark.
destruct emit_append_prefix_checked as(Closed & Path & Checked).
destruct(Yhju input ctxt initial k scope origin en base a
D Parent Actual Code Base Span Above)as(Handlers & Stores & Calls).
pose proof(YSE append_mark YeaO Closed YNY Path en s p Code At Mark)as Steps.
refine(YjsF append_mark YeaN Yfqv
YNY en a _ _ YNY en s p Checked(lr0 _ _)Steps).
- intros atom u t Visit Atomic Run.
destruct atom;cbn[YeaN]in Atomic;try discriminate Atomic.
+ exact(YdSA a(Store e e0)u eq_refl eq_refl(Stores _ _ Visit)
ltac:(intros q v Edge;inversion Edge)ltac:(intros f args bd ls rt Here;contradiction)
None t Run Logic.I).
+ destruct o as[[dst handler]|];try discriminate Atomic.
destruct dst,handler;try discriminate Atomic.
apply Bool.negb_true_iff in Atomic.
refine(YdSA a(Call(Some(None,None))m l)u eq_refl eq_refl
(Stores _ _ Visit)_ _ None t Run Logic.I).
* intros q v Edge;inversion Edge.
* intros f args bd ls rt Here Entry.
exact(Calls _ _ f args bd ls rt Visit Here
ltac:(destruct Here as[-> _];intro Eq;rewrite(proj2(bool_decide_spec _)Eq)in Atomic;discriminate Atomic)
Entry).
- intros key sh f args tail u bd ls rt value mid Visit Alloc Entry Run.
apply bool_decide_spec in Alloc;subst f.
exact(Calls _ _(strlit "alloc")args bd ls rt Visit(conj eq_refl eq_refl)
ltac:(discriminate)Entry _ _ Run Logic.I).
Qed.

Import Qacl QkG Qko QdW Qap Qj7.

Theorem YlBF input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start prologue en ->
YG ev ->YgE en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->Yw2 en cell) ->
forall site s xs,reached prologue en site s ->YJ site(strlit "log_append")xs ->
YgE s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer.
refine(YlBE input ctxt initial k en ev a
D Code Root Record Fresh Above Transfer _).
intros entry log p s cell Visit Log Fits High Path Mark.
pose proof(YN _ _ Code _ _ Visit)as Ce.
pose proof(Yeqk entry s p Ce Path Mark)as Append.
assert(Suffix:YaU3=YNY)by reflexivity.
rewrite Suffix in Visit,Path.
exact(Yeqf input ctxt initial k QG.entry_call start entry log cell p s
D(reached_root _ _)Visit Ce Log Fits High Path Append).
Qed.
End Qaai.

Module Q5U.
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
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qcq1 Qrr QpD QdP QgM QaB Qq9 Qa2 QyN.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma dcall_ret {F} k sh f args p(s t:state 64 F)r:evaluate(DecCall k sh f args p,s)=(r,t) ->(r=None \/exists v0,r=Some(panSem.Return v0)) ->
exists b ls rt v u z,QJ.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(p,set_var k v(set_locals(locals s)u))=(r,z) /\memory t=memory z /\globals t=globals z /\code t=code z /\
(forall x,x<>k ->FLOOKUP(locals t)x=FLOOKUP(locals z)x).
Proof.
intros E Rr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];
try solve[injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
lazymatch type of E with context[evaluate(p,?st)]=>destruct(evaluate(p,st))as[o z]eqn:P in E end;injection E as <- <-.
exists b,ls,rt,v,u,z;repeat split;try assumption;try reflexivity.
intros x Nx;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)k);
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(k=x));congruence.
Qed.
Lemma YcrA {F}(s:state 64 F)k p off:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(Op asm.Add[Var Local k;Const(n2w off)])=Some(ValWord(p+n2w off)%w).
Proof. intro P;cbn[eval extra.OPT_MMAP];rewrite P;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YcWz {F}(s:state 64 F)k p off v c:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(panLang.Load One(Op asm.Add[Var Local k;Const(n2w off)]))=Some v ->Yj s p off=panSem.Word c ->v=ValWord c.
Proof.
intros P E Cell;destruct(YWb _ _ _ _(YcrA s k p off P)E)as(x & -> & M).
change(Yj s p off=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
 
Lemma YdEF {F} k off ve(s t:state 64 F)r(p a:word 64):evaluate(panLang.Store(Op asm.Add[Var Local k;Const(n2w off)])ve,s)=(r,t) ->
FLOOKUP(locals s)k=Some(ValWord p) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->a<>(p+n2w off)%w ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E P Vw Ne;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YcrA s k p off P)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
assert(Mi:misses_words a(p+n2w off)%w(flatten(ValWord w)))by(cbn;split;[exact Ne|exact I]).
exact(YBi _ _ _ _ _ _ Mi M).
Qed.
 
Theorem Ygmz {F}(s t:state 64 F)(lw ew bw nw cw hp a:word 64)ret:code s=Yi ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Hpl Ha Away E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Ne:forall off,off<24 ->a<>(lw+n2w off)%w).
{ intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv & u1 & Env & E3 & ->).
pose proof(YcWz _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv & u2 & Ecv & E4 & ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite Ysw by discriminate;exact Ll).
pose proof(YcWz _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !Ysw by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !Ysw by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite Ysw by discriminate;exact(Yni _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(Yni _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaB in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=Yi /\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew)).
{ destruct(Yano _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);[|repeat split;assumption].
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba & lsa & rta & va & za & z1 & Ena & Eba & Ecn & Mw & Gw & Cw & Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
destruct(YdhE x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hpl)))Eba)as(pp & -> & Fl & Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YpR x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(YdK en za bytes(ValWord pp)(C2:code en=Yi)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza)end.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite Ysw by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(Yni _ _ _).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2 & Emc & Est).
destruct(call_none _ _ _ _ Emc)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Bfit:w2n(ew*nw)%w=w2n ew*w2n nw /\w2n bytes=w2n ew*w2n cw*2).
{ unfold bytes;split;rewrite ?word_mul_n2w_w2n || idtac;unfold word_mul;rewrite ?w2n_n2w;
rewrite ?N.mod_small;try lia;change(w2n(n2w 2:word 64))with 2;rewrite ?w2n_n2w,?N.mod_small;nia. }
assert(Av:YaaK m1[Var Local(strlit "np");panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w 0)]);
Panop Mul[Var Local(strlit "esz");Var Local(strlit "n")]]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval extra.OPT_MMAP]in A1,A3;rewrite Ldm in A1;rewrite(Lm(strlit "esz")),(Lm(strlit "n"))in A3 by discriminate;rewrite Le2,Ln2 in A3;injection A1 as <-;cbn in A3;injection A3 as <-.
destruct Bfit as(B1 & B2);rewrite B1;rewrite B2 in Bd;change scratchStart with 2952790016 in *;rewrite Dw in *.
assert(Mle:w2n ew*w2n nw<=w2n ew*w2n cw)by(apply N.mul_le_mono_l;exact Ncap).
split;[lia|split;[lia|left;lia]]. }
pose proof(YdFV m1 zm _ bm lsm rtm _ a Cm1 Enm Av Ebm)as Mz.
set(m3:=set_locals(locals m1)zm)in Est.
assert(Lm3:forall k,FLOOKUP(locals m3)k=FLOOKUP(locals m1)k)by(intros;reflexivity).
destruct(seq_none _ _ _ _ Est)as(m4 & Es1 & Es2).
destruct(YdEF _ 0 _ _ _ _ lw a Es1 ltac:(rewrite Lm3,Lm by discriminate;exact Ll2)(YaSA _ _ _ ltac:(rewrite Lm3;exact Ldm))(Ne 0 ltac:(lia)))
as(_ & M4 & L4 & G4 & C4).
destruct(YdEF _ 16 _ _ _ _ lw a Es2 ltac:(rewrite L4,Lm3,Lm by discriminate;exact Ll2)
ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite L4,Lm3,(Lm(strlit "cap"))in V by discriminate;rewrite Lc2 in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 16 ltac:(lia)))
as(_ & M5 & L5 & G5 & C5).
split;[rewrite Mw,M5,M4;unfold m3;cbn[memory set_locals];rewrite Mz,Mm1;reflexivity|].
split;[rewrite Cw,C5,C4;unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1|].
repeat split;rewrite Lw by discriminate;rewrite L5,L4,Lm3,Lm by discriminate;assumption. }
destruct Inv as(Mw & Cw & Llw & Lnw & Lew).
destruct(YKd _ _ _ _ _ E6)as[Es|(m4 & Es & Er)];
[destruct(YdEF _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 8 ltac:(lia)))as[[Q|Q]_];discriminate Q|].
destruct(YdEF _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 8 ltac:(lia)))as(_ & M4 & _).
destruct(YaoR _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;exact Mw.
Qed.
Lemma YdHd(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Lemma YhSo(ew cw:word 64):w2n ew*(2*w2n cw)+32<dimword 64 ->w2n(ew*cw*n2w 2)%w=w2n ew*w2n cw*2.
Proof.
intro Fit;assert(P1:w2n ew*w2n cw<dimword 64)by nia.
rewrite YdHd;rewrite(YdHd ew cw P1);[change(w2n(n2w 2:word 64))with 2;reflexivity|change(w2n(n2w 2:word 64))with 2;nia].
Qed.
Lemma Yhw6 {F}(s:state 64 F)e1 e2 v:eval s(Op asm.Add[e1;e2])=Some v ->
exists w1 w2,eval s e1=Some(ValWord w1) /\eval s e2=Some(ValWord w2) /\v=ValWord(w1+w2)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e1)as[[[w1]| |]|];destruct(eval s e2)as[[[w2]| |]|];cbn;intro H;try discriminate H.
injection H as <-;exists w1,w2;repeat split;rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma return_value {F} ex(s t:state 64 F)v:evaluate(panLang.Return ex,s)=(Some(panSem.Return v),t) ->eval s ex=Some v /\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[w|]eqn:W;[|discriminate E].
repeat(match type of E with context[if ?c then _ else _]=>destruct c end);try discriminate E;injection E as <- <-;split;reflexivity.
Qed.
 
Theorem YjAG {F}(s t:state 64 F)(lw ew bw nw cw hp:word 64)ret:code s=Yi ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->
Yex5 t hp /\exists base,ret=ValWord(base+nw*ew)%w /\
((base=bw /\w2n nw<w2n cw) \/(w2n hp<=w2n base /\w2n base+w2n ew*w2n cw*2<=w2n Yy)).
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Al Hl E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Here:forall x:state 64 F,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->Yex5 x hp)
by(intros x Hx;exists hp;repeat split;[exact Hx|exact Al|lia|exact Hl]).
assert(St:forall de ve(x y:state 64 F)r,evaluate(panLang.Store de ve,x)=(r,y) ->globals y=globals x)
by(intros de ve x y r Es;destruct(store_step _ _ _ _ _ Es)as[(_ & ->)|(_ & d0 & v0 & m0 & _ & _ & _ & ->)];reflexivity).
assert(Ne:forall off,off<24 ->forall o2,o2<24 ->off<>o2 ->(lw+n2w off)%w<>(lw+n2w o2)%w).
{ intros off O o2 O2 D Eq;apply(f_equal w2n)in Eq;rewrite!Yq in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv & u1 & Env & E3 & ->).
pose proof(YcWz _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv & u2 & Ecv & E4 & ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite Ysw by discriminate;exact Ll).
pose proof(YcWz _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[globals set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !Ysw by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !Ysw by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite Ysw by discriminate;exact(Yni _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(Yni _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaB in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:Yex5 w hp /\code w=Yi /\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew) /\
exists base,Yj w lw 0=panSem.Word base /\((base=bw /\w2n nw<w2n cw) \/(w2n hp<=w2n base /\w2n base+w2n ew*w2n cw*2<=w2n Yy))).
{ destruct(Yano _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ nw cw Ln2 Lc2)in G2;injection G2 as G2.
2:{ assert(Lt:w2n nw<w2n cw).
{ destruct(nw <+ cw)%w eqn:Q;[exact(proj1(WORD_LO nw cw)Q)|exfalso].
cbn in G2;rewrite Z2 in G2;apply(f_equal w2n)in G2;vm_compute in G2;discriminate G2. }
split;[exact(Here x2 Hp2)|repeat split;try assumption].
exists bw;split;[exact C0|left;split;[reflexivity|exact Lt]]. }
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba & lsa & rta & va & za & z1 & Ena & Eba & Ecn & Mw & Gw & Cw & Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdhE x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hl)))Eba)as(pp & -> & Fl & Bd).
destruct(YpR x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(YdK en za bytes(ValWord pp)(C2:code en=Yi)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & Pq & Room & Upper & _ & Mza & Gza)end.
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hq))in Pq;rewrite Hp2 in Pq;injection Pq as <-.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite Ysw by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(Yni _ _ _).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2 & Emc & Est).
destruct(call_none _ _ _ _ Emc)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Pk:preserves_key(strlit "heap_ptr")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cm1 in Lkm.
pose proof(Ybw(strlit "heap_ptr")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock m1))zm _ Cm1 Ebm)as Kz.
set(m3:=set_locals(locals m1)zm)in Est.
destruct(seq_none _ _ _ _ Est)as(m4 & Es1 & Es2).
assert(Ll3:FLOOKUP(locals m3)(strlit "l")=Some(ValWord lw))by(unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;exact Ll2).
destruct(store_step _ _ _ _ _ Es1)as[(Q & _)|(_ & d1 & v1 & mm1 & D1 & V1 & M1 & ->)];[discriminate Q|].
rewrite(YcrA m3 _ lw 0 Ll3)in D1;injection D1 as <-.
cbn[eval]in V1;unfold m3 in V1;cbn[locals set_locals]in V1;rewrite Ldm in V1;injection V1 as <-.
destruct(store_step _ _ _ _ _ Es2)as[(Q & _)|(_ & d2 & v2 & mm2 & D2 & V2 & M2 & ->)];[discriminate Q|].
rewrite(YcrA(set_memory mm1 m3)_ lw 16 Ll3)in D2;injection D2 as <-.
split.
- exists(Yaa hp bytes);split;[|split;[unfold Yaa;apply aligned_align|split;[pose proof(Room Hl);lia|exact Upper]]].
rewrite Gw;cbn[globals set_memory];unfold m3;cbn[globals set_locals];rewrite Kz;unfold m1;cbn[globals set_var set_locals];
change(FLOOKUP(globals(set_locals(locals x2)za))(strlit "heap_ptr")=Some(ValWord(Yaa hp bytes)));cbn[globals set_locals];
rewrite Gza,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|exfalso;exact(Nq eq_refl)].
- split;[rewrite Cw;cbn[code set_memory];exact Cm1 || (unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1)|].
repeat split;try(rewrite Lw by discriminate;cbn[locals set_memory];unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;assumption).
exists pp;split.
+ unfold Yj;rewrite Mw;cbn[memory set_memory].
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 16)%w(flatten v2)).
{ destruct(store_step _ _ _ _ _ Es2)as[(Q & _)|_];[discriminate Q|].
cbn[eval extra.OPT_MMAP]in V2;unfold m3 in V2;cbn[locals set_locals set_memory]in V2;rewrite(Lm(strlit "cap"))in V2 by discriminate;rewrite Lc2 in V2;cbn in V2;injection V2 as <-.
cbn;split;[apply(Ne 0 ltac:(lia)16 ltac:(lia));discriminate|exact I]. }
rewrite(YBi _ _ _ _ _ _ Mi M2).
exact(YdZ8 _ _ _ _ _ M1).
+ right;split;[exact Fl|].
assert(Bw:w2n bytes=w2n ew*w2n cw*2)by exact(YhSo ew cw Sfit).
change scratchStart with(w2n Yy)in Bd;lia. }
destruct Inv as((h1 & H1 & A1 & L1 & U1) & Cw & Llw & Lnw & Lew & base & Cb & Base).
destruct(YKd _ _ _ _ _ E6)as[Es|(m4 & Es & Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(Q & _)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(_ & d1 & v1 & mm1 & D1 & V1 & M1 & ->)];[discriminate Q|].
rewrite(YcrA w _ lw 8 Llw)in D1;injection D1 as <-.
destruct(return_value _ _ _ _ Er)as(Rv & Gr).
split.
- exists h1;split;[|exact(conj A1(conj L1 U1))].
cbn[globals set_locals];rewrite Gr;cbn[globals set_memory];exact H1.
- exists base;split;[|exact Base].
destruct(Yhw6 _ _ _ _ Rv)as(w1 & w2 & E1 & E2 & ->).
destruct(YWb _ _ _ _(YcrA(set_memory mm1 w)_ lw 0 Llw)E1)as(x & Ex & Mx);injection Ex as <-.
cbn[memory set_memory]in Mx.
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 8)%w(flatten v1)).
{ cbn[eval extra.OPT_MMAP]in V1;rewrite Lnw in V1;cbn in V1;injection V1 as <-.
cbn;split;[apply(Ne 0 ltac:(lia)8 ltac:(lia));discriminate|exact I]. }
rewrite(YBi _ _ _ _ _ _ Mi M1)in Mx.
change(Yj w lw 0=panSem.Word w1)in Mx;rewrite Cb in Mx;injection Mx as <-.
cbn[eval extra.OPT_MMAP locals set_memory]in E2;rewrite Lnw,Lew in E2;cbn in E2;injection E2 as <-.
reflexivity.
Qed.
Import Qv2 QNA Qbeq Q9z QaG Qj8 QaD Qah Qd9 Qaq Qad.
Definition YeG7 f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["lst_push";"alloc";"memcpy";"trap_with"]).


Theorem YjwU {F}(s t:state 64 F)(ew lw bw nw cw lg hp:word 64)ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->Yj s ew 88=panSem.Word lw ->
Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a) ->memory t a=memory s a.
Proof.
intros M Hp Al Lim Le Lg C88 C0 C8 C16 Lfit Ncap Sfit Bfit Run.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in Run;cbn[guestFn_log_append body]in Run.
destruct(dcall_ret _ _ _ _ _ _ _ _ Run(or_intror(ex_intro _ ret eq_refl)))as(bp & lsp & rtp & v & u & z & Enp & Ebp & Ecn & Mt & Gt & Ct & _).
assert(Ar:extra.OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)]);Const(n2w 8)]=Some[ValWord lw;ValWord(n2w 8)]).
{ pose proof Enp as(vs & A & _).
cbn[extra.OPT_MMAP]in A|-*.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)])))as[x|]eqn:X;[|discriminate A].
rewrite(YcWz s _ ew 88 x lw Le X C88);reflexivity. }
assert(Dl:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct(YpR s _ _ bp lsp rtp _ _ _ _(proj1 M)Dl Enp Ar)as(-> & ->).
lazymatch type of Ebp with evaluate(_,?en0)=_=>set(en:=en0)in Ebp end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Lle:FLOOKUP(locals en)(strlit "l")=Some(ValWord lw))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lee:FLOOKUP(locals en)(strlit "esz")=Some(ValWord(n2w 8)))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sf8:w2n(n2w 8:word 64)*(2*w2n cw)+32<dimword 64)by(change(w2n(n2w 8:word 64))with 8;exact Sfit).
assert(Hpe:FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
destruct(YjAG en u lw(n2w 8)bw nw cw hp v Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe Al Lim Ebp)as((stop & Pu & As & Lo & Hi) & base & -> & Base).
set(m:=set_var(strlit "slot")(ValWord(base+nw*n2w 8)%w)(set_locals(locals s)u))in Ecn.
destruct(YKd _ _ _ _ _ Ecn)as[Es|(m4 & Es & Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(Q & _)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(_ & dst & vv & mm & D & V & Mm & ->)];[discriminate Q|].
cbn[eval]in D;unfold m in D;rewrite Yni in D;injection D as <-.
cbn[eval]in V;unfold m in V;rewrite Ysw in V by discriminate;cbn[locals set_locals]in V;rewrite Lg in V;injection V as <-.
destruct(return_value _ _ _ _ Er)as(_ & Gr).
assert(Pt:Yo t stop).
{ unfold Yo;rewrite Gt,Gr;cbn[globals set_memory];unfold m;cbn[globals set_var set_locals];exact Pu. }
exists stop;split;[exact Pt|split;[exact As|split;[lia|]]];intros a Ba Ah Ab.
assert(Mu:memory u a=memory en a)by exact(Ygmz en u lw(n2w 8)bw nw cw hp a _ Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe
ltac:(change(w2n hp<=scratchStart)in Lim;exact Lim)Ba Ah Ebp).
assert(Slot:a<>(base+nw*n2w 8)%w).
{ intro Eq;apply(f_equal w2n)in Eq.
assert(Wm:w2n(nw*n2w 8)%w=w2n nw*8)by(rewrite YdHd;change(w2n(n2w 8:word 64))with 8;[reflexivity|lia]).
destruct Base as[(-> & Lt)|(Lb & Ub)].
- rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia.
- change(w2n Yy)with scratchStart in Ub;change scratchStart with 2952790016 in *.
rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia. }
assert(Mi:misses_words a(base+nw*n2w 8)%w(flatten(ValWord lg)))by(cbn;split;[exact Slot|exact I]).
destruct(YaoR _ _ _ _ Er)as(Mr & _);rewrite Mt,Mr;cbn[memory set_memory].
rewrite(YBi _ _ _ _ _ _ Mi Mm);unfold m;cbn[memory set_var set_locals];rewrite Mu;reflexivity.
Qed.

 
End Q5U.

Module QbSO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q5U Qbb4 QcU Qah QbM Qae Qad QQ QG QN QT QY Qap.
Open Scope N_scope.

Definition YcWV:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Example checked_log_registered_keys:forallb(fun key=>forallb(Qah.entry_ok key YeG7)(functions guestAst) &&
Qah.keeps_key key YeG7(Yh guestFn_log_append))YcWV=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YkDN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(ew lw bw nw cw lg hp:word 64)ret:
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->
Yj s ew 88=panSem.Word lw ->Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
(forall a,watch a ->w2n a+8<=w2n hp) ->
(forall a,YbNU s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a)) ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Reg H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run.
destruct(YjwU s t ew lw bw nw cw lg hp ret M H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Run)
as(stop & P & A & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(YdQ6 s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
M Reg H P A Grow _ Dom Byte _).
+ intros key In;pose proof(proj1(forallb_forall _ _)checked_log_registered_keys key In)as OK.
apply andb_true_iff in OK as(Closed & Check).
exact(Qah.Yao key YeG7 Closed(_,s)(proj1 M)Check _ _ Run).
+ intros a R;destruct(Apart a(or_introl R))as(X & Y);exact(Keep a(YkEi s bs tx msg dir hp owns a R)X Y).
- intros a W;destruct(Apart a(or_intror W))as(X & Y);exact(Keep a(Below a W)X Y).
Qed.
End QbSO.

Module Qb2Y.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QCf QuG QaD7 Qar Qfv QaG Qaq QJ Qaf Qaa Qac Qab QU Qad QaL Qbb4 QcU Qah QbM Qae QQ QG QN QT QY Qap.
Open Scope N_scope.

Definition YlFI:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Example checked_union_registered_keys:forallb(fun key=>forallb(Qah.entry_ok key YaSq)(functions guestAst) &&
Qah.keeps_key key YaSq(Yh guestFn_htab_union_into))YlFI=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YkCU {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(hp:word 64)regions pre dst post src rv:
mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)s ->
Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya s(strlit "src")(Yv src) ->Ya s(strlit "dst")(Yv dst) ->
List.In src(pre++post) ->Yas src=Yas dst ->List.NoDup(map Yv(pre++dst::post)) ->
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yay s hp dst ->YcS s hp regions(pre++dst::post) ->
(forall a,YbNU s bs tx msg dir hp owns a \/watch a ->
exists b len,Ymx regions(pre++post)b len /\YA b len a) ->
evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M R Reg H A Lim S D In Width ND Fit Ready Group Cover Run.
destruct(YeJY initial s t hp regions pre dst post src rv M R S D In Width ND Fit H A Lim Ready Group Run)
as(stop & arrays & P & Al & Grow & _ & _ & _ & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M R)as Ms.
assert(Keep:forall a,YbNU s bs tx msg dir hp owns a \/watch a ->memory t a=memory s a).
{ intros a C;destruct(Cover a C)as(b & len & Seg & Word);exact(Frame b len a Seg Word). }
split.
- refine(YdQ6 s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
Ms Reg H P Al Grow _ Dom Byte(fun a X=>Keep a(or_introl X))).
intros key I;pose proof(proj1(forallb_forall _ _)checked_union_registered_keys key I)as OK.
apply andb_true_iff in OK as(Closed & Check).
exact(Qah.Yao key YaSq Closed(_,s)(proj1 Ms)Check _ _ Run).
- intros a W;exact(Keep a(or_intror W)).
Qed.
End Qb2Y.

Module Q9S.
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
Open Scope N_scope.
Import QPa Qic QcU Q4M Q8U Qac Qab QaW Qbr QU.
Local Abbreviation success:= (Yh guestFn_incorporate_child_on_success).
Definition YdnN f:=bool_decide(f=strlit "log_append") ||bool_decide(f=strlit "htab_union_into").
Definition Yhek f:=bool_decide(f=strlit "incorporate_child_on_error") ||YdnN f.
Local Example success_layout_checked:
Ym9(strlit "incorporate_child_on_success")=success /\
Yeu(strlit "incorporate_child_on_success")=true /\Yme(strlit "incorporate_child_on_success")=true /\
ev_stores_fit(params(strlit "incorporate_child_on_success"))success=true /\
checked_frame_control YaBf Yhek success=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfFo(en:state 64 F)lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->YJ q f args ->YdnN f=true ->
QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->step call fin.
Theorem YkEK(x z:state 64 F)args p ls rt r ev lower:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YD x ev ->YG ev ->QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
let call:=set_locals ls(dec_clock x)in YfFo call lower ->
evaluate(p,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.
Proof.
intros M Owned Room Before Ev Fr Enter en Children Run Flow Time Init.
destruct success_layout_checked as(Name & Quiet & Active & Fits & Checked).
pose proof(YCH x _ args p ls rt(proj1 M)Enter)as Name';rewrite Name in Name';subst p.
destruct(YcG x z _ args success ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Move:forall a b:state 64 F,Yl b=Yl a ->P a ->P b).
{ intros a b E(R & W);split;[exact(YfV a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros addr A;exact(eq_trans(f_equal(fun z=>memory z addr)E)(W addr A)). }
assert(EvAt:forall q u,lreach success en q u ->YD u ev).
{ intros q u At;pose proof(proj1 active_writer_table)as Closed.
pose proof(Yzm _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
exact(eq_trans(proj2(Yam _ _ Closed success en _ _(proj1 M)Keep(Yac _ _ _ _ At)))Ev). }
assert(Carry:forall u v,step u v ->P(Yl u) ->P(Yl v)).
{ intros u v Change At;destruct(Move(Yl u)u eq_refl At)as(R & W).
destruct(Change R)as(Post & Words);apply(Move v(Yl v)eq_refl);exact(conj Post(fun a A=>eq_trans(Words a A)(W a A))). }
apply(Move(Yl z)z eq_refl).
refine(Y0R success en P(proj1 M)YaBf Yhek _ _ success Checked en z _(lr0 _ _)Run Logic.I _).
- intros q u f actual body locals sh At Here Good E t v Body.
pose proof(Yac _ _ _ _ At)as Visit;pose proof(path_mapped success en _ _ M Visit)as Mu.
change(P(Yl(set_locals locals(dec_clock u))) ->P(Yl t)).
apply Carry. apply orb_true_iff in Good as[Error|Other].
+ apply bool_decide_spec in Error;subst f.
refine(Ya9f body(set_locals locals(dec_clock u))t(Some(panSem.Return v))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ Body).
exact(YfYi u t(strlit "incorporate_child_on_error")actual body locals sh _ ev eq_refl Mu(EvAt q u At)Fr E Body Logic.I).
+ refine(Children q u f actual body locals sh t v At Here Other E Body _).
pose proof(YaN _ _ _ _(YbQ _ _ _ _ _ _ _ _ _ Visit Here E))as T;rewrite Run,Body in T;cbn[snd]in T;lia.
- intros q Good u t o At E End;apply Carry.
destruct q;cbn[YaBf]in Good;try discriminate Good.
destruct(Yi5 e)as[k|]eqn:Off in Good;[|discriminate Good].
pose proof(path_mapped success en _ _ M(Yac _ _ _ _ At))as Mu.
refine(Ya9f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ E).
split.
+ intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
+ intros a Low;destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[reflexivity|].
refine(YBi _ _ _ _ _ _ _ Write).
rewrite(YafR u e k ev dst Off(EvAt _ u At)Dst).
apply(Ybe1 ev a(w2n k)(flatten val)Fr).
* rewrite <-LENGTH_length;exact(YdDH success en u(params(strlit "incorporate_child_on_success"))e e0 k val Fits
(QtW.entry_sok x _ args success ls rt(proj1 M)Enter)At Off Val).
* left;destruct Fr;lia.
- apply(Move en(Yl en)eq_refl);exact(conj Init(fun _ _=>eq_refl)).
Qed.
End Merge.
End Q9S.

Module Q9T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbrl QbSO Qb2Y Qbb4 Q9S QcU QaG Qar Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa3 QU Qc5 QY Qap Qae QaL Qad QT.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Section Sites.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhCO(s:state 64 F)hp:=
exists ew lw bw nw cw lg,Ya s(strlit "e")ew /\Ya s(strlit "log")lg /\Yj s ew 88=panSem.Word lw /\
Yj s lw 0=panSem.Word bw /\Yj s lw 8=panSem.Word nw /\Yj s lw 16=panSem.Word cw /\
w2n lw+24<dimword 64 /\w2n nw<=w2n cw /\8*(2*w2n cw)+32<dimword 64 /\w2n bw+8*w2n cw<dimword 64 /\
(forall a,watch a ->w2n a+8<=w2n hp) /\
forall a,YbNU s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a).
Definition Yhml(s:state 64 F):=exists src,Ya s(strlit "src")src /\Yj s src 24=panSem.Word(n2w 0).
Definition YlFE(s:state 64 F)hp:=
exists regions pre dst post src,Ya s(strlit "src")(Yv src) /\Ya s(strlit "dst")(Yv dst) /\
List.In src(pre++post) /\Yas src=Yas dst /\List.NoDup(map Yv(pre++dst::post)) /\
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
Yay s hp dst /\YcS s hp regions(pre++dst::post) /\
forall a,YbNU s bs tx msg dir hp owns a \/watch a ->
exists b len,Ymx regions(pre++post)b len /\YA b len a.
Definition YeiN(en:state 64 F)lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->YJ q f args ->YdnN f=true ->
QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reg call ->forall hp,Yo call hp ->
if bool_decide(f=strlit "log_append")then YhCO call hp else(~Yhml call ->YlFE call hp).
Local Example collection_bodies:Ym9(strlit "log_append")=Yh guestFn_log_append /\
Ym9(strlit "htab_union_into")=Yh guestFn_htab_union_into.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yh6a initial en lower:
mapped initial ->reached QG.entry_call initial success en ->YeiN en lower ->
YfFo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower.
Proof.
intros M R Layout q x f args p ls rt fin rv At Here Good Entry call Run Time Reg.
pose proof(Yac _ _ _ _ At)as Visit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inside.
pose proof(Yn _ _ _ _ _ _ R Visit)as Rx.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(YCH x f args p ls rt(proj1 Mx)Entry)as Body.
destruct(proj1 Reg)as(hp & os & fs & warm & H & A & Lim & _).
pose proof(Layout q x f args p ls rt fin rv At Here Good Entry Run Time Reg hp H)as L.
unfold YdnN in Good;apply orb_true_iff in Good as[Log|Union].
- rewrite Log in L;apply bool_decide_spec in Log;subst f;rewrite(proj1 collection_bodies)in Body;subst p.
destruct L as(ew & lw & bw & nw & cw & lg & E & G & C88 & C0 & C8 & C16 & Fit & Ncap & Sfit & Bfit & Below & Apart).
exact(YkDN call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch
ew lw bw nw cw lg hp rv Mx Reg H A Lim E G C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run).
- apply bool_decide_spec in Union;subst f;cbn in L;rewrite(proj2 collection_bodies)in Body;subst p.
destruct(classic(Yhml call))as[(src & Name & Count)|Nonempty].
+ destruct(YfTk call fin src rv Name Count Run)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|intros;now rewrite Mem].
refine(YdQ6 call bs tx msg fence first dir hp owns fin pl rows n bo arr log buf ws floor packet bytes hp
Mx Reg H _ A(conj(N.le_refl _)Lim)_ Dom Byte _).
* unfold Yo;now rewrite Gl.
* intros;now rewrite Gl.
* intros;now rewrite Mem.
+ specialize(L Nonempty);destruct L as(regions & pre & dst & post & src & S & D & In & Width & ND & Fit & Ready & Group & Cover).
refine(YkCU initial call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch hp
regions pre dst post src rv M _ Reg H A Lim S D In Width ND Fit Ready Group Cover Run).
exact(Yn _ _ _ _ _ _ R Inside).
Qed.
End Sites.
End Q9T.

Module QaxW.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq Qav QQ Qat QaC.

Import QfB QM6 QLD Qad Qae QZ QRS QSA QaL Qmo Qbd.
Import alignment.
Import Parameters.
Definition YFi {F}(s:state 64 F) (ev l hp:word 64) (P:footprint):=
exists data n cap,Yo s hp /\w2n hp<=scratchStart /\YfF s l data n cap /\
0<cap /\n<=cap /\scratchStart<=w2n l /\w2n l+24<=w2n ev /\w2n data+8*cap<=w2n l /\
(forall a,P a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)).


Theorem Yklc {F}(s z t:state 64 F)ev l hp P key e rv value:
mapped s ->w2n ev<=scratchEnd ->YFi s ev l hp P ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
exists stop,YFi t ev l stop P /\w2n hp<=w2n stop /\(aligned 3 hp ->aligned 3 stop) /\
forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound(data & n & cap & Heap & Limit & (B & Len & K) & Pos & Size & Lower & Header & End & Sep)Run.
change scratchStart with(w2n Yy)in Limit,Lower.
assert(Fit:16*cap<dimword 64)by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia).
set(R:=fun a=>P a \/w2n ev<=w2n a).
assert(Protected:YaDO s l R).
{ apply(YaWR s l data hp n cap R M Heap Limit Fit Size B Len K).
- intros Spare a[Old|High] [Eq|Eq];try specialize(Sep a Old);apply(f_equal w2n)in Eq;
first[rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt ev);lia)|rewrite Yq in Eq by(pose proof(w2n_lt ev);lia)];lia.
- intros Full Span a Side[(off & In & Eq)|(Over & Before)].
+ destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);
destruct Side as[Old|High];try specialize(Sep a Old);lia.
+ destruct Side as[Old|High];try specialize(Sep a Old);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(YbiO(YR9 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(YbMN s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
set(stop:=if n<?cap then hp else Yaa hp(n2w(8*cap*2)))in *;injection Value as <-.
intros writer Val Write;destruct(YbE writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n<capacity /\w2n base+8*capacity<=w2n l /\w2n hp<=w2n stop<=w2n Yy).
{ unfold base,capacity,stop in *;destruct(n<?cap)eqn:Test;[apply N.ltb_lt in Test|apply N.ltb_ge in Test];lia. }
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt l);lia);reflexivity).
exists stop;split.
- exists base,(n+1),capacity;split;[unfold Yo;rewrite(proj2(Ybi _ _ _ _ Write));exact Frontier|].
split;[unfold scratchStart;change(w2n stop<=2952790016);change(w2n Yy)with 2952790016 in *;lia|split].
+ destruct New as(B' & N' & K');unfold YfF,Yj in *;split;[|split];rewrite Keep;try assumption;
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt ev);lia);lia.
+ split;[lia|split;[lia|split;[exact Lower|split;[exact Header|split;[lia|]]]]].
intros a Old;specialize(Sep a Old);unfold base,capacity;destruct(n<?cap);lia.
- split;[lia|split;[unfold stop;destruct(n<?cap);[auto|intros;apply aligned_align]|]].
intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End QaxW.

Module Qb9E.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq Qav QQ Qat QaC.
Import QaxW QZ.
Import Parameters.
Import alignment.
Theorem YcHy {F}(s t:state 64 F)ev log l hp rv P:
mapped s ->w2n ev+280<=scratchEnd ->Ya s(strlit "e")ev ->Ya s(strlit "log")log ->
Yj s ev 88=panSem.Word l ->YFi s ev l hp P ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,YFi t ev l stop P /\Yj t ev 88=panSem.Word l /\w2n hp<=w2n stop /\(aligned 3 hp ->aligned 3 stop) /\forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound E Lg List Layout Run;pose proof(proj1 M:code s=Yi)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] = _=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsV s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & End);apply YoG in End;subst last.
assert(Val:eval(set_var(strlit "slot")slot(set_locals(locals s)z))(Var Local(strlit "log"))=Some(ValWord log)).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg. }
destruct(Yklc s z u ev l hp P(strlit "slot")(Var Local(strlit "log"))slot log M ltac:(lia)Layout Call Val Put)as(stop & Next & Span & Align & Keep).
exists stop;split;[exact Next|split;[|exact(conj Span(conj Align Keep))]].
change(Yj u ev 88=panSem.Word l);unfold Yj;rewrite Keep;[exact List|right;rewrite Yq by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qb9E.

Module Qb9F.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QaxW QZ Qap QQ QY QU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbaU QxN QP2 QKd QaL QfB QKb QaE Qm5 Qad Qae.
Definition merge_protected(parent:word 64)(P:footprint):footprint:=fun a=>P a \/a=(parent+n2w 88)%w.
Theorem YiQt {F}(s:state 64 F)parent l hp(P X:footprint):
(forall a,X a ->w2n parent<=w2n a) ->
YG parent ->Yj s parent 88=panSem.Word l ->YFi s parent l hp P ->
Yiy s parent(fun a=>P a \/X a).
Proof.
intros Extra(_ & Roof & _)Slot(data & n & cap & Heap & Limit & Words & Pos & Fit & Floor & Head & End & Sep).
assert(Room:w2n parent+280<dimword 64)by(change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia).
exists l,data,n,cap;split;[exact Slot|split;[exact Words|split;[exact Floor|split;[exact Head|split;[exact Pos|split;[exact Fit|split;[exact End|]]]]]]].
intros a Own Vector;assert(Band:(w2n a+8<=w2n hp /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)) \/w2n parent<=w2n a).
{ destruct Own as[A|High];[left;exact(Sep a A)|right;exact(Extra a High)]. }
destruct Vector as[(i & [<-|[<-|[<-|[]]]] & ->)|(Lo & Hi)];rewrite ?Yq in Band by lia;lia.
Qed.
End Qb9F.

Module Q7a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbrl QbSO Qb2Y Qbb4 Q9S QcU QaG Qar Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa3 QU Qc5 QY Qap Qae QaL Qad QT.
Open Scope N_scope.
Import Qbb4 QaxV QbP Qkr QaE Qm5 Qah Q5U.
Import Qb9F QbaU QP2 QKb QZ Qax Q9T.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yccb).
Local Example YaFT:arena_check YcCY success=true /\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)YcWV=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Definition YdmO(xs:list(exp 64)):=match xs with[Var Local k]=>bool_decide(k=strlit "child")|_=>false end.
Local Definition YeNz(p:prog 64):=match p with
| Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "incorporate_child_on_success") &&negb(YdmO xs)
| _=>false end.
Local Example child_arguments_checked:
forallb(YaE YeNz(fun _=>true))(functions guestAst)=true /\
excludes_site YeNz(fun _=>true)QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YktK {F}(initial x:state 64 F)site args p ls rt:
mapped initial ->reached QG.entry_call initial site x ->YJ site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
reached Yc0 x p(set_locals ls(dec_clock x)).
Proof.
intros M R Here E.
pose proof(YaT _ _(proj1 child_arguments_checked)_ _ _ _(proj1 M)(proj2 child_arguments_checked)R)as Check.
assert(Yes:YdmO args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
cbn[YeNz]in Check;destruct(YdmO args);[reflexivity|discriminate Check|reflexivity|discriminate Check]. }
assert(Args:args=[Var Local(strlit "child")]).
{ destruct args as[|e[|u tl]];try discriminate Yes;destruct e;try discriminate Yes;
destruct v;try discriminate Yes;cbn[YdmO]in Yes;apply bool_decide_spec in Yes;now subst. }
subst args;exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ E)).
Qed.
Section Merge.
Context {F:Type}(s en:state 64 F)(bs tx msg dir hp parent:word 64)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Definition reads a:=YbNU en bs tx msg dir hp owns a \/watch a.
Local Definition fields(a:word 64):=a=(parent+n2w 88)%w \/a=(parent+n2w 216)%w.
Definition YgjW:=(exists l,Yj en parent 88=panSem.Word l /\QaxW.YFi en parent l hp reads) /\Yuh s(fun a=>reads a \/fields a).
Theorem YkDJ t child rv pl rows n bo arr log buf ws floor fence first packet bytes:
mapped s ->reached Yc0 s success en ->
YG parent ->w2n child+280<=w2n parent ->YD s parent ->YD en parent ->Ya en(strlit "child")child ->
Yo s hp ->Yo en hp ->YgjW ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
evaluate(success,en)=(Some(panSem.Return rv),t) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall a,watch a ->memory t a=memory en a) /\Yj t parent 216=Yj en parent 216.
Proof.
intros M R Fr Gap Ev Evc Ch Ps H((l & Field & Storage) & Union)Reg Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Roof.
change(w2n parent+280<=2965299200)in Roof.
assert(Room:w2n parent+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,fields a ->w2n parent<=w2n a).
{ intros a[->| ->];rewrite Yq by lia;lia. }
pose proof(YiQt en parent l hp reads fields High Fr Field Storage)as Own.
pose proof Storage as(data & count & cap & _ & Lim & _ & _ & _ & _ & _ & _ & Sep).
assert(Bound:forall a,reads a ->w2n a+8<=w2n hp)by(intros;apply Sep;assumption).
assert(Away:forall a,reads a \/fields a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a Held;assert(Off:forall i,List.In i[64;72;184;192;96] ->a<>(parent+n2w i)%w).
{ intros i I Eq;destruct Held as[Old|[F1|F2]].
- specialize(Bound a Old);rewrite Eq,Yq in Bound by(cbn in I;lia);cbn in I;lia.
- rewrite F1 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
- rewrite F2 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
split;[intros i I;apply Off;cbn in *;tauto|apply Off;cbn;tauto]. }
pose proof(YdbL s en t parent child hp rv(fun a=>reads a \/fields a)
M R Fr Gap Ev Evc Ch Ps Lim(fun a I=>match I with or_introl A=>or_introl(Bound a A)|or_intror B=>or_intror(High a B)end)
(or_intror(or_introl eq_refl))Away Own Union Run)as Keep.
destruct(proj1 Reg)as(h & os & fs & ws0 & Ptr & A & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Y9X success en t hp _(proj1 YaFT)Me H A Lim Run Logic.I)as(top & End & Al & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact(conj(fun a W=>Keep a(or_introl(or_intror W)))(Keep _(or_intror(or_intror eq_refl))))].
refine(YdQ6 en bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes top
Me Reg H End Al Grow _ Dom Byte(fun a X=>Keep a(or_introl(or_introl X)))).
intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YaFT)key I)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qah.Yao key merge_allow Closed(_,en)(proj1 Me)Check _ _ Run).
Qed.
End Merge.
End Q7a.

Module QbXA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbSO Qb2Y Qbb4 Q9S QcU QaG Qar Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa3 QU Qc5 QY Qap Qae QaL Qad QT.
Open Scope N_scope.
Import lemmas.
Import Q9T QaxW QSA QRS QZ Qmo QfB.
Import Qj7 Qb9E Qaf4 Q7a QP2.
Import QZf.
Lemma YdwW {F}(s:state 64 F)parent cursor:
scratchStart<=w2n cursor ->YgE s parent cursor ->YYH s parent(w2n cursor+1).
Proof.
intros Low(l & data & Start & Span & End & Slot & D & N & C).
exists l,data,0,4;refine(conj Slot(conj(conj D(conj N C))_));repeat split;lia.
Qed.
Lemma Yk4c {F}(s:state 64 F)parent l data count cap hp(P:word 64->Prop):
Yo s hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->
YfF s l data count cap ->0<cap ->count<=cap ->scratchStart<=w2n data ->
w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->YFi s parent l hp P.
Proof.
intros H High Below Vec Pos Size Low Span End.
exists data,count,cap;refine(conj H(conj High(conj Vec(conj Pos(conj Size _))))).
split;[lia|split;[exact End|split;[exact Span|]]];intros a W;specialize(Below a W);split;[exact Below|left;lia].
Qed.
Theorem YhCT {F}(s t:state 64 F)parent l data count cap hp entry rv:
mapped s ->YG parent ->Yo s hp ->w2n hp<=scratchStart ->Yj s parent 88=panSem.Word l ->
YfF s l data count cap ->count<cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->
Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
Yj t data(count*8)=panSem.Word entry /\YYH t parent(w2n data).
Proof.
intros M Fr H Lim Field Vec Fit Low Span End E L Run.
pose proof(proj1(proj2 Fr))as Roof.
assert(Store:YFi s parent l hp(fun _=>False)).
{ exact(Yk4c s parent l data count cap hp _ H Lim(fun _ Abs=>False_rect _ Abs)Vec ltac:(lia)ltac:(lia)Low Span End). }
destruct(YcHy s t parent entry l hp rv _ M Roof E L Field Store Run)as(top & _ & Field' & _).
change scratchEnd with 2965299200 in Roof.
destruct(Ybny s t parent entry l data hp count cap rv M H Lim ltac:(change(w2n Yy)with scratchStart;lia)
ltac:(lia)ltac:(lia)Span ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
E L Field Vec Run)as(Next & Size & Bounds & Cell & _).
assert(Spare:(count<?cap)=true)by(now apply N.ltb_lt).
rewrite Spare in Next,Size,Bounds,Cell;split;[exact Cell|].
exists l,data,(count+1),cap;refine(conj Field'(conj Next _));repeat split;lia.
Qed.
End QbXA.

Module Qb2Z.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Ql7 Qb2 Qb0 QcN QQc Qao Qd9 Qc2 Qa0 Qak QN Qa3 QJ QU QNm.
Open Scope N_scope.
Import extra.
Import QaD3 Qae Qaf QT Qat QdP.

Import Qc2.
Lemma YgxC {F}(s caller:state 64 F)key actual tail site args:
code s=Yi ->lreach(YapY key 32(Seq(YaFW actual)tail))s site caller ->
YJ site(strlit "build_mpt_indexed")args ->~In args(allcalls(strlit "build_mpt_indexed")tail) ->
memory caller=memory s.
Proof.
intros C Path Here Absent.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(YpR s _ _ _ _ _ _ _ _ _ C Yet Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(Yfo _ _ _ _ _ _ Right Here)as Bad;exact(False_rect _(Absent Bad)).
Qed.
Theorem YlBd {F}(s caller:state 64 F)site args:
code s=Yi ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error YZl 0 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1 final_execution_builder_shapes)in Path.
eapply YgxC;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[Eq|[]]];discriminate Eq.
Qed.
Theorem YkyN {F}(s caller:state 64 F)site args:
code s=Yi ->lreach Yc4v s site caller ->YJ site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error YZl 1 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1(proj2 final_execution_builder_shapes))in Path.
eapply YgxC;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[]];discriminate Eq.
Qed.
End Qb2Z.

Module Qb9G.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD3 QbWW Qbeh QbWX QaWG Qb0 QNm QN8 QaL Qad Qaf QN QT QJ Qa3 Qao Qae QU QdP Qd9 QG QcB QQ Qau Qam Qaj Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb2Z Qc2 QbWV.
Theorem YiNw input ctxt s0 k s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->
(Some args=List.nth_error YZl 0 \/Some args=List.nth_error YZl 1) ->
Yo s hp ->w2n hp<=w2n Yy ->
(forall a,cells frame a ->w2n YF<=w2n a /\Y0q start a /\w2n a+8<=w2n hp) ->
(Some args=List.nth_error YZl 1 ->forall u ls,let actual:=[loc "txs";loc "ntx";loc "txroot"]in
lreach tx_root_allocation s(YaFW actual)u ->
QJ.entry_call u(strlit "build_mpt_indexed")actual(Yh guestFn_build_mpt_indexed)ls One ->
YaNN start(set_locals ls(dec_clock u))) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites At Trail Here[First|Second]H Cap Cells Inputs Held.
- rewrite(YlBd s caller site args(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Trail Here First);exact Held.
- pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
pose proof(proj1 final_execution_builder_shapes)as Shape;rewrite Shape in Trail.
destruct(YerN s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args Yc4v hp frame C Trail Here
ltac:(injection Second as ->;cbn;intros[Eq|[]];discriminate Eq)H Cap Held)as(z & Step & Rest & Fz & _).
{ intros u z Visit Out Mark Room Limit Fu Run.
rewrite <-Shape in Visit;pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Call.
apply(Ydup input ctxt s0 k u z(loc "txs")(loc "ntx")(strlit "txroot")hp(Yaa hp(n2w 32))frame D Sites Call).
- intros ls Enter;exact(Inputs Second u ls Visit Enter).
- exact Out.
- exact Mark.
- pose proof(w2n_lt(Yaa hp(n2w 32)));lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact Fu.
- exact Run. }
rewrite(YkyN z caller site args(YcV _ _ _ _ C Step)Rest Here Second);exact Fz.
Qed.
End Qb9G.

Module QbJH.
Import Qa3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QOM Qei Qfo QaM QJ QN Qaf Qac QaL Qao Qtr Ql7 Qb2 QaD3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbei Qb0.
Definition Yb6G(f:mlstring):=existsb(fun k=>bool_decide(f=k))(List.map strlit
["process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"compute_state_root"]).
End QbJH.

Module QbJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbFY QaYD Qch Qaf Qao QG Qa3 QJ Qax QN QT QdP.
Open Scope N_scope.
Import Qd9 Qa35 Qgc QeF Qad QcF Qf6 Qae QU.
Import QNm QaD3 Qb0.
Local Transparent Yi.
Local Opaque guestAst.
Import Qa9m QaWG Qbv8 Qbv9 Qam QcB QN8 QaMN QcJ Qaj Qaf.
Import SourceSemantics.
Import panProps.
Import Ql7.
Definition YbRO : list(exp 64) := [Var Local(strlit "txs");Var Local(strlit "ntx");Var Local(strlit "txroot")].
Definition YbPy(args:list(exp 64)) := args=YbRO.
Local Lemma YlAC {F}(start caller:state 64 F)site:
code start=Yi ->reached QG.entry_call start site caller ->
YJ site(strlit "build_mpt_indexed")YbRO ->
exists block,reached QG.entry_call start Yjd block /\lreach Yjd block site caller.
Proof.
intros C Path Here.
destruct(YNI _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(Yfo _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yfo _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YbVq(functions guestAst)name params pc r(strlit "build_mpt_indexed")YbRO DF A)as M.
change(In name(YaBu(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0059.QNm.lists_checked)in M.
destruct ProofBatch0059.QNm.declarations as(B & S);destruct ProofBatch0059.QNm.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=Yjd)by(unfold Yjd;congruence);subst pc;eauto.
Qed.

Theorem YlAV input ctxt s0 k site caller ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Yc8A YbPy start ->
reached QG.entry_call start site caller ->YJ site(strlit "build_mpt_indexed")YbRO ->
QJ.entry_call caller(strlit "build_mpt_indexed")YbRO(Yh guestFn_build_mpt_indexed)ls One ->
YaNN start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values At Here Enter.
pose proof(evaluate_decls_functions _ guestAst s0 D)as C0.
destruct(YlAC start caller site C0 At Here)as(block & En & Path).
destruct(YgaF input ctxt s0 k block site caller YbRO D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & Order & _ & Bound & Left & Right & Fit & Hp).
pose proof(YN _ start C0 _ _ At)as C.
destruct(YerL rows caller site YbRO top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Room:w2n tx+16*n<=w2n mark)by lia.
pose proof(Values block site caller(strlit "txs")(strlit "txroot")tx n mark En Path(or_introl(conj eq_refl eq_refl))
eq_refl Here Tx N Bound Mark Room)as V.
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(ProofBatch0060.QaWG.YgmY(eval caller) (Var Local(strlit "txs"))(Var Local(strlit "ntx"))(Var Local(strlit "txroot"))_ _ _ Tx N Args)as(out & A).
destruct(YpR caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,tx,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y7W;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]].
Qed.
End QbJI.

Module QSe.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD3 QbWW Qbeh QbWX QaWG Qb0 QNm QN8 QaL Qad Qaf QN QT QJ Qa3 Qao Qae QU QdP Qd9 QG QcB QQ Qau Qam Qaj Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb2Z Qc2 QbWV.
Import Qb9G QbJH QbJI Qa9m Qa2V QFT Qct QcI Qd8 QcG Qtr Qei QaM Qbei Ql7 QaS.
Import QbR Qqz QRp QRo QQc QJF QPU QPX Qbv8.
Local Lemma Yir1 input ctxt s0 k block caller site args tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
lreach Yjd block site caller ->YJ site(strlit "build_mpt_indexed")args ->
Ya caller(strlit "txs")tx ->w2n YF<=w2n tx /\Y0q start tx.
Proof.
intros D start Sites Block Path Here Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YgE8 _ _ _ _ block caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
destruct(Yc3K start u M Base Sites(Yn _ _ _ _ _ _ Block At))
as(bo & arr & w & hp & (init & Seen & Heap) & A & _ & _ & _ & _ & Gap & _).
pose proof(YiQ(strlit "txs")Yth u site caller eq_refl To)as Same.
unfold Ya in Tx,A;rewrite Same,A in Tx;injection Tx as <-.
destruct(YdJL start init Yaq M Base eq_refl Seen)as(ptr & H & Low & _).
unfold Yo in Heap;rewrite Heap in H;injection H as <-.
pose proof(YgaY input ctxt s0 k init bo D M Seen Heap)as Keys.
split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Definition Yc0q tx rc mark n := Yayp
(Y5m tx mark n)(Y5m rc mark n).
End QSe.

Module Qa6R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QRD QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe QRp QPU Qct QcI QaS QPw QOi Qfo.
Definition YdQj(f:mlstring):=existsb(fun k=>bool_decide(f=k))
(map strlit["lst_push";"clear_account_preserving_balance";"incorporate_tx_into_block"]).


Definition YeG4(p:prog 64):=match p with
|Store(Var Local x)_=>bool_decide(x=strlit "slot") ||bool_decide(x=strlit "rl")
|Store(Op asm.Add[Var Local x;_])_=>bool_decide(x=strlit "stable_logs") ||bool_decide(x=strlit "stable_lp")
|_=>false end.
Import Qyb.


Local Definition YgkM p:=YeG4 p ||YaPq p.
Local Definition log_calls f:=YdQj f ||bool_decide(f=strlit "lst_new") ||returning_memory_reader 8 f.
Local Example receipt_suffix_checked:checked_frame_control YgkM log_calls YsI=true.
Proof. vm_compute;reflexivity. Qed.
End Qa6R.

Module Qdqc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QRD QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe QRp QPU Qct QcI QaS QPw QOi Qfo.
Import QSo QcR Qch QkH Qdg Qd8 Qc7 Qbd.
Definition Ydie mark parent :=
YAm mark parent Yl2 /\
excludes_site(YhI mark parent) (fun _=>true)YiN=true /\
mark YiN=false.
Example array_tail_stable_origins :
Ydie Ya9W YaRV /\ Ydie YaRV YcbA.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yea5 {F} mark parent(s u:state 64 F)q :
Ydie mark parent -> code s=Yi ->
reached YiN s q u -> mark q=true ->
exists p v,reached YiN s p v /\ child_run p v q u /\ parent p=true.
Proof.
intros((D & P) & Root & Off)C At Mark.
destruct(Ygb mark parent Yl2 D P YiN s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.

Import QwR.
Lemma Yfrk {F} (s u:state 64 F) (low:N) :
mapped s -> YjF(Ykk(low))s ->
reached YiN s Yaev u ->
exists hp data,Ya u(strlit "stable_logs")hp /\ low<=w2n hp /\ w2n hp+24<=w2n data<=w2n Yy /\ Yj u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct array_tail_stable_origins as(First & Second).
destruct(Yea5 _ _ _ _ _ First(proj1 M)At eq_refl)as(q & v & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn[YaRV]in Q;apply andb_true_iff in Q as(L & R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(Yea5 _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YaRV];rewrite R;reflexivity))
as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn[YcbA]in B.
apply andb_true_iff in B as(Names & _);apply andb_true_iff in Names as(K & N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
pose proof H as(vs & _ & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;
assert(Inside:reached YiN s(Yh guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(Yo8 YdzW YiN s _(Yh guestFn_lst_new)low factory_excludes_heap_primitives(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)Floor Inside eq_refl)
as(hp & Heap & Old & Limit).
destruct(Yex7(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))
as(cap & _ & -> & Room & Ptr & _).
exists hp,(Yaa hp(n2w 24));split;[apply YaS|auto].
Qed.


Theorem YliC {F}(rows s:state 64 F)top frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsI s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
YEH YsI s(fun st=>holds frame(memory st))Yaev.
Proof.
intros M H Cap Path Cells u t r At E Good Held.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
destruct(Yfrk rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)
as(hp & data & Ptr & Bound & Room & _).
pose proof(Ybc _ _ _(n2w 8)Ptr)as Addr.
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- unfold Yaev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(Var Local(strlit "nl")));[|injection E as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- apply(Ysh u t _(Var Local(strlit "nl"))_(w2n top)(path_mapped _ _ _ _ M Site)Addr).
+ rewrite Yq by(pose proof(w2n_lt data);lia);lia.
+ exact E.
+ lia.
Qed.
End Qdqc.

Module QcFB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QRD QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe QRp QPU Qct QcI QaS QPw QOi Qfo.
Import QSo QcR Qch QkH Qdg Qd8 Qc7 Qbd.
Import Qdqc QOq QaU Qbk Qkr QbN Qbz QaC QaN.
Local Example stable_read_origin:Ydie YbQG YdYL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Theorem YhD5 {F}(s u:state 64 F)(low:N)q v:
mapped s -> YjF(Ykk(low))s ->
reached YiN s(Dec(strlit "stable_lp")One YaLa q)u ->
eval u YaLa=Some v ->
exists data,v=ValWord data /\low<=w2n data<=w2n Yy.
Proof.
intros M Floor At V.
destruct(Yea5 _ _ _ _ _ stable_read_origin(proj1 M)At eq_refl)as(p & x & Seen & Edge & Q).
destruct p;try discriminate Q;cbn[YdYL]in Q;apply andb_true_iff in Q as(A & B).
apply Ye9Z in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached YiN s Yaev x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(Yfrk s x low M Floor Site)as(hp & data & H & Old & Room & Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybi _ _ _ _ Write));exact H. }
pose proof(Ybc _ _ _(n2w 8)H)as Addr.
assert(Cell:Yj u hp 0=panSem.Word data).
{ unfold Yj in *;rewrite(Ysh x u _(Var Local(strlit "nl"))_(w2n hp+8)
(path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yq by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yq by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(YsV u _ _ _ _ _ Pos Cell V)|lia].
Qed.
Theorem YhD6 {F}(s u:state 64 F) (low:N):
mapped s ->YjF(Ykk(low))s ->
reached YiN s Yaeu u ->
exists dst,eval u(YaIh(strlit "stable_lp"))=Some(ValWord dst) /\low<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & _ & Bad & _ & Ex).
assert(Root:Ye0 YbQG YaRU(fun _=>true)YiN=true)by reflexivity.
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p & x & Read & Seen & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YbwW _ _ Member)as Shape;change(In(YbwW p)[YbQH])in Shape.
assert(Eq:YbwW p=YbQH)by(destruct Shape as[<-|[]];reflexivity).
destruct(Ye9U _ Eq)as(rest & -> & Off).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YaLa=Some ?val |- _=>
destruct(YhD5 s x low _ val M Floor Seen V)as(data & -> & Older & Hi)end.
destruct(Ya5 _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaT _ _ Ex YalP(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YN _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YalP,_)=(None,?z) |- _ =>
destruct(YcU _ _ _ _ Zero)as(v & [= <-] & ->)end.
destruct(Ya5 _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YahV ?st _ _=>assert(Init:YaEq st data)end.
{ exists 0;split;[apply Yav;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YaEq ?st _=>destruct(YeVS st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i & D & I & Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YbgW u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(YaT _ _ Ex tail st Yaeu u
ltac:(eapply Ye5;[|exact E1];exact(YN _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.

Import Qa6R.
Definition Yfhp p:=match p with Store(Var Local _)_=>YeG4 p|_=>false end.
Definition Ye9S p:=YeG4 p &&negb(Yfhp p).
Local Example two_stable_stores:YeS Ye9S YiN=[Yaev;Yaeu].
Proof. vm_compute;reflexivity. Qed.
Theorem YliD {F}(rows s:state 64 F)top frame p:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsI s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->Ye9S p=true ->
YEH YsI s(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u t r At E Good Held.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yc9 _ _ _ _ _(proj1 M)Site Mark)as Member.
rewrite two_stable_stores in Member;destruct Member as[<-|[<-|[]]].
- exact(YliC rows s top frame M H Cap Path Cells u t r At E Good Held).
- destruct(YhD6 rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)as(dst & Addr & Old).
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
+ unfold Yaeu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(panLang.Load One(YaIh(strlit "lp"))));[|injection E as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
+ exact(Ysh u t _ _ dst(w2n top)(path_mapped _ _ _ _ M Site)Addr Old E a ltac:(lia)).
Qed.
End QcFB.

Module QSs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QRD QjZ Qab QRC QbY QlL.
Import QOM Qti QcG Qw8 QPX QSe QRp QPU Qct QcI QaS QPw QOi Qfo.
Import Qa6R Qoa QaM QRI QqT Qei QeF.
Import QcFB QbU Qac.




Definition Yhjf {F}(en:state 64 F)tx rc mark i:=
forall v u,reached Yar en YsE v ->caller_path(YuD(strlit "rc"))YwY u YsE v ->
Yod v tx mark(i+1) ->Yod v rc mark i ->
Yod u tx mark(i+1) /\Yod u rc mark i.
End QSs.

Module QSW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM QcG Qw8 QPX QSe QRp QPU Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk Qoa QqT QRI QRD QaM Qac.
Import QBy Qwl Qg7 Qti.
Inductive descriptor_factory:= log_list | fresh_table | transaction_environment | fresh_message.
Definition Ycla k:=match k with log_list=>strlit "lst_new"|fresh_table=>strlit "htab_new"
|transaction_environment=>strlit "te_new"|fresh_message=>strlit "msg_new" end.
Definition YbdU k:=Yh(match k with log_list=>guestFn_lst_new|fresh_table=>guestFn_htab_new
|transaction_environment=>guestFn_te_new|fresh_message=>guestFn_msg_new end).
Definition Yeoa f:=existsb(fun k=>bool_decide(f=Ycla k))[log_list;fresh_table;transaction_environment;fresh_message].
Local Definition YduM(p:prog 64):=match p with DecCall k One f[Const _]_=>bool_decide(f=strlit "alloc") &&
existsb(fun x=>bool_decide(k=x))(map strlit["l";"t";"te";"m"])|_=>false end.
Local Example factory_floor_check:forallb(YaE YduM Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example factory_entries:forall k,YduM(YbdU k)=true /\
exists ps,FLOOKUP Yi(Ycla k)=Some(ps,(YbdU k,One)).
Proof. destruct k;split;first[reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem YfOG {F}(rows s:state 64 F)root top frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows root s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
YwI root s(fun st=>holds frame(memory st))Yeoa.
Proof.
intros M H Cap Path Cells f vs p ls rt Factory Look u z v At Run Before.
apply existsb_exists in Factory as(k & _ & Eq);apply bool_decide_spec in Eq;subst f.
destruct(factory_entries k)as(Mark & ps & Fn).
assert(Eq:p=YbdU k)by(eapply(Yai rows _ _ _ _ _ _ _ _(proj1 M)Fn);rewrite(proj1 M);exact Look);subst p.
pose proof(Yn _ _ _ _ _ _ Path At)as To.
destruct(Yo8 YduM YiN rows u(YbdU k) (w2n top)factory_floor_check(proj1 M)
ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To Mark)as(hp & Heap & Old & Limit).
pose proof(path_mapped _ _ _ _ M To)as Mu.
apply(holds_local frame(memory u)(memory z));[|exact Before];intros a Own;specialize(Cells a Own).
destruct k;cbn[YbdU]in Run.
- exact(YavT u z hp _ a Mu Heap Limit ltac:(lia)Run).
- exact(Ybfa u z hp _ a Mu Heap Limit ltac:(lia)Run).
- destruct(new_environment_heap_prefix u z v(proj1 Mu)Run)as(ptr & P & _ & Keep).
unfold Yo in P,Heap;rewrite Heap in P;injection P as <-;apply Keep;[change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
- destruct(Ya6y u z v(proj1 Mu)Run)as(ptr & P & _ & Keep).
unfold Yo in P,Heap;rewrite Heap in P;injection P as <-;apply Keep;[change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
Qed.
End QSW.

Module QSt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe QRp QPU Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk Qoa QqT QRI QRD QaM Qac.


Definition YbEG(p:prog 64):=match p with
|Store(Op asm.Add[Var Global k;Const off])(Op _ _)=>bool_decide(k=strlit "bo") && (w2n off<=?80)
|_=>false end.


Definition YlBb f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"create_ether";"get_account";"htab_new";"htab_set";
"increment_nonce";"keccak256";"lst_new";"memcpy";"msg_new";"process_message_call";"recover_sender_with_chain_id";
"set_account_balance";"te_new";"udiv_small5";"validate_transaction"]).
Local Definition middle_calls f:=if YlBb f then true else returning_memory_reader 8 f.


Lemma YdoU p:YbEG p=true ->exists off op xs,
p=Store(Op asm.Add[Var Global(strlit "bo");Const off])(Op op xs) /\w2n off<=80.
Proof.
destruct p;try discriminate;unfold YbEG;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K & N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto 8.
Qed.
Lemma YjHR {F}(en:state 64 F)bo frame p:
code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
(forall a,cells frame a ->w2n bo+88<=w2n a) ->
YbEG p=true ->YEH Yar en(fun st=>holds frame(memory st))p.
Proof.
intros C Bo Cells Mark;destruct(YdoU p Mark)as(off & op & xs & -> & Bound).
intros s t r At E Good Held.
pose proof(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite <-(n2w_w2n off);apply Ydy;rewrite K;exact Bo. }
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity. }
destruct(Yxb s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(YbE _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n off),Yq in Eq by(pose proof(w2n_lt a);lia);lia.
Qed.
End QSt.

Module QVM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QOl QaJb QOq QaU QAG Qch QcR Qa6R QSs Qqq QaV QcFB QSo QbbZ QLD.
Definition Yd0C mark parent:=
YAm mark parent Yl2 /\
excludes_site(YhI mark parent)(fun _=>true)YsI=true /\mark YsI=false.
Lemma Yfb9 {F} mark parent(s u:state 64 F)q:Yd0C mark parent ->code s=Yi ->
reached YsI s q u ->mark q=true ->
exists p v,reached YsI s p v /\child_run p v q u /\parent p=true.
Proof.
intros((D & P) & Root & Off)C At Mark.
destruct(Ygb mark parent Yl2 D P YsI s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.
Example suffix_push_origins:forall stable,
Yd0C(YcwP stable)(YaJC stable) /\
Yd0C(YaJC stable)YcwN /\
map YaMA(YeS(Yi6(YaJC stable))YsI)=
[YaYO stable;YaYO stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YdbS {F}(s:state 64 F)frame:=forall stable tail u l,
reached YsI s(DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)tail)u ->
eval u(Ya7(strlit "bo")(YR8 stable))=Some(ValWord l) ->YaDO u l(cells frame).

Theorem YlqG {F}stable(s u:state 64 F)frame dst:
code s=Yi ->YdbS s frame ->reached YsI s(YadV stable)u ->
eval u(Var Local(YM8 stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(suffix_push_origins stable)as(First & Second & Shapes).
assert(Mark:YcwP stable(YadV stable)=true)by(destruct stable;reflexivity).
destruct(Yfb9 _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn[YaJC]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YaJC stable(Seq(YadV stable)q2)=true)by(cbn[YaJC];rewrite Mark,R;reflexivity).
destruct(Yfb9 _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn[YcwN]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YN _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(Yc9(Yi6(YaJC stable))_ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map YaMA _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:YaMA cmd=YaYO stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct(YaxN stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
Import QAc Qfs QbD Qtm Qbu.
Example suffix_payload_sites:
Yd0C(Ybif receipt_log_pointer)(YaXY receipt_log_pointer) /\
forallb(YaE(YaXY receipt_log_pointer)Yxc)(functions guestAst)=true /\
checked_spine(YaXY receipt_log_pointer)Yxc YsI=true /\
shape_spine(YaXY receipt_log_pointer)(YdLv receipt_log_pointer)(YdLp receipt_log_pointer)false YsI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlEM {F}(s u:state 64 F)a e v:
code s=Yi ->reached YsI s(Store a e)u ->Ybif receipt_log_pointer(Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct suffix_payload_sites as(Origin & Closed & Check & Shape).
destruct(Yfb9 _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(YSE _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(Ye7x _ _ _ _ _ _ _ _(Yflj receipt_log_pointer)Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn[YaXY]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
cbn[Ybif]in Mark.
repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
cbn[YdLv]in Var;destruct(Ye4 raw Sh)as(w & ->);cbn[eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End QVM.

Module QTd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QOl QaJb QOq QaU QAG Qch QcR Qa6R QSs Qqq QaV QcFB QSo QbbZ QLD QbU QcJ.
Definition Ya6P f:=YdQj f && negb(bool_decide(f=strlit "lst_push")).
Local Example actual_push_signatures:map YaMA(collect_sites Ybwz YsI)=
[YaYO false;YaYO true].
Proof. reflexivity. Qed.
Local Example actual_slot_stores:collect_sites Yfhp YsI=[YadV false;YadV true].
Proof. reflexivity. Qed.
Local Lemma YlIv {F}(s:state 64 F)frame stable:
code s=Yi ->YdbS s frame ->
YEH YsI s(fun st=>holds frame(memory st))(YadV stable).
Proof.
intros C Slots u z r At E Good Held.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own.
unfold YadV in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u(Var Local(YM8 stable)))as[[[dst]| | ]|]eqn:A;try solve[injection E as _ <-;reflexivity].
destruct(eval u(YakO stable))as[val|]eqn:V;[|injection E as _ <-;reflexivity].
assert(Scalar:exists w,val=ValWord w).
{ destruct stable;[exact(YlEM s u _ _ val C At eq_refl V)|exact(Yhm _ _ _ V)]. }
destruct Scalar as[w ->].
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection E as _ <-;[|reflexivity].
refine(YBi _ _ _ _ _ _ _ W);split;[exact(YlqG stable s u frame dst C Slots At A a Own)|exact Logic.I].
Qed.
Local Lemma YlqO {F}(s:state 64 F)frame:code s=Yi ->YdbS s frame ->
YlA YsI s(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "lst_push")).
Proof.
intros C Slots site u f args pc ls rt At Here Allowed Enter z rv Run Held;apply bool_decide_spec in Allowed;subst f.
assert(Push:Ybwz site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ At Push)as Member.
pose proof(in_map YaMA _ _ Member)as Sig;rewrite actual_push_signatures in Sig.
assert(Bind:exists stable tail,site=DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YeUy;symmetry;exact E. }
destruct Bind as(stable & tail & ->);destruct Here as(_ & <-).
destruct(YaxN stable u pc ls rt(YcV _ _ _ _ C At)Enter)as(l & Operand & -> & State).
rewrite State in Run;destruct(Slots stable tail u l(Yac _ _ _ _ At)Operand z rv Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YeXI {F}(rows s t:state 64 F)top ret frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsI s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->YdbS s frame ->
YlA YsI s(fun st=>holds frame(memory st))Ya6P ->
holds frame(memory s) ->evaluate(YsI,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M H Cap Path Cells Slots Writers Held Run;pose proof(YN _ _(proj1 M)_ _ Path)as C.
refine(Y0R YsI s(fun st=>holds frame(memory st))C Qa6R.YgkM Qa6R.log_calls _ _
YsI Qa6R.receipt_suffix_checked s t _(lr0 _ _)Run Logic.I Held).
- intros site u f args pc ls rt At Here Allowed Enter;unfold Qa6R.log_calls in Allowed.
apply Bool.orb_true_iff in Allowed as[Both|Reader].
+ apply Bool.orb_true_iff in Both as[W|New].
* destruct(bool_decide(f=strlit "lst_push"))eqn:Push.
-- exact(YlqO s frame C Slots site u f args pc ls rt At Here Push Enter).
-- apply(Writers site u f args pc ls rt At Here);[unfold Ya6P;rewrite W,Push;reflexivity|exact Enter].
* apply bool_decide_spec in New;subst f.
exact(YaTE _ _ _ _ _ _ _ _ _ _ _ C(YfOG rows s _ top frame M H Cap Path Cells)At Here eq_refl Enter).
+ exact(YaTE _ _ _ _ _ _ _ _ _ _ _ C(YaRl _ _ frame 8 C)At Here Reader Enter).
- intros p Check;apply Bool.orb_true_iff in Check as[Log|Prim];[|apply YafX;exact(YbuA _ _ frame p Prim)].
destruct(Yfhp p)eqn:Push.
+ intros u z r At;pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ At Push)as Member;rewrite actual_slot_stores in Member.
destruct Member as[<-|[<-|[]]];eapply YlIv;[exact C|exact Slots|exact(Yac _ _ _ _ At)|exact C|exact Slots|exact(Yac _ _ _ _ At)].
+ apply YafX;apply(YliD rows s top frame p M H Cap Path Cells);unfold Ye9S;rewrite Log,Push;reflexivity.
Qed.
End QTd.

Module QUU.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.
Definition YhmN {F}(s:state 64 F)(top l:word 64):=exists data count cap,
YfF s l data count cap /\count<=cap /\w2n top<=w2n l /\w2n l+24<=w2n Yy /\
w2n top<=w2n data /\w2n data+8*cap<=w2n Yy.
Definition Yfcb {F}(s:state 64 F)top:=forall stable tail u l,
reached YsI s(DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)tail)u ->
eval u(Ya7(strlit "bo")(YR8 stable))=Some(ValWord l) ->YhmN u top l.
Theorem Yfcc {F}(rows s:state 64 F)top frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsI s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->Yfcb s top ->YdbS s frame.
Proof.
intros M H Cap Path Cells Layout stable tail u l Site Operand.
destruct(Layout stable tail u l Site Operand)as(data & n & cap & (Base & Count & Capacity) & Size & Header & HeaderEnd & Data & End).
pose proof(Yn _ _ _ _ _ _ Path Site)as To.
destruct(Yo8 YcwN YiN rows u _(w2n top)push_excludes_heap_writers(proj1 M)
ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To eq_refl)as(hp & Heap & Old & Limit).
change(w2n Yy)with 2952790016 in *.
assert(Fit:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(YaWR u l data hp n cap _(path_mapped _ _ _ _ M To)Heap Limit Fit Size Base Count Capacity _ _).
- intros Spare a Own[->| ->];specialize(Cells _ Own).
+ rewrite Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite word_mul_n2w,Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a Own[(off & In & ->)|(High & _)];specialize(Cells _ Own);[|lia].
destruct In as[<-|[<-|[<-|[]]]];rewrite Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YgOP {F}(en:state 64 F)tx rc mark top i:=forall s,reached Yar en YsI s ->
Yfcb s top /\YlA YsI s
(fun st=>holds(Yc0q tx rc mark(i+1))(memory st))Ya6P.
Theorem YkyY {F}(rows en:state 64 F)tx rc mark top n i:
mapped rows ->Yo rows top ->w2n top<=w2n mark<=w2n Yy ->reached YiN rows Yar en ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->i<n ->
Yhjf en tx rc mark i ->YgOP en tx rc mark top i ->
YeTv en tx rc mark i.
Proof.
intros M H Cap Path Left Right I Middle Effects;split;[exact Middle|].
intros s t ret Visit Run Pair;destruct(Effects s Visit)as(Layout & Writers).
set(frame:=Yc0q tx rc mark(i+1)).
assert(T:=fun a C=>YaQm tx mark(i+1)a C ltac:(lia)).
assert(R:=fun a C=>YaQm rc mark(i+1)a C ltac:(lia)).
assert(Cells:forall a,cells frame a ->w2n a+8<=w2n top)by(intros a[A|A];[destruct(T a A)|destruct(R a A)];lia).
pose proof(Yn _ _ _ _ _ _ Path Visit)as To.
enough(Final:holds frame(memory t))by exact(proj2 Final).
apply(YeXI rows s t top ret frame M H ltac:(lia)To Cells(Yfcc rows s top frame M H ltac:(lia)To Cells Layout)Writers);[|exact Run].
split;[intros a A B;destruct(T a A);destruct(R a B);lia|exact Pair].
Qed.
End QUU.

Module Qblt.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qci QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qf5 QbR Qhv Qb2.
Import Qhl QgG.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4.
Import QdT Qg3 QgY Qhr Qhu Qbc7 Qa6H QagF QbD QFT Qqh QOd Ql7 QJF QZ QaL QaS QA4 Qam Qaf QaM Qak QaZ Qbz Qd5 Qbu Qat Qad.
Import Qbd.
Local Definition way {F}(last:state 64 F):=(caller_path YLb YkD last).
Lemma Yecg {F} k key args q(s last:state 64 F)bo limit fields:
mapped s ->YnG s bo limit fields ->
way last(DecCall key One(YNN k)args q)s ->
exists pc ls rt v z,QJ.entry_call s(YNN k)args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord v)),z) /\
let bound:=set_var key(ValWord v)(set_locals(locals s)z)in
mapped bound /\YnG bound bo limit fields /\way last q bound.
Proof.
intros M Live Path;inversion Path;subst.
match goal with Shape:shape_of ?v=One |- _=>destruct(Ye4 v Shape)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|]].
lazymatch goal with Ent:QJ.entry_call s _ args ?pc ?ls ?rt,E:evaluate(?pc,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
split;[exact(YP _ en fin _ E M)|split;[exact(Yc0p k s fin args pc ls rt rv bo limit fields M Live Ent E)|eassumption]]end.
Qed.
Lemma Yecl {F} q(s last:state 64 F)bo limit fields name off value:
mapped s ->YnG s bo limit fields ->Ya s name value ->off+8<=88 ->
(forall j v,List.In(j,v)fields ->j<>off) ->YLb(Yash name off q)=false ->
way last(Yash name off q)s ->
exists next,mapped next /\YnG next bo limit((off,value)::fields) /\way last q next.
Proof.
intros M Live NameWord Bound Apart Off Path;unfold Yash in Path;inversion Path;subst;try congruence.
lazymatch goal with E:evaluate(Store _ _,_)=(None,?mid) |- _=>
destruct(Ycud s mid bo limit fields off(Var Local name)value Live NameWord ltac:(lia)Apart E)as((B & L & Floor & Kept) & Slot);
exists mid;split;[exact(YP _ s mid None E M)|split;[|assumption]]end.
split;[exact B|split;[exact L|split;[exact Floor|]]];intros j x[Eq|Old];[injection Eq as <- <-;exact(conj Bound Slot)|exact(Kept j x Old)].
Qed.
Lemma YirQ {F}(s z:state 64 F)key args pc ls rt value bytes bo limit fields:
mapped s ->YnG s bo limit fields ->
extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->QJ.entry_call s(strlit "alloc")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),z) ->
let bound:=set_var key(ValWord value)(set_locals(locals s)z)in
YnG bound bo limit fields ->limit<=w2n value /\YnG bound bo(w2n value+w2n bytes)fields.
Proof.
intros M Live A(vs & V & L & _)E bound Kept;rewrite A in V;injection V as <-.
unfold lookup_code in L;rewrite(proj1 M),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>destruct(YdK en z bytes(ValWord value)(proj1 M)eq_refl E)as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
destruct Live as(_ & Base & (h & Old & Low & Cap) & _);change(Yo s value)in H;unfold Yo in H;rewrite H in Old;injection Old as <-.
specialize(Grow Cap);destruct Kept as(B & _ & _ & Fields).
split;[exact Low|split;[exact B|split;[lia|split;[|exact Fields]]]].
exists(Yaa value bytes);split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa value bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Local Lemma Ygjl {F} key args q(s last:state 64 F)bo limit fields off:
mapped s ->YnG s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
YLb(Yash key off q)=false ->
way last(DecCall key One(strlit "lst_new")args(Yash key off q))s ->
exists next,mapped next /\YnG next bo limit fields /\way last q next.
Proof.
intros M L Small Apart Unmarked P.
destruct(Yecg BlockList key args _ s last bo limit fields M L P)as(pc & ls & rt & val & z & _ & _ & Mb & Live & Path).
destruct(Yecl q _ last bo limit fields key off val Mb Live(YaS _ _ _)Small Apart Unmarked Path)as(v & Mv & (B & Bound & Floor & Entries) & Tail).
exists v;split;[exact Mv|split;[|exact Tail]];split;[exact B|split;[exact Bound|split;[exact Floor|]]];intros j x Old;apply Entries;right;exact Old.
Qed.
Local Lemma Yeao {F} key args q(s last:state 64 F)bo limit fields off bytes:
mapped s ->YnG s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->
off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YLb(Yash key off q)=false ->
way last(DecCall key One(strlit "alloc")args(Yash key off q))s ->
exists next value,limit<=w2n value /\mapped next /\YnG next bo(w2n value+w2n bytes)((off,value)::fields) /\way last q next.
Proof.
intros M L Args Small Apart Unmarked P.
destruct(Yecg BlockAllocate key args _ s last bo limit fields M L P)as(pc & ls & rt & val & z & Ent & Run & Mb & Live & Path).
destruct(YirQ s z key args pc ls rt val bytes bo limit fields M L Args Ent Run Live)as(Low & New).
destruct(Yecl q _ last bo _ fields key off val Mb New(YaS _ _ _)Small Apart Unmarked Path)as(v & Mv & Lv & Tail).
exists v,val;auto.
Qed.
Local Lemma YfXK {F}(s t:state 64 F)bo limit fields:
mapped s ->YnG s bo limit fields ->way t Yw4 s ->YnG t bo limit fields.
Proof.
intros M L Path.
change(way t(Seq YcaM(Seq Skip YkD))s)in Path.
inversion Path;subst;try discriminate;match goal with E:evaluate(YcaM,s)=(None,?mid),R:caller_path _ _ _(Seq Skip _)_ |- _=>
rename E into Call;assert(Lm:YnG mid bo limit fields);[clear R Path|inversion R;subst;try discriminate;match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end;match goal with Q:caller_path _ _ _ YkD _ |- _=>rewrite <-(Yhbc _ _ _ _ _ Q eq_refl);exact Lm end]end.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & mid' & _ & Look & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct L as(B & Gap & Floor & Entries);set(fr:=Yb66 limit(memory s)).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YeeM F en mid' bo limit fr rv(fun _ x=>x)M
(conj B(conj Floor(fun a _=>eq_refl)))Run)as(Bf & H & Cells)end.
split;[exact Bf|split;[exact Gap|split;[exact H|]]];intros j x In;destruct(Entries j x In)as(Small & Dom & Slot).
split;[exact Small|split;[change(memaddrs mid' (bo+n2w j)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj in *;change(memory mid' (bo+n2w j)%w=panSem.Word x);rewrite Cells;[exact Slot|].
destruct Floor as(h & _ & Fits & _);rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Local Ltac different_offsets :=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/ _ |- _=>destruct K | K:False |- _=>contradiction | K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem YhHP {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start YkD b ->
exists pub bo tx rc req n,reached QG.entry_call start Yth pub /\
Ya pub(strlit "ntx")n /\Ya b(strlit "ntx")n /\
w2n bo+88<=w2n tx /\w2n tx+w2n(YFE n)<=w2n rc /\w2n rc+w2n(YFE n)<=w2n req /\
YnG b bo(w2n req+128)[(56,req);(32,rc);(24,tx)].
Proof.
intros M B Sites At;destruct array_to_beacon_checked as(Route & Scan).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)At)as(pub & Pub & Trace).
pose proof(path_mapped _ _ _ _ M Pub)as Mp.
pose proof(YxG _ _ _ _ _ pub b Route Scan(proj1 Mp)Trace)as Trail.
destruct(YhG _ M B(YhK _(proj1 M)Sites))as(Prior & Saved).
destruct(Yd17 start pub 0 M B Prior Saved Pub(N.le_0_l _))
as(bo & tx & n & hp & Ntx & Bo & Dom & Slot & Gap & Size & H & Cap & _).
assert(Fields:YnG pub bo(w2n hp)[(24,tx)]).
{ split;[exact Bo|split;[lia|split;[exists hp;split;[exact H|lia]|]]].
intros j x[Eq|[]];injection Eq as <- <-;split;[lia|exact(conj Dom Slot)]. }
assert(Args:extra.OPT_MMAP(eval pub)[YaGj]=Some[ValWord(YFE n)]).
{ cbn[YaGj extra.OPT_MMAP eval Qc2.loc];rewrite Ntx;change(Some[ValWord((n*n2w 16)+(n2w 16+n2w 0))%w]=Some[ValWord(YFE n)]);unfold YFE;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yeao(strlit "rcs")[YaGj]Y0F pub b bo(w2n hp)_ 32(YFE n)
Mp Fields Args ltac:(lia)ltac:(different_offsets)eq_refl Trail)as(v & rc & RcLow & Mv & Fv & Pv).
destruct(Ygjl(strlit "logs")_ Ya2l v b bo _ _ 40 Mv Fv ltac:(lia)ltac:(different_offsets)eq_refl Pv)as(w & Mw & Fw & Pw).
destruct(Yeao(strlit "reqs")req_args YaiC w b bo _ _ 56(n2w 128)
Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z & req & ReqLow & Mz & Fz & Pz).
set(next:=Seq(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4).
destruct(Ygjl(strlit "rls")_ next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y & My & Fy & Py).
assert(Final:YnG b bo(w2n req+128)[(56,req);(32,rc);(24,tx)]).
{ unfold next in Py;inversion Py;subst;try discriminate.
match goal with W:evaluate(Store _ _,_)=(None,?mid) |- _=>
apply(YfXK mid b bo _ _(YP _ y mid None W My));
[apply(YdJG y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W)|assumption]end. }
assert(Name:Ya b(strlit "ntx")n).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "ntx")pub b Route eq_refl(proj1 Mp)Trace);exact Ntx. }
exists pub,bo,tx,rc,req,n;split;[exact Pub|split;[exact Ntx|split;[exact Name|split;[exact Gap|split;[lia|exact(conj ReqLow Final)]]]]].
Qed.
End Qblt.

Module Qa9z.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QlL Qoa.
Import QYt QbyQ QdC QcB.
Import Ql7 QPR QaM Qxb QaZ Qd5 Qbu.
Import Qdb Qo4.
Definition YkjX:=spine_route YmJ YiN.
Example publication_loop_checked:unique_route YkjX YmJ YiN(Seq YeU Ygg).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example publication_after_block_record:
forallb(cut_entry Yid ProofBatch0061.QPR.pending_publication Yvo)(functions guestAst)=true /\
Ye0 Yid ProofBatch0061.QPR.pending_publication Yvo QG.entry_call=true /\
Ye0 Yid ProofBatch0061.QPR.pending_publication Yvo YiN=false /\
forallb(YaE ProofBatch0061.QPR.pending_publication Qct.writer_family)(functions guestAst)=true /\
excludes_site ProofBatch0061.QPR.pending_publication Qct.writer_family YtI=true /\
forallb(YaE ProofBatch0061.QPR.pending_publication YMV)(functions guestAst)=true /\excludes_site ProofBatch0061.QPR.pending_publication YMV YpV=true /\
ProofBatch0061.QPR.pending_publication Yaq=false /\ProofBatch0061.QPR.pending_publication(Seq YpV YrY)=false /\ProofBatch0061.QPR.pending_publication YiN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qad Qae QbH.
Theorem YdFe {F}(start initial:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start(Seq YeU Ygg)initial ->
exists rows bo top,reached QG.entry_call start YiN rows /\reached YiN rows(Seq YeU Ygg)initial /\
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\Yo rows top /\w2n bo+88<=w2n top<=w2n Yy.
Proof.
intros M B Sites I.
destruct(Ye9 _ _ _ _ start initial publication_loop_checked(proj1 M)I)as(rows & R & Path).
destruct(YhG start M B(YhK _(proj1 M)Sites))as[Pr Sv].
destruct(YaTy ProofBatch0061.QPR.pending_publication YiN start rows 0 publication_after_block_record M B Pr Sv R(N.le_0_l _))
as(bo & top & Name & Hp & Range).
exists rows,bo,top;split;[exact R|split;[exact(Yd3 _ _ _ _ _ Path)|exact(conj Name(conj Hp Range))]].
Qed.
End Qa9z.

Module QbXB.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qci QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qf5 QbR Qhv Qb2.
Import Qhl QgG.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4.
Import QdT Qg3 QgY Qhr Qhu Qbc7 Qa6H QagF QbD QFT Qqh QOd Ql7 QJF QZ QaL QaS QA4 Qam Qaf QaM Qak QaZ Qbz Qd5 Qbu Qat Qad.
Import Qbd.
Import Qblt Qa9z QPR QQh QwR QJY QJp QQM.
Import QaJ QaI.
Local Abbreviation way:=Qblt.way.
Local Example published_rows_unique:
forallb(YaE ProofBatch0061.QPR.pending_publication YWg)(functions guestAst)=true /\
YeS(fun p=>negb(separated ProofBatch0061.QPR.pending_publication YWg p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Local Example rows_to_beacon_checked:let route:=spine_route YLb YiN in
unique_route route YLb YiN YkD /\spine_check route YLb YLb YiN=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Local Lemma YhmO {F} key q(s b:state 64 F)bo limit fields off:
mapped s ->YnG s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
YLb(Yash key off q)=false ->
way b(DecCall key One(strlit "lst_new")Ya2s(Yash key off q))s ->
exists next l,limit<=w2n l /\w2n l+24<=w2n(Yaa l(n2w 24)) /\mapped next /\YnG next bo(w2n(Yaa l(n2w 24))+128)((off,l)::fields) /\way b q next.
Proof.
intros M Live Small Apart No Path.
destruct(Yecg BlockList key Ya2s _ s b bo limit fields M Live Path)as(pc & ls & rt & l & z & Ent & Run & Mb & Kept & After).
destruct(YedB s pc ls rt(proj1 M)Ent)as(-> & Eq);rewrite Eq in Run.
destruct Live as(_ & _ & (h & Ptr & Low & Cap) & _).
destruct(YaV0(YbsU s)z h _(proj1 M)Ptr Cap Run)as(esz & n & Width & Count & Stop & Bound & Same & Header & _);injection Same as <-.
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Width;injection Width as <-.
change(Some(ValWord(n2w 16:word 64))=Some(ValWord n))in Count;injection Count as <-.
destruct Kept as(Name & Gap & Old & Slots).
assert(Later:YnG(set_var key(ValWord l)(set_locals(locals s)z))bo(w2n(Yaa l(n2w 24))+128)fields).
{ split;[exact Name|split;[lia|split;[eexists;split;[exact Stop|exact Bound]|exact Slots]]]. }
destruct(Yecl q _ b bo _ fields key off l Mb Later(YaS _ _ _)Small Apart No After)as(next & Mn & Fn & Way).
exists next,l;split;[exact Low|split;[exact(proj1 Header)|auto]].
Qed.
Local Ltac different_offsets :=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/ _ |- _=>destruct K | K:False |- _=>contradiction | K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem YfYQ {F}(start rows b:state 64 F)bo top:
mapped start ->reached QG.entry_call start YiN rows ->Yo rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->
reached QG.entry_call start YkD b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs /\w2n logs+24<=w2n(Yaa logs(n2w 24)) /\w2n(Yaa logs(n2w 24))+128<=w2n rls /\YaG(w2n(Yaa rls(n2w 24))+128)(globals b) /\Yaj b bo 40 logs /\Yaj b bo 72 rls.
Proof.
intros M Rows Hp Name Range First.
destruct rows_to_beacon_checked as(Route & Scan).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)First)as(other & Other & Path).
destruct published_rows_unique as(Closed & Static).
assert(other=rows)by(exact(YaeN _ _ Closed QG.entry_call start YiN other rows(proj1 M)Static eq_refl Other Rows));subst other.
pose proof(path_mapped _ _ _ _ M Rows)as Mr.
pose proof(YxG _ _ _ _ _ rows b Route Scan(proj1 Mr)Path)as Way.
destruct(YzM YLb YkD b rows(Store(Yfl(strlit "bo")32)(Var Local(strlit "rcs")))Y0F eq_refl Way)as(first & Wrote & Rest).
pose proof(proj2(Ybi _ _ _ _ Wrote))as G.
assert(Fields:YnG first bo(w2n top)[])by(split;[now rewrite G|split;[lia|split;[exists top;split;[unfold Yo;rewrite G;exact Hp|lia]|intros j x[]]]]).
destruct(YhmO(strlit "logs")Ya2l first b bo _[]40(YP _ rows first None Wrote Mr)Fields ltac:(lia)ltac:(different_offsets)eq_refl Rest)as(w & logs & Low & LogHeader & Mw & Fw & Pw).
destruct(Qblt.Yeao(strlit "reqs")req_args YaiC w b bo _ _ 56(n2w 128)Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z & req & Req & Mz & Fz & Pz).
set(next:=Seq(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4).
destruct(YhmO(strlit "rls")next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y & rls & High & StableHeader & My & Fy & Py).
assert(Final:YnG b bo(w2n(Yaa rls(n2w 24))+128)[(72,rls);(56,req);(40,logs)]).
{ destruct(YzM YLb YkD b y(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4 eq_refl Py)as(mid & W & PathEnd).
apply(Qblt.YfXK mid b bo _ _(YP _ y mid None W My)).
- apply(YdJG y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W).
- exact PathEnd. }
destruct Final as(Owner & _ & Credit & Slots).
exists logs,rls;split;[exact Owner|];split;[exact Low|split;[exact LogHeader|split;[lia|split;[exact Credit|split;[exact(proj2(Slots 40 logs ltac:(cbn;auto)))|exact(proj2(Slots 72 rls ltac:(cbn;auto)))]]]]].
Qed.
Theorem YiMr {F}(start rows b:state 64 F)bo top:
mapped start ->reached QG.entry_call start YiN rows ->Yo rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->
reached QG.entry_call start YkD b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs /\w2n top<=w2n rls /\Yaj b bo 40 logs /\Yaj b bo 72 rls.
Proof.
intros M Rows Hp Name R First.
destruct(YfYQ start rows b bo top M Rows Hp Name R First)
as(logs & rls & B & L & H & Order & Credit & LS & RS).
exists logs,rls;split;[exact B|split;[exact L|split;[lia|exact(conj LS RS)]]].
Qed.
End QbXB.

Module QcXU.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Import QFT QagF QaS QaL Qaa QaB Qc7 QZ QaJ.
Local Opaque guestAst Yi Ybe.
Import Qaw1 Qdb QaZ Qbz Ql7 QaF4 QaS2 QcN.
Definition YlSy:prog 64:=Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")).
Definition YejU:=Seq YlSy YaFg.
Definition YfHH(p:prog 64):=match p with
|Seq(Store(Op asm.Add[Var Global k;Const off])(Var Local n))_=>bool_decide(k=strlit "bo") &&bool_decide(off=n2w 80) &&bool_decide(n=strlit "ntx")
|_=>false end.
Definition Yej6:=spine_route YfHH Yth.
Example block_count_binding:
unique_route Yej6 YfHH Yth YejU /\
slot_route(strlit "ntx")Yej6 Yth=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yktk {F}(start s:state 64 F):
mapped start ->reached QG.entry_call start YejU s ->
exists n,Ya s(strlit "ntx")n.
Proof.
intros M R;destruct block_count_binding as(Route & Slot).
destruct(Ye9 _ _ _ _ start s Route(proj1 M)R)as(pub & P & Path).
pose proof(YN _ _(proj1 M)_ _ P)as C.
pose proof(Yre _ _ _ _ _ _ _ Route Slot C Path)as Loc.
cbn[Yej6 spine_route Yth]in Path;destruct Path as(q & a & [= <-] & Edge & _).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[YaGj]YiN)pub YiN a)in Edge;
inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & A & _);destruct(YaUe _ _ A)as(n & Ntx & _);exists n;unfold Ya;rewrite Loc;exact Ntx end.
Qed.
End QcXU.
