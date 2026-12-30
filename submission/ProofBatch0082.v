From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0046 ProofBatch0042 ProofBatch0026 ProofBatch0038 ProofBatch0022 ProofBatch0059 ProofBatch0019 ProofBatch0052 ProofBatch0005 ProofBatch0004 ProofBatch0024 ProofBatch0047 ProofBatch0023 ProofBatch0037 ProofBatch0035 ProofBatch0060 ProofBatch0013 ProofBatch0009 ProofBatch0006 ProofBatch0012 ProofBatch0034 ProofBatch0030 ProofBatch0015 ProofBatch0061 ProofBatch0081 ProofBatch0001 ProofBatch0045 ProofBatch0044 ProofBatch0028 ProofBatch0016 ProofBatch0033 ProofBatch0043 ProofBatch0051 ProofBatch0065 ProofBatch0050 ProofBatch0073 ProofBatch0056 ProofBatch0049 ProofBatch0036 ProofBatch0039 ProofBatch0029 ProofBatch0040 ProofBatch0053 ProofBatch0054 ProofBatch0055 ProofBatch0057 ProofBatch0076 ProofBatch0068 ProofBatch0041 ProofBatch0066 ProofBatch0027 ProofBatch0063 ProofBatch0011 ProofBatch0003 ProofBatch0007 ProofBatch0078 ProofBatch0064 ProofBatch0075 ProofBatch0067 ProofBatch0025 ProofBatch0062 ProofBatch0058 ProofBatch0077 ProofBatch0072 ProofBatch0010 ProofBatch0080 ProofBatch0069 ProofBatch0079 ProofBatch0074 ProofBatch0071 ProofBatch0020 ProofBatch0017 ProofBatch0021 ProofBatch0008 ProofBatch0031 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qdqd.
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
Import Qaw1 Qqh QcXU QaS2 Qdy Qag Qav QaC Qkr QbD.
Definition Yd39 receipt p:=forall F(start s en:state 64 F)bo low frame,
mapped start ->reached QG.entry_call start p s ->reached p s Ybe en ->Y7M s bo low frame ->
(forall x,cells frame x ->w2n x+8<=low) ->
(forall off,YaLK receipt<off<=80 ->~cells frame(bo+n2w off)%w) ->
exists t,reached QG.entry_call start YaFg t /\reached YaFg t Ybe en /\Y7M t bo low frame.
Lemma Yf3P {F}(s t:state 64 F)bo low frame off e value:
Y7M s bo low frame ->~cells frame(bo+n2w off)%w ->eval s e=Some(ValWord value) ->
evaluate(Store(Yfl(strlit "bo")off)e,s)=(None,t) ->Y7M t bo low frame.
Proof.
intros(Bo & Floor & Held)Away V Run;destruct(YbE _ _ _ _ _ _(Ydy _ _ _ _ Bo)V Run)as(_ & _ & Keep).
pose proof(proj2(Ybi _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]];apply(holds_local frame(memory s)(memory t));[|exact Held].
intros x X;apply Keep;intro Eq;subst x;contradiction.
Qed.
Lemma YgtH {F}(s en:state 64 F)a e q:
code s=Yi ->reached(Seq(Store a e)q)s Ybe en ->
exists t,evaluate(Store a e,s)=(None,t) /\child_run(Seq(Store a e)q)s q t /\reached q t Ybe en.
Proof.
intros C Path;destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Mark).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
- pose proof(YaT _ _ Ex _ _ _ _ C(eq_refl:excludes_site Y52 Qct.writer_family(Store a e)=true)Tail);congruence.
- eauto.
Qed.
Lemma Yfhl receipt:Yd39 receipt YejU.
Proof.
intros F start s en bo low frame M Root Path Ready Owned Away.
destruct(Yktk start s M Root)as(n & Ntx).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
destruct(YgtH s en _ _ _ C Path)as(t & Write & Edge & Tail).
exists t;split;[eapply reached_child;eassumption|split;[exact Tail|]].
apply(Yf3P s t bo low frame 80(Var Local(strlit "ntx"))n Ready);[apply Away;destruct receipt;cbn;lia|exact Ntx|exact Write].
Qed.
Definition YgH1 key off q:prog 64:=Seq(Store(Yfl(strlit "bo")off)(Var Local key))q.
Lemma YhmR receipt k key args off q:Ydy8(YNN k)=true ->YaLK receipt<off<=80 ->
Yd39 receipt q ->Yd39 receipt(DecCall key One(YNN k)args(YgH1 key off q)).
Proof.
intros A O Next F start s en bo low frame M Root Path(Bo & Floor & Held)Owned Away.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & st & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ Ex _ _ _ _ _ _(proj1 Ms)H A)as No end.
pose proof(YaT _ _ Ex _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)No Tail);congruence.
- match goal with H:shape_of ?v=One|-_=>destruct(Ye4 v H)as[w ->]end.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st0)=(Some(panSem.Return _),_)|-_=>
destruct(YaFL k _ _ _ _ _ _ _ low frame Ms H Floor Owned Held W)as(Floor' & Post);
pose proof(Yzm _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 Ms)H ltac:(destruct k;reflexivity))as Ok;
pose proof(Yao _ _(proj1 block_output_name_checked)(pr,st0)(proj1 Ms)Ok _ _ W)as G end.
lazymatch type of Tail with reached _ ?c _ _=>set(caller:=c)in * end.
assert(Croot:reached QG.entry_call start(YgH1 key off q)caller)by(eapply reached_child;[exact Root|exact Edge]).
assert(Ready:Y7M caller bo low frame)by(split;[unfold caller;cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Post)]).
destruct(YgtH caller en _ _ _(YN _ _(proj1 M)_ _ Croot)Tail)as(t & Write & Put & Rest).
apply(Next F start t en bo low frame M(reached_child _ _ _ _ _ _ Croot Put)Rest
(Yf3P caller t bo low frame off(Var Local key)w Ready(Away off O)(YaS _ _ _)Write)Owned Away).
Qed.
Theorem YkkP:forall receipt,Yd39 receipt(Yd35 receipt).
Proof.
intros[];first[apply Yfhl|apply(YhmR false BlockAllocate(strlit "reqs")_ 56);[reflexivity|cbn;lia|]];
first[apply Yfhl|apply(YhmR false BlockList(strlit "rls")_ 72);[reflexivity|cbn;lia|apply Yfhl]].
Qed.
End Qdqd.

Module Qa8m.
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
Import Qaw1 Qqh QcXU QaS2 Qdy Qag Qav QaC Qkr.
Import Qdqd.
Definition YhmS(l data:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=(l+n2w 0)%w \/ a=(l+n2w 8)%w \/a=(l+n2w 16)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w 0) /\m(l+n2w 16)%w=panSem.Word(n2w 16)|}.
intros m m' Same(D & N & C);repeat split;rewrite Same;auto.
Defined.
Definition YeUl receipt(bo l data:word 64):=Yayp
(Yij(bo+n2w(YaLK receipt))%w(panSem.Word l))(YhmS l data).
Lemma YkkO receipt(bo l data:word 64):
w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+128<=w2n Yy ->
(forall x,cells(YeUl receipt bo l data)x ->w2n x+8<=w2n data+128) /\
(forall off,YaLK receipt<off<=80 ->~cells(YeUl receipt bo l data)(bo+n2w off)%w) /\
Yh8(cells(Yij(bo+n2w(YaLK receipt))%w(panSem.Word l)))(cells(YhmS l data)).
Proof.
intros Bo Header Fit;change(w2n data+128<=2952790016)in Fit.
assert(Off:YaLK receipt<=72)by(destruct receipt;cbn;lia).
split;[|split].
- intros x[->|[->|[->| ->]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off O[E|[E|[E|E]]];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x -> [E|[E|E]];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ygbk {F} receipt(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybe en ->lower<=clock en ->
exists t bo l data hp,reached QG.entry_call start YkD t /\reached YkD t Ybe en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yj t bo(YaLK receipt)=panSem.Word l /\
YfF t l data 0 16 /\YaG(w2n data+128)(globals t) /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n Yy /\Yo en hp /\data=Yaa l(n2w 24).
Proof.
intros M B P S Enter Time.
destruct(YiT3 receipt start en lower M B P S Enter Time)
as(q & u & bo & l & data & hp & -> & Root & Path & Name & Floor & Ptr & Words & Bo & Header & Room & Heap & Canonical).
destruct(YkkO receipt bo l data Bo Header ltac:(lia))as(Owned & Away & Sep).
set(frame:=YeUl receipt bo l data)in *.
assert(Ready:Y7M u bo(w2n data+128)frame)by(exact(conj Name(conj Floor(conj Sep(conj Ptr Words))))).
destruct(YkkP receipt F start u en bo _ frame M Root Path Ready Owned Away)as(builder & At & To & Init).
destruct(YgGM start builder en bo _ frame Owned M At To Init)
as(t & Seen & Rest & Global & Limit & _ & Field & HeaderWords).
exists t,bo,l,data,hp;exact(conj Seen(conj Rest(conj Global(conj Field(conj HeaderWords(conj Limit(conj Bo(conj Header(conj Room(conj Heap Canonical)))))))))).
Qed.
Theorem Ygbj {F} receipt(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybe en ->lower<=clock en ->
exists t bo l data hp,reached QG.entry_call start YkD t /\reached YkD t Ybe en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yj t bo(YaLK receipt)=panSem.Word l /\
YfF t l data 0 16 /\YaG(w2n data+128)(globals t) /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n Yy /\Yo en hp.
Proof.
intros M B P S At Time.
destruct(Ygbk receipt start en lower M B P S At Time)as(t & bo & l & data & hp & H).
exists t,bo,l,data,hp;tauto.
Qed.
End Qa8m.

Module QVF.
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

Import QUU QQh QwR.


Definition Yb2P {F}(s:state 64 F)(top l:word 64):=exists data n cap,
YfF s l data n cap /\0<cap /\n<=cap /\w2n top<=w2n l /\
w2n l+24<=w2n data /\w2n data+8*cap<=w2n Yy.
Lemma YjvF {F}(s:state 64 F)top l:Yb2P s top l ->YhmN s top l.
Proof. intros(data & n & cap & W & P & Size & Old & H & B);exists data,n,cap;split;[exact W|repeat split;lia]. Qed.


Theorem YlGK {F}(s z t:state 64 F)top l hp key e value rv:
mapped s ->Yo s hp ->w2n l+24<=w2n hp<=w2n Yy ->Yb2P s top l ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
Yb2P t top l.
Proof.
intros M H(Low & Limit)(data & n & cap & Words & Pos & Size & Floor & Head & Top)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Top;change(dimword 64)with 18446744073709551616;lia).
destruct(YbMN s z l data hp n cap rv M H Limit Fit Size Words Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
assert(Layout:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n Yy).
{ unfold base,capacity;destruct(n<?cap)eqn:Guard;
[apply N.ltb_lt in Guard|apply N.ltb_ge in Guard;specialize(Span eq_refl)];repeat split;lia. }
destruct Layout as(P & N & Header & Bound);intros writer Val Write.
set(slot:=(base+n2w n*n2w 8)%w)in *.
assert(Slot:Ya writer key slot)by(apply YaS).
destruct(YbE writer t(Var Local key)e slot value Slot Val Write)as(_ & _ & Other).
assert(Index:w2n slot=w2n base+n*8)by(unfold slot;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yy);lia);reflexivity).
exists base,(n+1),capacity;split;[|repeat split;assumption].
destruct New as(B & Len & K);unfold YfF,Yj in *.
split;[|split];rewrite Other;try assumption.
all:intro E;apply(f_equal w2n)in E;rewrite Index,Yq in E by(pose proof(w2n_lt Yy);lia);lia.
Qed.
End QVF.

Module QVr.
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
Import QbXB Qa8m Qlz QVF QaS2 QOl.
Definition YakN {F}(stable:bool)(s:state 64 F)bo top:=exists l,
Yaj s bo(YR8 stable)l /\YaG(w2n l+24)(globals s) /\Yb2P s top l.
Theorem YiMh {F}(start rows b wrapper:state 64 F)bo top:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start YiN rows ->Yo rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->
reached QG.entry_call start YkD b ->reached QG.entry_call start Ybe wrapper ->
forall stable,YakN stable b bo top.
Proof.
intros M B Sites Rows Hp Name Range First W stable.
destruct(YiMr start rows b bo top M Rows Hp Name Range First)
as(logs & rls & Owner & L & R & LS & RS).
destruct(YhG start M B(YhK _(proj1 M)Sites))as[Pr Sv].
destruct(Ygbj stable start wrapper 0 M B Pr Sv W(N.le_0_l _))
as(first & block & l & data & limit & Fst & _ & G & Ptr & Words & Credit & Old & Head & Room & _).
assert(first=b)by(exact(YfZ start first b(proj1 M)Fst First));subst first.
rewrite Owner in G;injection G as <-.
assert(Order:w2n top<=w2n l /\Yaj b bo(YR8 stable)l).
{ destruct stable;cbn[YR8 YaLK]in *.
- rewrite(proj2 RS)in Ptr;injection Ptr as <-;auto.
- rewrite(proj2 LS)in Ptr;injection Ptr as <-;auto. }
exists l;split;[exact(proj2 Order)|split].
- destruct Credit as(h & H & Rng);exists h;split;[exact H|lia].
- exists data,0,16;split;[exact Words|];repeat split;lia.
Qed.
End QVr.

Module QWc.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Theorem YkkN {F}stable(s z t:state 64 F)bo top pc ls rt rv value:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YakN stable s bo top ->
QJ.entry_call s(strlit "lst_push")(Y1S stable)pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(YM8 stable)rv(set_locals(locals s)z)in
eval writer(YakO stable)=Some(ValWord value) ->evaluate(YadV stable,writer)=(None,t) ->
YakN stable t bo top.
Proof.
intros M Bound Bo(l & (Dom & Ptr) & (hp & Heap & Low & Limit) & Live)Call Run writer Val Write.
destruct(YaxN stable s pc ls rt(proj1 M)Call)as(actual & Operand & -> & E);rewrite E in Run.
pose proof(YNt s _ _ _(Ydy s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya7(strlit "bo")(YR8 stable))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
pose proof(YlGK s z t top l hp _ _ value rv M Heap(conj Low Limit)Live Run Val Write)as New.
destruct Live as(data & n & cap & (Base & Count & Capacity) & Pos & Size & Header & Head & End).
assert(Fit:16*cap<dimword 64)by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia).
set(cell:=(bo+n2w(YR8 stable))%w).
assert(Small:YR8 stable+8<=88)by(destruct stable;cbn;lia).
assert(Old:w2n cell+8<=w2n top)by(unfold cell;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Protected:YaDO s l(fun a=>a=cell)).
{ apply(YaWR s l data hp n cap _ M Heap Limit Fit Size Base Count Capacity).
- intros Spare a -> [Eq|Eq];apply(f_equal w2n)in Eq.
+ rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in Eq by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a -> [(off & In & Eq)|(High & _)];[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & -> & Other).
destruct(Other cell eq_refl)as(Away & Before).
destruct(YbE writer t(Var Local(YM8 stable))(YakO stable)slot value(YaS _ _ _)Val Write)as(_ & _ & Kept).
destruct(YbiO(YR9 s l)z l hp n cap 8 _ M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Count Capacity Run)as(Hend & Gain).
exists l;split;[split|split].
- rewrite(proj1(evaluate_invariants _ _ _ _ Write));change(memaddrs z cell);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom.
- change(memory t cell=panSem.Word l);rewrite(Kept cell Away);change(memory z cell=panSem.Word l);rewrite Before;exact Ptr.
- destruct(Ybi _ _ _ _ Write)as(_ & G);rewrite G;change(YaG(w2n l+24)(globals z));eexists;split;[exact Hend|lia].
- exact New.
Qed.
End QWc.

Module QNt.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Definition YwG :prog 64:=DecCall(YM8 false)One(strlit "lst_push")(Y1S false)
(Seq(YadV false)YeGO).
Definition YtP:=While(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))YwG.



Theorem Ykqz {F}(s t:state 64 F)bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YakN false s bo top ->evaluate(YwG,s)=(None,t) ->
YakN false t bo top.
Proof.
intros M Bound Bo Live Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & Step).
destruct(Yuk _ _ _ _ Store)as(v & Val).
destruct(Yhm _ _ _ Val)as[w ->].
pose proof(YkkN false s z mid bo top pc ls rt rv w M Bound Bo Live Enter Call Val Store)as After.
destruct(YcU _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
End QNt.

Module QW3.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Theorem YbM2 {F}(s t:state 64 F)bo l(P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yaj s bo 40 l ->YC1 s l P ->evaluate(YwG,s)=(None,t) ->
YC1 t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom & Ptr)Live Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & Step).
destruct(Yuk _ _ _ _ Store)as(v & Val).
destruct(Yhm _ _ _ Val)as[w ->].
destruct(YaxN false s pc ls rt(proj1 M)Enter)as(actual & Operand & -> & Eq).
pose proof(YNt s _ _ _(Ydy s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya7(strlit "bo")(YR8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YdOf s z mid l P(YM8 false)(YakO false)rv w M Live Call Val Store)as After.
destruct(YcU _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
Theorem YbwR {F}(s t:state 64 F)bo l(P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
Yaj s bo 40 l ->YC1 s l P ->evaluate(YtP,s)=(None,t) ->
YC1 t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yaj u bo 40 l /\YC1 u l P /\forall a,P a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
refine(YaCD I _ YwG eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z(Mu & Bu & S & V & Old)E;destruct(YbM2 u z bo l P Mu Bu S V E)as(New & Kept).
split;[exact(YP _ _ _ _ E Mu)|split].
+ rewrite(Yao _ _(proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")YnH YwG=true)_ _ E);exact Bu.
+ split;[split|split].
* rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
* unfold Yj;rewrite Kept by exact Cell;exact(proj2 S).
* exact New.
* intros a A;rewrite Kept by exact A;exact(Old a A).
Qed.
End QW3.

Module QYl.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QW3.
Definition Ycyc(bo stable:word 64):footprint:=fun a=>
a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/exists off,List.In off[0;8;16] /\a=(stable+n2w off)%w.
Definition YbPF {F}(s:state 64 F)bo top:=exists raw stable,
Yaj s bo 40 raw /\Yaj s bo 72 stable /\Yb2P s top stable /\
YC1 s raw(Ycyc bo stable).
Theorem YkqB {F}(s t:state 64 F)bo top:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YbPF s bo top ->
evaluate(YtP,s)=(None,t) ->YbPF t bo top /\YakN true t bo top.
Proof.
intros M Bo(raw & stable & L & R & Live & Sep)Run.
set(P:=Ycyc bo stable)in *.
assert(A:P(bo+n2w 40)%w)by(left;reflexivity).
assert(B:P(bo+n2w 72)%w)by(right;left;reflexivity).
assert(H:forall off,List.In off[0;8;16] ->P(stable+n2w off)%w)by(intros off Mem;right;right;exists off;auto).
destruct(YbwR s t bo raw P M Bo A L Sep Run)as(New & Kept).
assert(L':Yaj t bo 40 raw)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 L)|unfold Yj;rewrite(Kept _ A);exact(proj2 L)]).
assert(R':Yaj t bo 72 stable)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 R)|unfold Yj;rewrite(Kept _ B);exact(proj2 R)]).
destruct Live as(data & n & cap & (Base & Count & Capacity) & Pos & Size & Old & Head & End).
assert(After:Yb2P t top stable).
{ exists data,n,cap;split;[|repeat split;assumption].
unfold YfF,Yj;split;[|split];rewrite Kept by(apply H;cbn;auto);assumption. }
split;[exists raw,stable;exact(conj L'(conj R'(conj After New)))|].
exists stable;split;[exact R'|split;[|exact After]].
destruct New as(hp & buf & k & c & Heap & Words & Positive & Fits & Header & (Space & Limit) & Safe).
exists hp;split;[exact Heap|].
destruct(Safe _(H 16 ltac:(cbn;auto)))as(Last & _).
rewrite Yq in Last by(pose proof(w2n_lt data);lia);lia.
Qed.
End QYl.

Module QYZ.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QW3.
Import QYl.
Lemma YlCD {F}(s t:state 64 F)l P hp:
YC1 s l P ->Yo s hp ->YaG(w2n hp)(globals t) ->
(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
YC1 t l P.
Proof.
intros(old & data & n & cap & H & (B & N & C) & Pos & Size & Head & End & Sep)Heap
(last & Hp & Gain & Limit)Keep.
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as <-.
exists last,data,n,cap;split;[exact Hp|split].
- unfold YfF,Yj;split;[|split];rewrite Keep by(cbn;auto);assumption.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & Disj);split;[lia|exact Disj].
Qed.
End QYZ.

Module QWU.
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

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Definition YOu(p:prog 64):=match p with
|DecCall k _ f[panLang.Load One(Op asm.Add[Var Global name;Const off]);Const _]_=>
bool_decide(k=strlit "slot") && bool_decide(f=strlit "lst_push") &&
bool_decide(name=strlit "bo") && bool_decide(off=n2w 40)
|_=>false end.
Definition YaYB:=match YsI with
|Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Example raw_push_closed:
forallb(YaE YOu outside_transaction)(functions guestAst)=true /\
excludes_site YOu outside_transaction YaYB=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Yjgx {F}(s u:state 64 F)q:
code s=Yi ->reached YwG s q u ->YOu q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site YOu outside_transaction child=true).
{ pose proof(YaT _ _(proj1 raw_push_closed)child v q u(Ye5 _ _ _ _ C E)Off Next);congruence. }
unfold YwG in E;inversion E;subst;[eapply Yeh;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem Yktn {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YakN false s bo top ->reached YtP s q u ->YOu q=true ->
YakN false u bo top.
Proof.
intros M Bound Bo Live At Mark;remember(clock s)as fuel;revert s M Bo Live At Heqfuel.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s M Bo Live At ->.
destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold YtP in E;inversion E;subst.
- rewrite(Yjgx(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(YwG,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
refine(IH(clock z)ltac:(lia)z(YP _ _ _ _ Run M)_(Ykqz(dec_clock s)z bo top M Bound Bo Live Run)Next eq_refl);
rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")YnH YwG=true)_ _ Run);exact Bo end.
+ exfalso;match goal with H:evaluate(YwG,_)=(Some panSem.Continue,_) |- _=>exact(YfQ YwG eq_refl _ _ _ H)end.
Qed.
Definition YdOS:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq YalP(Seq YtP YaYB))).
Local Example raw_prefix_shape:YsI=YdOS. Proof. reflexivity. Qed.
Local Opaque YaYB.
Theorem YkqK {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YakN false s bo top ->reached YsI s q u ->YOu q=true ->
YakN false u bo top.
Proof.
intros M Bound Bo Live At Mark;rewrite raw_prefix_shape in At.
unfold YdOS in At.
do 2(destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(p & st & E & Next)];[subst q;discriminate Mark|];
inversion E;subst;clear E At;rename Next into At).
destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(p & st & E & Next)];[subst q;discriminate Mark|];inversion E;subst.
- exfalso;lazymatch type of Next with reached _ ?x _ _=>pose proof(YaT _ _(proj1 raw_push_closed)YalP x q u(proj1 M)eq_refl Next);congruence end.
- lazymatch goal with W:evaluate(YalP,_)=(None,_) |- _=>destruct(YcU _ _ _ _ W)as(newval & _ & Eq);subst end.
destruct(Ya5 _ _ _ _ Next)as[(Eq & _)|(p & st & Edge & More)];[subst q;discriminate Mark|];inversion Edge;subst.
+ lazymatch type of More with reached _ ?x _ _=>exact(Yktn x u q bo top M Bound Bo Live More Mark)end.
+ exfalso;lazymatch type of Edge with child_run ?p ?x _ ?z=>pose proof(YaT _ _(proj1 raw_push_closed)YaYB z q u(Ye5 p x _ z(proj1 M)Edge) (proj2 raw_push_closed)More);congruence end.
Qed.
End QWU.

Module QYw.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Theorem Ylir {F}(s t:state 64 F)data:
mapped s ->YaEq s data ->evaluate(YahV,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n data ->memory t a=memory s a.
Proof.
intros M Cursor Run.
set(P:=fun u:state 64 F=>mapped u /\YaEq u data /\globals u=globals s /\
forall a,w2n a+8<=w2n data ->memory u a=memory s a).
assert(Init:P s)by(exact(conj M(conj Cursor(conj eq_refl(fun _ _=>eq_refl))))).
enough(Final:P t)by exact(proj2(proj2 Final)).
refine(YaCD P _ YaRT eq_refl _ _ s t Init Run).
- intros u I;exact I.
- intros u z(Mu & C & G & Old)E;split;[exact(YP _ _ _ _ E Mu)|split;[exact(Yg9X u z data Mu C E)|]].
destruct(Ya3 _ _ _ _ E)as(mid & Put & Step);destruct(YcU _ _ _ _ Step)as(v & _ & ->).
split;[change(globals mid=globals s);rewrite(proj2(Ybi _ _ _ _ Put));exact G|].
intros a A;change(memory mid a=memory s a);rewrite <-(Old a A).
destruct C as(i & Ptr & Ix & Bound).
refine(Ysh u mid _ _(data+n2w(i*8))%w(w2n data)Mu(YbgW u _ data i Ptr Ix)_ Put a ltac:(lia)).
rewrite Yq by exact Bound;lia.
Qed.
Import QOi QSo Qkr.
Theorem Yliq {F}(s z len zero t:state 64 F)hp ls rv read:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in
evaluate(Yaev,writer)=(None,len) ->eval len YaLa=Some read ->
evaluate(YalP,set_var(strlit "stable_lp")read len)=(None,zero) ->
evaluate(YahV,zero)=(None,t) ->
YaG(w2n hp)(globals t) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Limit Run.
destruct(YaV0(set_locals ls(dec_clock s))z hp rv(proj1 M)H Limit Run)
as(esz & cap & Width & Count & Stop & Span & -> & Header & Base & Eight & Sixteen).
set(data:=Yaa hp(n2w 24))in *;intros writer Put Read Zero Loop.
assert(Mz:mapped z)by(exact(YP _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(YP _ _ _ _ Put Mz)).
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply Ybc;apply YaS).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite Yq by(pose proof(w2n_lt data);lia);reflexivity).
assert(Away:=Ysh writer len _ _ _(w2n hp+8)Mz Addr ltac:(lia)Put).
assert(L:Ya len(strlit "stable_logs")hp)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));apply YaS).
assert(B:Yj len hp 0=panSem.Word data).
{ unfold Yj;rewrite Away;[exact Base|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YsV len _ hp 0 data read L B Read)as ->.
destruct(YcU _ _ _ _ Zero)as(v & [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in *.
assert(Cursor:YaEq en data)by(exists 0;split;[apply Yav;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]).
destruct(Ylir en t data Ml Cursor Loop)as(G & Old).
split.
- rewrite G;change(YaG(w2n hp)(globals len));rewrite(proj2(Ybi _ _ _ _ Put)).
exists(Yaa data(esz*cap)%w);split;[exact Stop|lia].
- intros a A;rewrite Old by lia;change(memory len a=memory s a);rewrite Away by lia.
exact(YavT(set_locals ls(dec_clock s))z hp _ a M H Limit A Run).
Qed.
End QYw.

Module QU6.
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

Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.

Import QYw QWU Qag Qbz.
Definition YsL(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rl") && bool_decide(f=strlit "lst_push")
|_=>false end.
Definition Ydar:=match YaYB with
|Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ tail)))))))=>tail
|_=>Skip end.
Definition YcbB:prog 64:=If(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))
(Assign Local(strlit "stable_log_cap")(Const(n2w 1)))Skip.
Definition stable_site:=DecCall(YM8 true)One(strlit "lst_push")(Y1S true)Ydar.
Definition Ye9Q:=Seq Yaev(Dec(strlit "stable_lp")One YaLa(Seq YalP(Seq YahV stable_site))).
Definition YdYK:list(exp 64):=[Const(n2w 8);Var Local(strlit "stable_log_cap")].
Definition Ye9P:=DecCall(strlit "stable_logs")One(strlit "lst_new")YdYK Ye9Q.
Definition YdYN:=Dec(strlit "stable_log_cap")One(Var Local(strlit "nl"))(Seq YcbB Ye9P).
Local Example tail_shape:YaYB=YdYN.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:
forallb(YaE YsL outside_transaction)(functions guestAst)=true /\
excludes_site YsL outside_transaction Ydar=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Ydar.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=Yi ->
reached stable_site s q t ->YsL q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site YsL outside_transaction child=true).
{ pose proof(YaT _ _(proj1 exclude_stable_push)child v q t(Ye5 _ _ _ _ C E)Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply Yeh;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Local Ltac Yarb Path Edge Tail Mark :=
let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(p & v & Edge & Tail)];[rewrite <-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark :=
lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;
let Off:=fresh in assert(Off:excludes_site YsL outside_transaction p=true)by reflexivity;
pose proof(YaT _ _(proj1 exclude_stable_push)p s q t C Off Path);congruence end.
Theorem Yblh {F}(s u:state 64 F)q hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->reached YaYB s q u ->YsL q=true ->
YaG(w2n hp)(globals u) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M H Limit At Mark;rewrite tail_shape in At;unfold YdYN in At.
Yarb At E1 P1 Mark.
Yarb P1 E2 P2 Mark;[dead_stable P2(proj1 M)Mark|].
match goal with Run:evaluate(YcbB,?x)=(None,?y) |- _=>
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)YcbB eq_refl x y None(proj1 M)Run)as Keep;
change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;
assert(My:mapped y)by(exact(YP _ _ _ _ Run M));
assert(Hy:Yo y hp)by(unfold Yo;rewrite G;exact H)end.
unfold Ye9P in P2;Yarb P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>
assert(Off:excludes_site YsL outside_transaction body=true)by(eapply Yeh;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);
pose proof(YaT _ _(proj1 exclude_stable_push)body x q u(Ye5 _ _ _ _(proj1 My)E3)Off P3);congruence end.
- match goal with Ent:QJ.entry_call ?y(strlit "lst_new")_ ?body _ _ |- _=>
destruct Ent as(vs & _ & L & _);assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity);
pose proof(Yai y _ _ _ _ _ _ _ _(proj1 My)Fn L)as -> end.
assert(C3:=Ye5 _ _ _ _(proj1 My)E3).
unfold Ye9Q in P3;Yarb P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=Ye5 _ _ _ _ C3 E4).
Yarb P4 E5 P5 Mark.
assert(C5:=Ye5 _ _ _ _ C4 E5).
Yarb P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=Ye5 _ _ _ _ C5 E6).
Yarb P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _(Ye5 _ _ _ _ C6 E7)P7 Mark).
match goal with R:evaluate(Yh guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),
S:evaluate(Yaev,_)=(None,?st),V:eval ?st YaLa=Some ?read,
Z:evaluate(YalP,_)=(None,?zero),Loop:evaluate(YahV,?zero)=(None,?last) |- _=>
destruct(Yliq y z st zero last hp ls rv read My Hy Limit R S V Z Loop)as(Credit & W);
split;[exact Credit|intros a A;rewrite(W a A),Mem;reflexivity]end.
Qed.
End QU6.

Module Qbew.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QW3.
Import QYl.
Definition YaYP {F}(s:state 64 F)bo top:=
YakN false s bo top /\YbPF s bo top.
Definition YdP9(bo raw stable:word 64):footprint:=fun a=>
Ycyc bo stable a \/exists off,List.In off[0;8;16] /\a=(raw+n2w off)%w.
Lemma YkqJ {F}(s:state 64 F)bo top raw P:
Yaj s bo 40 raw ->w2n top<=w2n raw ->YC1 s raw P ->
YakN false s bo top.
Proof.
intros LS Old(hp & data & n & cap & Heap & Words & Pos & Size & Head & End & Sep).
exists raw;split;[exact LS|split;[exists hp;split;[exact Heap|lia]|]].
exists data,n,cap;split;[exact Words|repeat split;lia].
Qed.
Theorem YhjC {F}(s t:state 64 F)bo top hp:
YaYP s bo top ->Yo s hp ->YaG(w2n hp)(globals t) ->
memaddrs t=memaddrs s ->
(forall raw stable,Yaj s bo 40 raw ->Yaj s bo 72 stable ->
forall a,YdP9 bo raw stable a ->memory t a=memory s a) ->
YaYP t bo top.
Proof.
intros((p & PSlot & _ & d & k & c & _ & _ & _ & Floor & _) &
(raw & stable & L & R & Live & (old & data & n & cap & Heap & Words & Pos & Size & Head & End & Sep)))H
(last & Hp & Gain & Limit)Domain Frame.
assert(raw=p)by(pose proof(proj2 PSlot)as A;change(Yj s bo 40=panSem.Word p)in A;rewrite(proj2 L)in A;now injection A);subst p.
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as <-.
specialize(Frame raw stable L R).
assert(B40:YdP9 bo raw stable(bo+n2w 40)%w)by(left;left;reflexivity).
assert(B72:YdP9 bo raw stable(bo+n2w 72)%w)by(left;right;left;reflexivity).
assert(L':Yaj t bo 40 raw)by(split;[rewrite Domain;exact(proj1 L)|unfold Yj;rewrite(Frame _ B40);exact(proj2 L)]).
assert(R':Yaj t bo 72 stable)by(split;[rewrite Domain;exact(proj1 R)|unfold Yj;rewrite(Frame _ B72);exact(proj2 R)]).
assert(Headers:forall l buf num capacity,(l=raw \/l=stable) -> YfF s l buf num capacity ->YfF t l buf num capacity).
{ intros l buf num capacity Which(B & N & C).
assert(Keep:forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros off Mem;apply Frame;destruct Which as[->| ->];[right|left;right;right];exists off;auto. }
unfold YfF,Yj;split;[|split];rewrite Keep by(cbn;auto);assumption. }
assert(Raw:YC1 t raw(Ycyc bo stable)).
{ exists last,data,n,cap;split;[exact Hp|split;[apply Headers;auto|]].
split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & D);split;[lia|exact D]. }
split;[exact(YkqJ t bo top raw _ L' Floor Raw)|].
exists raw,stable;split;[exact L'|split;[exact R'|split;[|exact Raw]]].
destruct Live as(buf & num & capacity & W & Rest);exists buf,num,capacity;split;[apply Headers;auto|exact Rest].
Qed.
Lemma YgOA {F}(s:state 64 F)bo top hp raw stable:
YaYP s bo top ->Yo s hp ->Yaj s bo 40 raw ->Yaj s bo 72 stable ->
forall a,YdP9 bo raw stable a ->
(exists off,List.In off[40;72] /\a=(bo+n2w off)%w) \/ (w2n top<=w2n a /\w2n a+8<=w2n hp).
Proof.
intros((pub & Ptr & _ & d & k & c & _ & _ & _ & Floor & _) &
(r & l & RR & RL & Live & (old & data & n & cap & H & Words & Pos & Size & Head & End & Sep)))Heap L R.
assert(E1:r=raw)by(pose proof(proj2 RR)as A;rewrite(proj2 L)in A;now injection A);subst r.
assert(E2:l=stable)by(pose proof(proj2 RL)as A;rewrite(proj2 R)in A;now injection A);subst l.
assert(E3:pub=raw)by(pose proof(proj2 Ptr)as A;change(Yj s bo 40=panSem.Word pub)in A;rewrite(proj2 L)in A;now injection A);subst pub.
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as <-.
destruct Live as(sd & sn & sc & SW & SP & SS & StableOld & SH & SE).
assert(Member:Ycyc bo stable(stable+n2w 16)%w)by(right;right;exists 16;split;[cbn;auto|reflexivity]).
destruct(Sep _ Member)as(StableEnd & _);rewrite Yq in StableEnd by(pose proof(w2n_lt sd);lia).
intros a[[->|[->|(off & In & ->)]]|(off & In & ->)].
- left;exists 40;split;[cbn;auto|reflexivity].
- left;exists 72;split;[cbn;auto|reflexivity].
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt old);lia);lia.
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt old);lia);lia.
Qed.
End Qbew.

Module Qb9H.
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

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QYl QYZ.
Import QWU QU6.
Import Qbew Q7m Qcm QbO Qpw QcA Qyb.
Import QeK QaB.
Import QaNh Qdf Qav Qwe.
Lemma YgWi {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;exists st,fin;auto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & ->).
exact(IHp Check _ _ _ _ _ R E).
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qav.Ydl p1 p2 st fin ret(fun x y v E=>YfQ p1 Fall x y _ E)Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & ->).
exact(IHp Check _ _ _ _ _ R E).
Qed.
End Qb9H.

Module Qa4d.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.




Import Qko Qacl Qch5.
Lemma Ydtf input ctxt s0 k en x q args ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start emitter en ->
YG ev ->YgE en ev a ->scratchStart<=w2n a ->
reached emitter en q x ->YJ q(strlit "log_append")args ->YgE x ev a.
Proof.
intros D start C Entered Fr Fresh Low At Here;pose proof(YN _ _ C _ _ Entered)as Ce.
destruct(YeV0 en x q args Ce At Here)as(test & Before & MarkTest).
apply(YtZ en x ev a Fr Fresh);intros cell Above.
destruct(YeV1 input ctxt s0 k en test x cell D C Entered ltac:(lia)Before MarkTest)
as(st & log & Start & Path & Named & Fits & Prefix).
pose proof(YN _ _ C _ _ Start)as Code.
pose proof(Yeqk st x test Code Path MarkTest)as Append.
rewrite(ProofBatch0081.Qaai.Yeqf input ctxt s0 k QG.entry_call start st log cell test x D
(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.

Theorem Yeqi input ctxt s0 k p en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YG ev ->YgE en ev a ->
scratchStart<=w2n a ->
YcQA en.
Proof.
intros D start C Root To Ev Fr Fresh Low q x args b ls rt At Here Enter.
pose proof(Yn _ _ _ _ _ _ To(Yac _ _ _ _ At))as Site.
pose proof(YN _ _ C _ _ Root)as Cp;pose proof(YN _ _ Cp _ _ Site)as Cx.
assert(AtEmitter:=Yac _ _ _ _ At).
pose proof(Yn _ _ _ _ _ _ Root To)as Entered.
pose proof(YN _ _ C _ _ Entered)as Ce.
pose proof(Ydtf input ctxt s0 k en x q args ev a D C Entered Fr Fresh Low AtEmitter Here)as Live.
destruct Live as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
pose proof(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Site))as Key.
assert(Mark:mark q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite site_list in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx Enter decl eq_refl eq_refl)as(w & -> & Read & E).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx Enter decl eq_refl eq_refl)as(log & _ & _ & Log).
exists ev,log,l,data;repeat split;try assumption;lia.
Qed.

Import QbK QaR QcU Q4L Qaj.
Local Example system_word:declared_word(strlit "vm_system_address")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.



Theorem YjcM input ctxt s0 k p en t ev a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
reached QG.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YG ev ->YgE en ev a ->
scratchStart<=w2n a ->
reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall w,watch w ->w2n w+8<=w2n packet) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->reg t /\forall w,watch w ->memory t w=memory en w.
Proof.
intros D start reg Root To Ev Fr Fresh Low Init Own Room Before Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root To)as At.
refine(YkET en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ret(path_mapped _ _ _ _ M At)Init Own Room Before _ _ Run).
- apply(Yqg _ _ _ _ _ At);change(Yhq s0(strlit "vm_system_address")).
exact(YZA _ guestAst _ s0 false ltac:(discriminate)D system_word).
- exact(Yeqi input ctxt s0 k p en ev a D(proj1 M)Root To Ev Fr Fresh Low).
Qed.
End Qa4d.

Module QbOb.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QN QQ QJ QaK QdC QcB QcL Qaw Qax Qiq Qf9 QbL Qbi QT Qao.
Open Scope N_scope.
Definition Ya19(p:prog 64):=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
|_=>false end.
End QbOb.

Module QbaV.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.




Import Qko Qacl Qch5.
Import Qa4d.

 
Lemma YaNE input ctxt s0 k en x q args a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start emitter en ->scratchStart<=w2n a ->
reached emitter en q x ->YJ q(strlit "log_append")args ->memory x a=memory en a.
Proof.
intros D start C Entered Low At Here;pose proof(YN _ _ C _ _ Entered)as Ce.
destruct(YeV0 en x q args Ce At Here)as(test & Before & MarkTest).
destruct(YeV1 input ctxt s0 k en test x a D C Entered Low Before MarkTest)
as(st & log & Start & Path & Named & Fits & Prefix).
pose proof(YN _ _ C _ _ Start)as Code.
pose proof(Yeqk st x test Code Path MarkTest)as Append.
rewrite(ProofBatch0081.Qaai.Yeqf input ctxt s0 k QG.entry_call start st log a test x D
(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.
End QbaV.

Module QaEB.
Import QZf.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Import QbXA Qwe Qb9H QaNh Qbe QfI Qag Qln Qat Qac Qav QaB Qnr Qay QaH Qbrl QaE Qj7 Qa4d Qax Qlb Qct Qcu QbO QfC QaIk Qf1 QaS QbJG QbOb.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Ybef {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
Yx t=Yx en \/exists x body ls rt v z,reached emitter en log_site x /\
QJ.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\Yx t=Yx z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@YsA F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YKd _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact Read.
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YgWi _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(YaB log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply YoG in End;subst fin.
destruct(YaQ YI log_site x)as(cost & Work).
destruct(YBG _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|change(Yx last=Yx z');exact(f_equal Yx Back)]].
Qed.

Import QZ QY QU Qad Qae Qce.
Local Example heap_checks:forallb(YaE Ya19 writer_family)(functions guestAst)=true /\
YjK[]emitter=true /\YhO emitter=true /\excludes_site YlV Yl9 emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")Yme emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Import QbaV Qf7 QR8 Qavb QqM QQ Qa4d QaS.
 
Theorem Yeqj input ctxt s0 k en t ev rec hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->
Ycp en ev rec ->(forall a,YdW en ev a ->scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Ycp t ev rec.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Ybef en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
apply(YmX en t ev rec Pk(Yzc en t Me(YP _ _ _ _ Run Me))).
+ intros low L;unfold YaG in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:Ycp x ev rec).
{ apply(YmX en x ev rec Pk(Yzc en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;exact(YaNE input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
pose proof(Ydxa(set_locals ls(dec_clock x))z ev rec entry h v Px Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
apply(YmX z t ev rec Pz(Yzc z t(YP _ _ _ _ Ex Mx)(YP _ _ _ _ Run Me))).
+ intros low L;unfold YaG in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.

Import QaiR QxN QKd QaL Qjz QZ QY QBm QCq QfB.
 
Lemma YjwV {F}(s t:state 64 F)ev rec entry cursor rv i:
Ycp s ev rec ->mapped s ->YG ev ->Yo s cursor ->w2n cursor<=w2n Yy ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->(i=8 \/i=88 \/i=232) ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl)M Fr Hp Lim E Log I Run.
set(P:=fun a=>Yxm s tab ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[->| ->]];try(right;rewrite Off by lia;lia).
destruct(Y28 s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
assert(OwnP:Yiy s ev P).
{ destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[D|[->| ->]]W;[exact(Disj x D W)| |];
destruct W as[(j & J & E2)|(Lo & Hi)];
try(apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Off in E2 by lia;rewrite Yq in E2 by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Off in Lo,Hi by lia;lia. }
destruct(YaMg s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;left;reflexivity)OwnP E Log Run)as(_ & Keep).
destruct I as[->|[->| ->]];apply Keep;[right;left;reflexivity|left;left;reflexivity|right;right;reflexivity].
Qed.

Theorem YbqW input ctxt s0 k en t ev rec hp rv i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->
Ycp en ev rec ->(forall a,YdW en ev a ->scratchStart<=w2n a) ->(i=8 \/i=88 \/i=232) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory en(ev+n2w i)%w.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr I Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n(ev+n2w i)%w)by(rewrite Yq by(destruct I as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Ybef en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:Ycp x ev rec).
{ apply(YmX en x ev rec Pk(Yzc en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;exact(YaNE input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YjwV(set_locals ls(dec_clock x))z ev rec entry h v i Px Mx Fr Ptr(proj2 Bound)Name Log I Ex).
exact(YaNE input ctxt s0 k en x log_site log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.

Import QqM.
 
Lemma YjwW {F}(s t:state 64 F)ev rec entry cursor rv tab a:
Ycp s ev rec ->Yj s ev 136=panSem.Word tab ->mapped s ->YG ev ->Yo s cursor ->w2n cursor<=w2n Yy ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yxm s tab ev a ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab0 & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl)T M Fr Hp Lim E Log A Run.
rewrite T in P136;injection P136 as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall b,Yxm s tab ev b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[->|[->|B]];try(right;rewrite Off by lia;lia).
destruct(Y28 s ev cursor tab keys nodes ord cap size stride Hp R Order b B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(YaMg s t ev entry cursor rv(Yxm s tab ev)M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_ & Keep).
exact(Keep a A).
Qed.

Theorem Ydtg input ctxt s0 k en t ev rec hp rv tab a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->
Ycp en ev rec ->(forall a,YdW en ev a ->scratchStart<=w2n a) ->
Yj en ev 136=panSem.Word tab ->Yxm en tab ev a ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr T A Run.
assert(Own:forall b,Yxm en tab ev b ->YdW en ev b)by(intros b B;left;exists tab;split;[exact T|exact B]).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Ybef en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Pre:forall c,YdW en ev c ->memory x c=memory en c)
by(intros c C;exact(YaNE input ctxt s0 k en x log_site log_args c D(proj1 M)Enter(Scr c C)At(conj eq_refl eq_refl))).
assert(Px:Ycp x ev rec).
{ apply(YmX en x ev rec Pk(Yzc en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as <-;lia.
- exact Pre. }
assert(Tx:Yj x ev 136=panSem.Word tab)by(unfold Yj in *;rewrite(Pre _(Own _(or_intror(or_introl eq_refl))));exact T).
assert(Room:w2n tab+88<=dimword 64).
{ destruct Pk as(tab0 & keys & nodes & ord & cap & size & stride & P136 & _ & Order & _).
rewrite T in P136;injection P136 as <-;pose proof Order as(_ & _ & _ & _ & Top);pose proof(w2n_lt ev);lia. }
pose proof(proj2(Ya3F en x tab ev Room(fun c B=>Pre c(Own c(or_intror(or_intror B))))a)A)as Ax.
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YjwW(set_locals ls(dec_clock x))z ev rec entry h v tab a Px Tx Mx Fr Ptr(proj2 Bound)Name Log Ax Ex).
exact(Pre a(Own a A)).
Qed.
End QaEB.

Module QQN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QqG Qcu QbO QfC Qf1 QJ Qax Qcr QaS QaV QQ.
Open Scope N_scope.
Local Opaque evaluate.

Local Example writer_heap_checks:
(YjK[] (bodyof(strlit "move_ether"))=true /\YhO(bodyof(strlit "move_ether"))=true /\
excludes_site YlV Yl9(bodyof(strlit "move_ether"))=true) /\
(YjK[] (bodyof(strlit "run_precompile"))=true /\YhO(bodyof(strlit "run_precompile"))=true /\
excludes_site YlV Yl9(bodyof(strlit "run_precompile"))=true) /\
(YjK[] (bodyof(strlit "emit_transfer_log"))=true /\YhO(bodyof(strlit "emit_transfer_log"))=true /\
excludes_site YlV Yl9(bodyof(strlit "emit_transfer_log"))=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YZo(r:option(result 64)):Yaf r ->Y5D r.
Proof. destruct r as[[| | | | |tag ex|evt]|];cbn;tauto. Qed.

 
Theorem YWn {F}(u t:state 64 F)f args body ls rt r low:
code u=Yi ->(f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log") ->
QJ.entry_call u f args body ls rt ->YaG low(globals u) ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->YaG low(globals t).
Proof.
intros C Name Entry Init Run Flow.
rewrite(entry_body u f args body ls rt C Entry)in Run.
destruct writer_heap_checks as((M1 & W1 & X1) & (M2 & W2 & X2) & (M3 & W3 & X3)).
destruct Name as[->|[->| ->]];
[exact(YWE _(set_locals ls(dec_clock u))t low r C M1 W1 X1 Init Run(YZo r Flow))
|exact(YWE _(set_locals ls(dec_clock u))t low r C M2 W2 X2 Init Run(YZo r Flow))
|exact(YWE _(set_locals ls(dec_clock u))t low r C M3 W3 X3 Init Run(YZo r Flow))].
Qed.
End QQN.

Module QDb.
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
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.




Import Qjf.
Definition YabV {F}(s t:state 64 F)k:=
YbM s t k \/exists pc(b:word 8),eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\Ypr(w2n b)=false.

Lemma Ybv1 {F}(s t:state 64 F)ev rec k:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Y7 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YabV s t k \/(Yaw t ev rec /\YdV s t ev rec).
Proof.
intros M Fr Gap Live(hp & fp & sp & (Hp & _) & _ & Hi & _)Run Work.
destruct(Ynt s t k(proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[left;now left|].
destruct(Ypr(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybj(Ya2 s)pc)in *.
destruct(YaVk en u ev rec hp(w2n b)C Fetch M Fr(Ycz s ev rec Live)Gap Hp Hi Live Call)as(Next & Keep).
right;split;[exact(Yei u t ev rec(f_equal(@Yx _)End)Next)|].
intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
Qed.
End QDb.

Module QyZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Open Scope N_scope.
Definition YaJa(m:YCi)(ev rec:word 64)tail:=
YdbU m ev rec tail && (scratchStart<=?w2n(Y8 m ev 8)).
Fixpoint parked_banks(m:YCi)(fs:list(word 64*word 64)):bool:=
match fs with[]=>true |(ev,rec)::tail=>YaJa m ev rec tail && parked_banks m tail end.

Lemma Ygrh root stack fs:
nested_frames root stack fs ->match fs with[]=>False |(ev,rec)::tail=>
forall p r,List.In(p,r)tail ->w2n ev+280<=w2n p /\YG p end.
Proof.
intros N;induction N as[ev rec F G|root stack p r tail ev rec N IH Fr Below Gap];[intros q u[]|].
destruct(YaJ _ _ _ N)as((Fp & Sep & _) & _).
intros q u[Eq|In];[injection Eq as <- <-;split;[lia|exact Fp]|].
destruct(IH q u In)as(High & Fq);split;[lia|exact Fq].
Qed.

Lemma YgBw m m' fs:
(forall p r,List.In(p,r)fs ->forall i,List.In i[8;16;232] ->Y8 m' p i=Y8 m p i) ->
parked_banks m' fs=parked_banks m fs.
Proof.
induction fs as[|[p r]tail IH];[reflexivity|intros Same;cbn[parked_banks]].
assert(H:forall i,List.In i[8;16;232] ->Y8 m' p i=Y8 m p i)by(intros;apply(Same p r);cbn;auto).
unfold YaJa,YdbU;rewrite !H by(cbn;auto);rewrite IH;[reflexivity|].
intros u v In;apply(Same u v);now right.
Qed.

Lemma YaP2 {F}(s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t)tail=parked_banks(memory s)tail.
Proof.
intros Nest Keep;apply YgBw;intros p r In i I.
destruct(Ygrh _ _ _ Nest p r In)as(High & _ & End & _).
change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
assert(A:w2n(p+n2w i)%w=w2n p+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold Y8;rewrite Keep;[reflexivity|lia].
Qed.




Import QHv Qcf.
Lemma Yj5R {F}(s:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->Yge s ev ->YtW s ev rec ->
Yh3 s ev ->YaJa(memory s)ev rec tail=true.
Proof.
intros Nest(b & h & c & fp & top & B & H & C & Size & Lim & Floor & Gap & Stack)
(base & cap & top' & B' & C' & T & Order & Side)Space.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-.
unfold Yh3,Ybh in Space;rewrite H,C in Space;cbn in Space.
destruct(Yd8k s root stack ev rec tail b h c top' Nest B H C Gap Side Size Lim Order)as(_ & _ & Paid).
unfold YaJa;apply Bool.andb_true_iff;split;[exact(Paid(proj1 Space))|].
apply N.leb_le;change(scratchStart<=w2n(theWord(Yj s ev 8)));rewrite B;exact Floor.
Qed.
Lemma YgBv {F}(s t:state 64 F)root stack ev rec tail floor:
nested_frames root stack((ev,rec)::tail) ->floor<=w2n ev ->(forall a,floor<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t)((ev,rec)::tail)=parked_banks(memory s)((ev,rec)::tail).
Proof.
intros Nest Low Keep;apply YgBw;intros p r In i I.
assert(High:floor<=w2n p /\YG p).
{ destruct In as[Eq|In];[injection Eq as <- <-;split;[exact Low|exact(proj1(proj1(YaJ _ _ _ Nest)))]|].
destruct(Ygrh _ _ _ Nest p r In);split;[lia|assumption]. }
destruct High as(High & _ & End & _);change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QyZ.

Module Qku.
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
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Definition YRD {F}(start s:state 64 F):=exists ev rec tail root stack,
Yaw s ev rec /\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack /\parked_banks(memory s)tail=true.
Lemma Yftd {F}(start s:state 64 F):YRD start s ->YcHn start s.
Proof. intros(ev & rec & tail & root & stack & S & N & C & L & _);exists ev,rec,tail,root,stack;auto. Qed.

Lemma Ye8g {F}(start s:state 64 F):YmQ s ->YcHn start s ->YRD start s.
Proof.
intros(p & r & E & R & Tag)(ev & rec & tail & root & stack & S & Nest & Ch & Launch).
destruct(proj1 S)as(Ev & Cur & _);unfold YD in Ev;rewrite E in Ev;injection Ev as <-;rewrite R in Cur;injection Cur as <-.
pose proof(Ylb s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
exists p,r,[],root,stack;auto 7.
Qed.

Lemma Ycga {F}(start s:state 64 F):YRD start s ->YRD start(dec_clock s).
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & L & Banks).
destruct(YTB start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp & La).
exists ev,rec,tail,root,stack;split;[exact Live|auto].
Qed.

Theorem Ykac {F}(start s t:state 64 F)k:
mapped s ->YRD start s ->Y7 s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
(YabV s t k ->YRD start t) ->YRD start t.
Proof.
intros M(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks)Arena Run Work Rest.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Ybv1 s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(YTB start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YaP2 s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec,tail,root,stack;auto 7.
Qed.

Lemma Ybcz {F}(start s:state 64 F)child rec parent prev tail:
YRD start s ->YaK s child rec((parent,prev)::tail) ->
YaJa(memory s)parent prev tail=true.
Proof.
intros(ev & r & older & root & stack & Live & Nest & Spill & Launch & Banks)(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold YD in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(Ylb s child rec _ Spill _ C)as Eq;injection Eq as ->;apply Bool.andb_true_iff in Banks;exact(proj1 Banks).
Qed.

Definition YLa {F}(start:state 64 F):=forall lower,
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head x,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->lower+1<=clock x ->YRD start x.

Lemma Yftc {F}(start:state 64 F):YLa start ->YfpM start.
Proof. intros All lower U P head pre At Prefix On Cut;exact(Yftd start pre(All lower U P head pre At Prefix On Cut)). Qed.
End Qku.

Module QWo.
Import QcB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QFR QA3 Qji QMl QdC QJ Qaf Qaa Qaw Qaj Qau Qbj Qa1 Qcy QbE QiV Qjy Qcz QoX Qky Qep QmV Qup Qoq Qdy QbH QbG QlA Qkc Qok Qac QQ Qab QN QT QaZ Qce QjZ QaQ QaN QCC QY QU Qak QaE Qa5 Qag Qah QEy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import Qah7 Qjm Qap QbA QZ QbF Qae QJq QZz QfO QbK Qu9 QjD QoE Qcl QjZ QMl QkD Qm3.
Import Qp2 QbS Qbq.
 
Lemma YerI {F}(start s:state 64 F)lower rec:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->lower<=clock s ->
YaH5 start s rec ->YWP(Y8(memory s)rec 48)(Y8(memory s)rec 56)=true.
Proof.
intros M Base U P Cut(sp & fp & S & Fm & Site).
destruct(Ya6w QG.entry_call start(lower+1)(clock s+1)ltac:(lia)U P)as(U' & P').
destruct(Yj5y start s sp fp M Base U' P' Site)as(End & Al & Order).
unfold Y8;change(YWP(theWord(Yj s rec 48))(theWord(Yj s rec 56))=true).
rewrite S,Fm;change(YWP sp fp=true);unfold YWP;rewrite !andb_true_iff,N.leb_le,Ydwr;auto.
Qed.

Theorem YfVr {F}(start s t:state 64 F)lower root stack child rec parent prev tail:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
lower<=clock s ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->
launch_chain start s root prev stack ->
YD t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
(forall i,List.In i[16;48;56] ->Yj t prev i=Yj s prev i) ->YZm t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _((parent,prev)::tail) |- _ =>
destruct(YaJ _ _ _ H)as((Fr & Gap & Rest) & _)end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:YG child |- _=>destruct H as(Low & _)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold Y8;change(YWP(theWord(Yj t prev 48))(theWord(Yj t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(YerI start s lower prev M Base U P Cut);assumption.
Qed.
End QWo.

Module Qaos.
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
Import QgB Qmo.

Import Qgg Qag QbF.
Import QbME QQ.
Import QbWP.

Import Qmh QcQ Qe4 Qam QbZ QaN Qaa QJ Qac QCC QML.
 
Theorem Ykko {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:
reached root start Ymh s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->
Ya s(strlit "child_mem_mark")fp ->YiE s(strlit "csnap"::Yfw) ->
Ya5N start s sp fp ->evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists entry final out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\
clock t<=clock final /\clock final<=clock entry<=clock s /\globals entry=globals s /\Yiq entry rec parent prev kind msg /\YaH5 start entry rec /\
(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path M Cur(Parent & Prev & Kind & Msg)Mark Mem Keys Launch Run.
assert(Path0:reached Ymh s YbjY s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold Ymh in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(YeE Ymh s s t _ _ _ _ _ ret Path0 Bound)
as(vs & b & ls & sh & v & mid & last & Args & Lookup & _ & Call & Here & Tail & End & _).
pose proof(Yox _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;
destruct(_ <=? 32)in Call;try discriminate Call;injection Call as _ <-.
set(u:=set_var(strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s)))))in *.
assert(Ks:forall off key,List.In(off,key)YHX ->off<104 /\exists x,Ya u key x).
{ intros off key I;cbn[YHX List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with |-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(YfXO Ymh s YHX u last rec ret Here M Cur Ks Tail)
as(entry & final & out & Site & Me & Ge & Fields & Keep & Body & Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->Yj entry rec i=Yj s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with |-Yj _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(YaH _ _ _ _ Site). }
exists entry,final,out;split;[exact(Yn _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(Ya4 _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold Yj in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold Yiq;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p & site & args & Visit & Called & Cut & Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal(@Yx F)End)Last))).
Qed.
End Qaos.

Module QaoB.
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
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QMG QlO Qmh QWo QCC QcW.
Import QeG QhH.
Import QmS QLP Qn1 QmT Qdd QlF QjC Qax Qj5 QLN Qbr Qag Qcl Qdc QdW.
Local Example child_start_cap:
excludes_site YB3 neutral(Yh guestFn_frame_start)=true /\
check_live false(Yh guestFn_frame_start)=true /\YpF(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaoB.

Module Q41.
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
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QMG QlO Qmh QWo QCC QcW.
Import Qaos QML Qgg QaN QbZ.
Import QeG QBe Qwn Qdr Qks QaX QZ Qag Qaw.
Import QaoB QmS Qn1 Qv5 Qd1 Qbr Qbe Qcv Qao Qbv QiU QdW.
Lemma YgHq {F}(en z:state 64 F)a lower rr:
code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yaf rr ->lower<=clock z ->
(forall site f args u body ls rt r t,YFt f=true ->YJ site f args ->
reached prologue en site u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->lower<=clock t ->
memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,Yx t=Yx u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:YdX prologue en P prologue).
{ refine(YxF prologue en P Frame(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||YFt f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(Ydf prologue_reads(@Yaos F)p Q u t r(YN _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(YN _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(Yaos _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya4 _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z(reached_root _ _)eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Q41.

Module QaZ2.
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
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.

Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QMG QlO Qmh QWo QCC QcW.
Import Qaos QML Qgg QaN QbZ.
Import QeG QBe Qwn Qdr Qks QaX QZ Qag Qaw.
Import QaoB QmS Qn1 Qv5 Qd1 Qbr Qbe Qcv Qao Qbv QiU QdW.
Import Q41 QQ.

 
Lemma Yb7c {F}(en z:state 64 F)(P:state 64 F->Prop)lower rr:
code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yaf rr ->lower<=clock z ->
(forall u t,Yx t=Yx u ->P u ->P t) ->P en ->
(forall site f args u body ls rt r t,YFt f=true ->YJ site f args ->
reached prologue en site u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->lower<=clock t ->P u ->
P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:YdX prologue en P prologue).
{ refine(YxF prologue en P Frame(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||YFt f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(Ydf prologue_reads(@Yaos F)p Q u t r(YN _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(YN _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(Yaos _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya4 _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia)Prev).
}
apply(Plan en rr z(reached_root _ _)Init Run);destruct rr;[exact Flow|contradiction].
Qed.

 
Definition YdFA {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,Yx y=Yx x ->mapped y ->Q y.
Lemma YgmS {F}(Q:state 64 F->Prop)u t:Yx t=Yx u ->YdFA Q u ->YdFA Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma YdFB {F}(Q:state 64 F->Prop)x:mapped x ->YdFA Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End QaZ2.

Module Q7H.
Import Base.
Import list.
Import panLang.
Import panSem.
Import QhN Qnp QaL QtL Qbv Qyb Qbe Qcv Qag Ql1 SiteEm Qbr QaV QJ Qaf QN QT Qcr Qao.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb Yoh(callees p))
(invariant_sites Yk6 YgL)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ybd5 {F}(en t:state 64 F)r(frame:heap_assertion):
code en=Yi ->
(forall site s f args body ls rt,
In site(invariant_sites Yk6 YgL) ->
reached YgL en site s ->YJ site f args ->
Yoh f=true ->QJ.entry_call s f args body ls rt ->
forall a,cells frame a ->YnE a s body ls) ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:YdX YgL en P YgL).
{ refine(Ych0 YgL en P Same Yk6 YdMQ
YgL complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(Ydf _(@YgZ F)p Pure s u o
(YN _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:Yoh f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t(reached_root _ _)Own Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Q7H.

Module QY0.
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
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua Qr5 QzU.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S[].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f")then[(1%nat,64)]else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g")then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))]else[].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp[] [] [] [] (bodyof b2R)=true /\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true /\
root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque[b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma YbCx f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem Yciu b0 e0 de dv(s:state 64 F)dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YbCx b0 e0 de dv s dst). Qed.
Theorem Yciv b0 e0 q(s:state 64 F)f args:act isW3(bodyof b2R)start b0 e0 q s ->YJ q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YbCx b0 e0 q s f args). Qed.


End Closed4.
End QY0.

Module Q7o.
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
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua Qr5 QzU QB1.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition isWB f:=isW3 f || bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init")then Some[]else
if bool_decide(f=strlit "fq12_inv")then match args with[d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with[]=>seen
| f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000[] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5[].
Definition nTB:=iter3 30 nSB[].
Definition hasfld f:=match Qh7.params f with(k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with[]=>None|(y,_)::r=>if bool_decide(y=x)then Some n else pidx r x(S n)end.
Definition pnames f:=map fst(Qh7.params f).
Definition wrooms(f:funname):list(varname*N):=
if memb(strlit "out")(pnames f)then[(strlit "out",3)]else if memb(strlit "pt")(pnames f)then[(strlit "pt",3)]
else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):=
(flat_map(fun p=>match pidx(Qh7.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[]end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else
if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r))closed5=true /\
forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque[nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma YbnK:chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YbnJ f:memb f nSB=true ->fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Lemma okH5:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem YbWh b0 e0 de dv(s:state 64 F)dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YbnK HGB okH5 sok5 YbnJ b0 e0 de dv s dst). Qed.
Theorem YaGg b0 e0 q(s:state 64 F)f args:act isWB(bodyof r)start b0 e0 q s ->YJ q f args ->isWB f=true ->
exists ie rs,iok ie s /\wreqB f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YbnK HGB okH5 sok5 YbnJ b0 e0 q s f args). Qed.


End Closed5.
End Q7o.

Module Qaaj.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qua Qhn QvK Qh7 QGt Qnp Qpj ShaEffect RmdEffect QxL Qx4 QGH QeV Qd7 QAP QEh QFa QFI QtL Qap Ql5 QG QJ Qao Qaf QN QT QQ Qae Qad Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3 := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>YxO f || memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>YboY isW3
(Qhn.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases f:isW3 f=true ->
YxO f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YqT in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YqT;exact Other.
- apply YqT in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->Yoh r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yjb1 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv2 isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y67 isW3 wreq3 spT3 _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)Yql(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YbDq r Batch)b be de dv s dst v At Raw Address Value).
- exact(Ycir r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YbEg r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Ybzu s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(Ycit r scratchStart en Batch(proj1 Map)Yql
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(Ycis r scratchStart en Batch(proj1 Map)Yql
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YbTn isW3(Qhn.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qaaj.

Module Qaak.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qhn Qua QY0 QvK Qh7 QzU QGt Qnp Qpj QAP QFa QFI QtL Qap QG QJ Qao Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>YQd isW1
(Qhn.bodyof r)(rootS r)YxO)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
YQd isW3
(Qhn.bodyof b2R)b2S YxO=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->Yoh r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YjbP input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv2 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _[]scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)Yql(N.le_refl _)Heap(Ya20 r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ya21 r Batch)).
- exact(Yciy r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en
(rootS r)YxO b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YciA r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(Ybzu s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem Yjb7 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site b2R args ->
QJ.entry_call caller b2R args(Qhn.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
YnE a caller(Qhn.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yoh b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller b2R args
(Qhn.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv2 isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qhn.bodyof b2R)en
[] [] (proj1 Map)Yql(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YbCx).
- exact(Yciu scratchStart en(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW3(Qhn.bodyof b2R)en
b2S YxO b be p s f actual(proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(YBm caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Yciv scratchStart en(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Ybzu s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qaak.

Module QbJJ.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qhn Qyq QvK Qh7 QGt QHp Qnp QFI QlG Qan Qjr QbY Qrn Qff Qee Qa0 Qah QJ Qaf Qao QG QN QT QQ QaL.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition YgPD(args:list(exp 64)):bool:=
match nth_error args 1 with
|Some(Const size)=>bool_decide(size=n2w 64)
|_=>false
end.

Local Example signature_keccak_arguments:
forallb(fun r=>YboY isW1(Qhn.bodyof r)(rootS r)
(strlit "keccak256")YgPD)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example signature_keccak_keys:
forallb(fun r=>keeps_key(strlit "keccak_st")YRw(Qhn.bodyof r) &&
keeps_key(strlit "keccak_pad")YRw(Qhn.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example observed_keccak_decl:
FLOOKUP Yi(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],
(Yh guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->Yoh r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.

Local Opaque Yi.

Theorem YcpC input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
forall b entry p s actual bd actual_ls actual_rt ret t,
act isW1(Qhn.bodyof r)en b entry p s ->
YJ p(strlit "keccak256")actual ->
QJ.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->
evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t
At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Enter)
as(Map & Rooms & _ & _ & Alloc).
assert(Code:code en=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(Yjv isW1 _ _ _ _ _ _ At)as Path.
pose proof(YN _ _ Code _ _ Path)as SiteCode.
destruct(YbEf r scratchStart en Batch Code Hd(N.le_refl _)Alloc Rooms
b entry p s(strlit "keccak256")actual At Call eq_refl)as(rs & Need & Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(YbTn isW1(Qhn.bodyof r)en(rootS r)
(strlit "keccak256")YgPD b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as <-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(Ydi s(strlit "keccak256")[source;Const(n2w 64);dest]
bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(out & -> & EvalOut & Out).
destruct(Ydi s(strlit "keccak256")[source;Const(n2w 64);dest]
_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(n & _ & EvalLen & Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as <-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(Ya5h input ctxt initial k site caller Decls Visit Mark)
as(_ & StatePtr & PadPtr & AlignState & AlignPad & StateRoom & PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState & KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState & ClosedPad).
pose proof(proj2(Yam _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(Yam _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n YF<=scratchStart)by(vm_compute;discriminate).
assert(Fits:YxZ frame Yc3 Yc2 out).
{ repeat split;intros a Cell[Hit _];specialize(Above a Cell);lia. }
exact(YgeN(set_locals als(dec_clock s))t
Yc3 Yc2 out 64 ret SiteCode StateAt PadAt Out Len
ltac:(vm_compute;reflexivity)AlignState AlignPad ltac:(lia)ltac:(lia)ltac:(lia)
Return frame Fits Own).
Qed.
End QbJJ.

Module Qaal.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qyq Qhn QvK Qh7 QGt Qnp Qpj QAP QFa QFI QtL Qap QbJJ QtW Qcr Qax Qaa QeV Qd7 QG QJ Qao Qaf QN QT QQ QaL Ql5 QbU Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(YaE byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=YxO f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>YQd isW1(Qhn.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->Yoh r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YjbV input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv2 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)Yql(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(YbDp r Batch)).
- exact(Ycip r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en(rootS r)
signature_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YbEf r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(Ybzu s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(YEA s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(Yi5 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qhn.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(Yc2b caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YWe.
pose proof(Yciq r scratchStart en Batch(proj1 Map)Yql
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(Yeh _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcG s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(Yij a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yij a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YcpC input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(Yij a(memory s a))Fits Own).
Qed.
End Qaal.

Module QcFC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QAz QaJ Qak QaB QbY Qae QaS Qpj Qh7 Qah ProtectedGlobal Qpw QN QT QJ QqC.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ydkh(g:fmap mlstring(panSem.v 64)):Prop:=
exists gamma exponents,
FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\
FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\
gamma<>n2w 0 /\w2n gamma+384<=scratchStart /\w2n exponents+352<=scratchStart.

Definition Ya2u {F}(s:state 64 F):Prop:=Ydkh(globals s).
Definition YbUT:=[strlit "bn_gamma";strlit "bn_expw"].

Definition Yed7:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].

Local Abbreviation bn_initializer:=(Yh guestFn_bn254_init).
Local Definition Yed4:exp 64:=
Cmp NotEqual(Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition YbUU:prog 64:=If Yed4(panLang.Return(Const(n2w 0)))panLang.Skip.

Local Definition YdhF key left right:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition YeIc:=YdhF(strlit "bn_gamma")6 64.
Local Definition YeIa:=YdhF(strlit "bn_expw")44 8.
Local Definition Ydhk:prog 64:=
match bn_initializer with Seq _(Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition Yer2:=after_stores 12 Ydhk.
Local Definition Ydhh:prog 64:=
match Yer2 with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:
bn_initializer=Seq YbUU(Seq YeIc Ydhk) /\
Yer2=Seq YeIa Ydhh.
Proof. split;reflexivity. Qed.

Local Lemma Yf2O {F}(s:state 64 F)gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->
eval s Yed4=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold Yed4;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=
Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.

Local Lemma Ygkh {F}(s:state 64 F)gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(YbUU,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn YbUU);cbn[YbUU evaluate_body].
rewrite(Yf2O s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test;
[apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.

Theorem Yjcn {F}(s:state 64 F)gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(Ygkh s gamma Pointer Nonzero);reflexivity.
Qed.

Local Lemma Yg0j {F}(s:state 64 F)key e n:
eval s e=Some(ValWord(n2w n)) ->
evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=
evaluate(Yk2 key n,s).
Proof.
intro Exact;unfold Yk2.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.

Local Lemma Ykea {F} n p(s t:state 64 F)ret:
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en,globals en=globals s /\code en=code s /\
evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Tail).
destruct(IH _ _ Tail)as(en & Globals & Code & Rest).
exists en;split;[rewrite Globals;exact(proj2(Ybi _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.

Theorem YhMS {F}(s t:state 64 F)hp ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
sourceBase<=w2n hp<=w2n Yy ->
evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->
Ya2u t.
Proof.
intros Code Zero Heap(Low & High)Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn YbUU)in Run;cbn[YbUU evaluate_body]in Run.
rewrite(Yf2O s(n2w 0)Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(YaB YeIc Ydhk s t ret eq_refl Run)as(u & GAllocate & Gamma).
unfold YeIc,YdhF in GAllocate;
rewrite(Yg0j s(strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)])384 eq_refl)in GAllocate.
destruct(Yr6 s u(strlit "bn_gamma")384 hp Code Heap High
ltac:(vm_compute;reflexivity)GAllocate)as(Grow & NextLimit & _ & GGlobals).
set(next:=Yaa hp(n2w 384))in *.
destruct(Ykea 12 Ydhk u t ret Gamma)as(v & Before & CodeBefore & Exp).
change(evaluate(Yer2,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(YaB YeIa Ydhh v t ret eq_refl Exp)as(w & EAllocate & End).
unfold YeIa,YdhF in EAllocate;
rewrite(Yg0j v(strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)])352 eq_refl)in EAllocate.
assert(Cv:code v=Yi).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(Yr6 v w(strlit "bn_expw")352 next Cv NextHeap NextLimit
ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom & ExpLimit & _ & ExpGlobals).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(Yao _ _(Ycta _) (Ydhh,w)Cw
ltac:(vm_compute;reflexivity)_ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(Yao _ _(Ycta _) (Ydhh,w)Cw
ltac:(vm_compute;reflexivity)_ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n Yy)with scratchStart in *.
split.
+ intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+ exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.

Lemma YhM2 {F}(s:state 64 F)p t:
Ya2u s ->child_run bn_initializer s p t ->
Yagw YbUT p /\Ya2u t.
Proof.
intros Live Step;pose proof Live as(gamma & exponents & G & E & NZ & B & C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(YbUU,s)=(None,_)|-_=>
rewrite(Ygkh s gamma G NZ)in Run;discriminate Run end.
Qed.
End QcFC.

Module Qdqe.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qah QqC Qbw Qcu QJ Qao Qaf QN Qa3.

Open Scope N_scope.

Section GuardedGlobals.
Context {F : Type} (keys : list mlstring) (valid : fmap mlstring(panSem.v 64) -> Prop).
Hypothesis agrees : forall g h,
(forall k,List.In k keys -> FLOOKUP h k = FLOOKUP g k) -> valid g -> valid h.

Variable guarded : prog 64 -> Prop.
Hypothesis YcSb : forall p(s : state 64 F),
guarded p -> YVZ valid 0 p s.
Hypothesis guarded_child : forall p(s : state 64 F)q u,
guarded p -> valid(globals s) -> child_run p s q u ->
Yagw keys q /\ valid(globals u).
Hypothesis checked_entry : forall(s : state 64 F)f args body ls rt,
code s=Yi -> QJ.entry_call s f args body ls rt ->
guarded body \/ Yagw keys body.

Local Definition screened p := guarded p \/ Yagw keys p.
Local Opaque evaluate Yi.

Local Lemma YhZ4 p(s : state 64 F)q u :
Yagw keys p -> lchild p s q u -> Yagw keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.

Local Lemma checked_child p(s : state 64 F)q u :
code s=Yi -> Yagw keys p -> child_run p s q u -> screened q.
Proof.
intros Code Check Step.
destruct(YaGf p s q u Step)as[Local|(f & args & ls & rt & _ & Entry & ->)].
- right;exact(YhZ4 p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.

Local Lemma Yk4i(x : prog 64 * state 64 F) :
code(snd x)=Yi -> screened(fst x) -> YVZ valid 0(fst x) (snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code[Guard|Check];[exact(YcSb p s Guard)|].
refine(YbZW keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=Yi).
{ exact(YN p s Code q u(reached_child _ _ _ _ _ _(reached_root p s)Step)). }
exact(IH(q,u)(YLd _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.

Theorem YiYM root(start : state 64 F) :
code start=Yi -> Yagw keys root -> valid(globals start) ->
forall p s,reached root start p s -> valid(globals s).
Proof.
intros Code Check First p s Route.
assert(Each : screened p /\ valid(globals s)).
{ induction Route as[|a en b out Route[Safe Live]Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+ destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+ assert(Ce:code en=Yi)by exact(YN _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->YVZ valid 0 q u).
{ intros q u Edge.
pose proof(YN _ _ Code _ _(reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(Yk4i(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
* exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)Live).
* exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2
ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)Live).
* exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live).
* exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End Qdqe.

Module QbGq.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcFC Qdqe QqC Qah QnV QN QT QJ Qaf QpR Qnp QiM Qs0 Qjv QbP Qaw Qae QQ Qbi QcS QoM Qav Qam Qau QG Qaj Qaa Qh7 Qpj.

Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation init_body := (Yh guestFn_bn254_init).
Local Definition YcJo := strlit "bn254_init".

Local Definition YcLe p :=
keeps_key(strlit "bn_gamma") (fun _=>true)p &&
keeps_key(strlit "bn_expw") (fun _=>true)p.
Local Definition YfCQ(e:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst e=YcJo) || YcLe(fst(snd(snd e))).
Local Example bn_entries_checked:
forallb YfCQ(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:
FLOOKUP Yi YcJo=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Local Lemma YfCR p:YcLe p=true ->Yagw YbUT p.
Proof.
unfold YcLe,YbUT;rewrite andb_true_iff;intros[A B]k[<-|[<-|[]]];assumption.
Qed.

Local Lemma YhM1 {F}(s:state 64 F)f args body ls rt:
code s=Yi -> QJ.entry_call s f args body ls rt ->
body=init_body \/Yagw YbUT body.
Proof.
intros Code(vs & Args & Lookup & Tick).
destruct(bool_decide(f=YcJo))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(Yai _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _
(QnV.guest_table_in _ _ Decl))as Check.
unfold YfCQ in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(YfCR _ Check).
Qed.

Local Lemma YhMT g h:
(forall k,In k YbUT ->FLOOKUP h k=FLOOKUP g k) ->
Ydkh g ->Ydkh h.
Proof.
intros Same(gamma & exponents & G & E & NZ & B & C).
exists gamma,exponents;rewrite(Same(strlit "bn_gamma")),(Same(strlit "bn_expw"))by(cbn[YbUT In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.

Lemma Yed6 {F}(s:state 64 F):
Ya2u s ->
evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma & exponents & G & E & NZ & B & C).
exact(Yjcn s gamma G NZ).
Qed.

Theorem YhM7 {F} p(s:state 64 F):
code s=Yi ->YcLe p=true ->Ya2u s ->
forall q t,reached p s q t ->Ya2u t.
Proof.
intros Code Check First.
refine(YiYM YbUT Ydkh YhMT
(fun body=>body=init_body)_ _ YhM1 p s Code(YfCR _ Check)First).
- intros body en -> r out Run _ _ Live.
rewrite(Yed6 en Live)in Run;injection Run as <- <-;exact Live.
- intros body en q out -> Live Step;exact(YhM2 en q out Live Step).
Qed.

Local Definition YcIC := fst(split_sequence 7 YoD).
Local Definition Ydhn := fst(split_sequence 6 YpC).
Local Definition YhMU :prog 64:=panLang.Call(Some(None,None))YcJo[].
Local Definition YcJp := snd(split_sequence 8 YoD).

Local Definition Yfv7 f:=YN5 f && negb(bool_decide(f=YcJo)).
Local Example bn_cold_closed:
forallb(Qah.entry_ok(strlit "bn_gamma")Yfv7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example bn_startup_checked:
init_spine YKP YN5 8 YoD=true /\
arena_check Yye Ydhn=true /\
keeps_key(strlit "bn_gamma")Yfv7 YcIC=true /\
YcLe YcJp=true /\
declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque YcIC Ydhn YcJp.

Local Lemma YeLI {F} a b(s t:state 64 F):
evaluate(Seq a b,s)=(None,t) ->
exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.

Local Transparent YcIC Ydhn.
Local Lemma YkRa {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
evaluate(fst(split_sequence 8 YoD),s)=(None,t) ->
Ya2u t.
Proof.
intros Map Base Zero Boot.
pose proof(Ydah 7(fst(split_sequence 8 YoD))s)as Split.
change(evaluate(fst(split_sequence 8 YoD),s)=
evaluate(Seq YcIC(Seq YhMU panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(YeLI _ _ _ _ Boot)as(en & Prefix & Rest).
destruct(YeLI _ _ _ _ Rest)as(done & Init & End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as <-.
pose proof(YP _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_ & ArenaCheck & KeepGamma & _ & _).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(Yao _ _ bn_cold_closed(YcIC,s) (proj1 Map)KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:Y7 en).
{ change(evaluate(Seq Yf2 Ydhn,s)=(None,en))in Prefix.
destruct(YeLI _ _ _ _ Prefix)as(mid & Mem & Tail).
exact(YvL Yye YHz _ ArenaCheck
mid en None(YP _ _ _ _ Mem Map)(Yyi s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp & fp & sp & (Heap & _ & _) & (Low & High & _)).
destruct(YbI _ _ _ _ _ Init Logic.I)
as(vs & body & ls & sh & value & out & Args & Lookup & Return & _ & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 At)bn_init_decl Lookup)as ->.
exact(YhMS(set_locals ls(dec_clock en))out hp value
(proj1 At)Gamma Heap(conj Low High)Return).
Qed.

Local Transparent Yi YcJp.
Theorem Ya5d input ctxt initial k site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YKP site=true ->
forall p t,reached site caller p t ->Ya2u t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ Decls).
destruct bn_startup_checked as(Spine & _ & _ & Safe & CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(Ybqb(strlit "bn_gamma")(n2w 0)guestAst _ initial false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & used & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs & Args & Lookup & Tick);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(YahO YKP YN5 8 YoD main site caller
(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)
as(ready & Boot & At).
change(reached YcJp ready site caller)in At.
pose proof(YkRa main ready Map Base Zero Boot)as Rooms.
pose proof(YP _ _ _ _ Boot(Map:mapped main))as Ready.
exact(YhM7 YcJp ready(proj1 Ready)Safe Rooms p t
(Yn _ _ _ _ _ _ At Tail)).
Qed.

Lemma bn_workspace_okG {F}(s:state 64 F):
Ya2u s ->okG scratchStart Yed7 s.
Proof.
intros(gamma & exponents & G & E & NZ & B & C)key size ptr Member Bind.
cbn[Yed7 In]in Member;destruct Member as[Eq|[Eq|[]]];
injection Eq as <- <-.
- rewrite G in Bind;injection Bind as <-;exact B.
- rewrite E in Bind;injection Bind as <-;exact C.
Qed.
End QbGq.

Module Qb20.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QcFC QbGq Q7o QGt Qnp Qpj Qh7 Qhn QG QJ Qaf Qao QN QT Qaa QQ Qae Qad Qcr.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma batch5_portable r:In r closed5 ->Yoh r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Local Example batch5_keeps_statics:
forallb(fun r=>root_keeps(Qhn.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yb1d input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en /\
(forall y sh args0 tail s,reached(Qhn.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,Yo s hp /\w2n hp<=scratchStart) /\
(forall p s,reached(Qhn.bodyof r)en p s ->
Ya2u s /\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply Yn;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(Ya5d input ctxt initial k site caller Decls Visit Mark p s FromCaller)
as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart(Qhn.bodyof r)en(proj1 Map)
(proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++Yed7)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.

Theorem Yb1g input ctxt initial k site caller p s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YKP site=true ->
reached site caller p s ->YJ p(strlit "bn254_init")args ->
code s=Yi ->QJ.entry_call s(strlit "bn254_init")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(Ya5d input ctxt initial k site caller
Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qcr.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(Yh guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(Yed6 _ Warm)in Run;injection Run as <- <-;reflexivity.
Qed.
End Qb20.

Module Q9U.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q7o Qhn Qua QvK Qh7 QB1 Qb20 Qnp QAP QEh QFa QFI QlG QtL Qap QG QJ Qao Qaf QN QT Qaa QQ Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=YxO f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>YQd isWB
(Qhn.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->Yoh r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yql:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi -> QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
YnE a s body ls.

Theorem Yjcd input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qhn.bodyof r)en p s ->
YJ p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(Yb1d input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qhn.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(Ycv2 isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(Qhn.bodyof r)en[] [] (proj1 Map)Yql(N.le_refl _)Heap
(YbnK r Batch)Room(okH5 _ _)(sok5 _)(YbnJ)).
- exact(YbWh r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isWB(Qhn.bodyof r)en nSB
pairing_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YaGg r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Ybzu s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(Yb1g input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(YaGg r scratchStart en Batch(proj1 Map)Yql(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydi s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Q9U.

Module Qch6.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa7T QAb Qaw QQ QU QN QT Qcpl QadL QY Qeq.

Open Scope N_scope.
Local Opaque evaluate.

Definition YbL9 {F}(s:state 64 F)key:Prop:=
exists base,Ya s key base /\Yb6w base.




Theorem YkaX {F}(s t:state 64 F)dst shift degree ret a:
code s=Yi ->
Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->
Ya s(strlit "db")(n2w degree) ->shift+degree<13 ->
w2n dst+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(YfwY s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold YaCK;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite YvO in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.

Import QaAv QaAY QaY QaP QaJ QfZ Qbe Qcv Qag Qbc QaC.

Local Ltac array_name := cbn[YOO map In];auto 8.

Theorem YkU0 {F}(s t:state 64 F):
code s=Yi ->
(forall key,In key YOO ->YbL9 s key) ->
evaluate(YaKs,s)=(None,t) ->
forall key,In key YOO ->YbL9 t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a & R0 & A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b & R1 & B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x & S0 & X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y & S1 & Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp & Tmp & T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_ & Bound & _);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydt3 s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)
as(R0' & R1' & S0' & S1' & Tmp' & _).
assert(Q':Ya t(strlit "q")q).
{ unfold Ya;rewrite(Ybl(strlit "q")YaKs eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[YOO map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.

Theorem YkUZ {F}(s t:state 64 F)tmp a:
code s=Yi ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(YaKs,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(Ya3 _ _ _ _ Run)as(v & Copy & Decl).
destruct(YdH _ _ _ _ _ _ Decl)as(j & z & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(Ya3 _ _ _ _ Tail)as(u & Loop & Swap).
destruct(QfZ.copy_call_range s v
(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416
Code Tmp eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)
Copy)as(Locals & Copied).
assert(TmpStart:Ya entry(strlit "tmp")tmp).
{ unfold entry,Ya;cbn[set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(Ydf _(@YgZ F)
YeRU eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->YaCK tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite YvO in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(Yhl4 entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End Qch6.

Module QcXV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa7T QoM Qh7 QvK QU QT QN Qcr Qch6 Qax QtL QFa QfI QlG QCg QJ Ql1 SiteEm Ql5 Qbw.

Open Scope N_scope.
Local Opaque evaluate.

Definition Ya5t:=fst(split_sequence 9 YajV).
Definition YgcU :=
match snd(split_sequence 9 YajV)with Seq p _=>p|_=>panLang.Skip end.
Definition YcpV :=
match snd(split_sequence 9 YajV)with Seq _ p=>p|_=>panLang.Skip end.

Lemma YjiM {F}(s:state 64 F):
evaluate(YajV,s)=
evaluate(Seq Ya5t(Seq YgcU YcpV),s).
Proof. exact(Ydah 9 YajV s). Qed.

Local Definition YdBz:renv:=(strlit "d",384)::map(fun x=>(x,416))YOO.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition YbL3 f args :=
if arithmetic_function 20 f then Some[]else wreq1 f args.
Local Definition YgC3 f:bool:=arithmetic_function 20 f ||
memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition YjPo f:=negb(bool_decide(f=strlit "alloc")).
Local Definition YgrA p:bool:=
match p with Store dst _=>match Yi5 dst with Some _=>false|None=>true end|_=>true end.

Local Definition Yc1J p:bool:=
chk summarized YbL3 no_span ordinary[] []YdBz[]p &&
forallb YgC3(Qcr.callees p) &&
forallb YjPo(Qcr.callees p) &&
forallb(fun q=>Ya4H q && YgrA q)(Qcr.subs p) &&
YoO p.
Local Example inverse_prefix_checked:Yc1J Ya5t=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:Yc1J YcpV=true.
Proof. vm_compute;reflexivity. Qed.

Import Qa3 QdP Qao Qaf QEh QbU Qag.

Local Opaque Yi Ya5t YcpV.

Local Lemma Yj9m {F}(s:state 64 F)out:
(forall key,In key YOO ->YbL9 s key) ->
Ya s(strlit "d")out ->w2n out+384<=scratchStart ->
okH scratchStart YdBz s.
Proof.
intros Rooms D Output key size ptr[Item|Item]Read.
- injection Item as <- <-;unfold Ya in D;rewrite D in Read;injection Read as <-;exact Output.
- apply in_map_iff in Item as(name & Eq & Member).
injection Eq as <- <-.
destruct(Rooms name Member)as(base & Has & _ & Fits & _).
unfold Ya in Has;rewrite Has in Read;injection Read as <-;exact Fits.
Qed.

Local Example Yql:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YhZU {F} root(start:state 64 F)a:
code start=Yi ->Yc1J root=true ->
okH scratchStart YdBz start ->scratchStart<=w2n a ->
YbVF a root start.
Proof.
intros Code Check Input Above.
unfold Yc1J in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body & Calls) & NoAlloc) & Sites) & Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof Yql;lia).
assert(Alloc:forall y sh args tail s,
lreach root start(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(YI6 root(DecCall y sh(strlit "alloc")args tail)
(strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok[]start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->
exists se env ix,chk summarized YbL3 no_span ordinary[]se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(Ydm6 summarized YbL3 no_span ordinary[]scratchStart root start
Code Hd(N.le_refl _)Alloc Globals[]YdBz[]p s
Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,
lreach root start(fst x)(snd x) ->YbVF a(fst x)(snd x)).
{ induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=Yi)by exact(YcV root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers & Ordinary).
destruct(ReachedCheck p s At)as(se & env & ix & Valid & Room & Indices & Shapes).
refine(YdSA a p s
(Y0a _ _ _ _ Code Writes(Yac _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+ intros dst v Address Value.
cbn[YgrA]in Ordinary;destruct(Yi5 e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply YWe.
exact(N.le_trans _ _ _
(Yd0h summarized YbL3 no_span ordinary[]scratchStart se env ix e e0
s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(Yee5 summarized YbL3 no_span ordinary[]scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(YLd _ _ _ _(YwQ _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(YI6 _ _ _ _ Member Here))as Known.
unfold YgC3 in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+ intros r t Eval _.
destruct Entry as(vs & Args & Lookup & Tick);rewrite Cs in Lookup.
pose proof(@YsA F 20 f Arithmetic vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+ change(memb f(map strlit["memzero";"memcpy";"heap_release"])=true)in Known;apply YqT in Known.
destruct(Yd4V summarized YbL3 no_span ordinary[]scratchStart env ix f args s
Hd(Ychu summarized YbL3 no_span ordinary[]se env ix p f args Valid Here)
eq_refl Room Indices(Globals _ _ At))as(rs & Need & Fits).
unfold YbL3 in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
* apply(YEA s _ args body ls rt a Cs Entry).
exact(Ybo3 s args body ls rt scratchStart rs Cs Entry
Need Fits Yql a Above).
* apply(YEA s _ args body ls rt a Cs Entry).
exact(Ybo2 s args body ls rt scratchStart rs Cs Entry
Need Fits Yql a Above).
* intros r t Eval _.
exact(Yani s t(strlit "heap_release")args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.

Theorem YgcQ {F} p(s:state 64 F)out a:
p=Ya5t \/p=YcpV ->
code s=Yi ->
(forall key,In key YOO ->YbL9 s key) ->
Ya s(strlit "d")out ->w2n out+384<=scratchStart ->
scratchStart<=w2n a ->
YbVF a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:Yc1J p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(YhZU p s a Code Check(Yj9m s out Rooms D Out)Above).
Qed.
End QcXV.

Module Qdqf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters SourceSemantics.
Import QYr QaxK QYq QaC QaY QeT Qaiy QaDf QfI Qcv Qag Qvj QaJ QU QT QN Qeq QaFx Qch6 Qa7T QAb QQ QaP Qg1 QYg QYp QadL QcE Qa7 QaSe.
Import extra.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YgVb {F} name sh f es p(s t:state 64 F)r:
resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->
exists vs b ls rt val z u,
extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\
t=YcP s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];
try solve[intros[= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros[= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.

Local Lemma YklS v : shape_of v=YgM -> exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=YgM)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.

Local Lemma YkoT {F}(s t:state 64 F)q d n cf x a:
Ya s(strlit "q")q ->Ya s(strlit "d0")(n2w d) ->
Ya s(strlit "d1")(n2w n) ->n<=d<13 ->
FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->
w2n q+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Store YaDj(Var Local(strlit "cf")),s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Q D Nn Bound V(w0 & w1 & w2 & w3 & -> & Num)Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaDj=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[YaDj Ydr0 eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=
Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(Ycb2 s t YaDj(Var Local(strlit "cf"))
q(32*(d-n))w0 w1 w2 w3 At V StoreRun a).
assert(Apart:YaCK q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite YvO in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite <-N.add_assoc.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.

Local Lemma YhEl {F}(s t:state 64 F)base:
code s=Yi ->Ya s(strlit "r0")base ->YxS s base ->
evaluate(YbdH(strlit "r0"),s)=(None,t) ->
exists fuel,YbFU t base fuel.
Proof.
intros Code Base Access Run.
destruct(YcHR s t _ base Code Base Access Run)as(v & Locals & Mem & Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> & _)|(d & D & -> & _ & Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold YT8,YsR in *;rewrite Mem;exact Above.
Qed.

Theorem YixF {F}(s t:state 64 F)dst src qb d n a:
mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->
Ya s(strlit "d1")(n2w n) ->n<=d<13 ->
Yb6w dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(division_iteration,s)=(None,t) ->
memory t a=memory s a /\exists fuel,YbFU t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(YdH _ _ _ _ _ _ Run)as(top & lead & _ & Bind & ->).
set(st:=set_var(strlit "top")top s)in *.
destruct(YgVb _ _ _ _ _ _ _ None Logic.I Bind)
as(vs & body & ls & rt & cf & z & finish & Args & Lookup & Mul & Shape & Tail & ->).
destruct(YklS cf Shape)as(x & Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Lookup
(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(Ya3 _ _ _ _ Tail)as(mid & StoreRun & Rest).
assert(Locals:Ya sc(strlit "q")qb /\Ya sc(strlit "d0")(n2w d) /\
Ya sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc & Dc & Nc & Cf).
pose proof(YkoT sc mid qb d n cf x a Qc Dc Nc Degree Cf Number
Qroom Above StoreRun)as StoreMemory.
destruct(QaJ.Ybi _ _ _ _ StoreRun)as(Lm & _).
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:Ya mid(strlit "r0")dst /\Ya mid(strlit "r1")src /\
Ya mid(strlit "d0")(n2w d) /\Ya mid(strlit "d1")(n2w n) /\
Yn4 mid(strlit "cf")x).
{ unfold Ya,Yn4;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0 & M1 & Md & Mn & Mx).
destruct(Ya3 _ _ _ _ Rest)as(u & Reduce & Scan).
destruct(Yd0w mid u dst src d n x Cm M0 M1 Md Mn(proj1 Degree)Mx Reduce)
as(en & last & ret & SubArgs & Db & EnMem & Sub & UMem & UL).
destruct SubArgs as(EnCode & EnDst & _ & Sh & _).
pose proof(YkaX en last dst(d-n)n ret a EnCode EnDst Sh Db
ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:Ya u(strlit "r0")dst)by(unfold Ya;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(YP _ _ _ _ Reduce(YP _ _ _ _ StoreRun
(YP _ _ _ _ Mul Map))). }
pose proof(YeRT u dst Um Room)as Access.
destruct(YhEl u finish dst(proj1 Um)U0 Access Scan)as(fuel & Index).
destruct(YcHR u finish _ dst(proj1 Um)U0 Access Scan)as(_ & _ & Scanned & _).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree & Cap & Rank & Word & TailZero)].
+ left;destruct Neg as(-> & Word);split;[reflexivity|].
apply YcI;[discriminate|apply YcI;[discriminate|exact Word]].
+ right;exists degree;repeat split;try assumption.
apply YcI;[discriminate|apply YcI;[discriminate|exact Word]].
Qed.

Import Ql1.

Lemma YgXl {F} g body P(s t:state 64 F)a:
(forall(u v:state 64 F)flag r,
P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(body,dec_clock u)=(r,v) ->
resumes r ->P v /\memory v a=memory u a) ->
P s ->evaluate(While g body,s)=(None,t) ->
P t /\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as <-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as <-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next & Mem).
all:rewrite <-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.

Lemma YixH {F}(s t:state 64 F):
(forall key,In key YOO ->YbL9 s key) ->
evaluate(While YO4 division_iteration,s)=(None,t) ->
forall key,In key YOO ->YbL9 t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base & Bound & Span).
assert(Check:framed key(While YO4 division_iteration)=true).
{ cbn[YOO map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
reflexivity. }
exists base;split;[|exact Span].
unfold Ya in *;rewrite(Ybl key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.


Definition Ybd8 {F}(s:state 64 F):Prop:=
Ya s(strlit "d0")(n2w 0-n2w 1)%w \/
exists d,d<13 /\Ya s(strlit "d0")(n2w d).

Local Lemma Yixx {F}(s:state 64 F)n flag:
n<13 ->Ybd8 s ->Ya s(strlit "d1")(n2w n) ->
eval s YO4=Some(ValWord flag) ->flag<>n2w 0 ->
exists d,n<=d<13 /\Ya s(strlit "d0")(n2w d).
Proof.
intros N[Neg|(d & D & Word)]Nn Guard Nonzero.
- rewrite(Ye6j s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(YdX7 s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.

Local Lemma YixE {F}(s:state 64 F)dst fuel:
YbFU s dst fuel ->Ybd8 s.
Proof. intros[(_ & Word)|(d & D & _ & Word & _)];[left;exact Word|right;exists d;auto]. Qed.

Theorem YixI {F}(s t:state 64 F)dst src qb n a:
mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "q")qb ->Ya s(strlit "d1")(n2w n) ->
n<13 ->Ybd8 s ->Yb6w dst ->
w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(While YO4 division_iteration,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u /\Ya u(strlit "r0")dst /\
Ya u(strlit "r1")src /\Ya u(strlit "q")qb /\
Ya u(strlit "d1")(n2w n) /\Ybd8 u).
refine(proj2(YgXl _ _ P s t a _(conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r(M & Dr & Sr & Qr & Nr & I)G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;
exact(False_rect _(Yih division_iteration eq_refl(dec_clock u)v _ Body)). }
subst r.
destruct(Yixx u n flag N I Nr G Active)as(d & Degree & D).
destruct(YixF(dec_clock u)v dst src qb d n a
M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem & (fuel & New)).
refine(conj(conj(YP _ _ _ _ Body M)_)Mem).
unfold Ya in *;repeat split;try exact(YixE v dst fuel New);
match goal with |-FLOOKUP _ ?key=_=>
rewrite(Ybl key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End Qdqf.

Module Qdqg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa41 QayZ QaNK QaSf Qbjf QbkO QaAv Qdqf Qch6 QcXV Qa7T QAb QYr QO4 QaP QU QN QT QQ QYq QaC QaY QhI QeT QfI QcB6 Qag Qcv QbU QaJ QYg Qav.
Import extra.

Open Scope N_scope.
Local Opaque evaluate.

Definition Y3E {F}(s:state 64 F)out:Prop:=
Ya s(strlit "d")out /\forall key,In key YOO ->YbL9 s key.
Local Definition YcUM key:=key=strlit "d" \/In key YOO.

Local Ltac array_name:=cbn[YOO map In];auto 8.
Local Definition YeBU key:bool:=
existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::YOO).
Local Lemma YjiF key:YeBU key=false ->~YcUM key.
Proof.
intros Absent Member.
assert(Yes:YeBU key=true).
{ unfold YeBU;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply YjiF;vm_compute;reflexivity.

Local Lemma YeBW {F}(s t:state 64 F)out:
Y3E s out ->
(forall key,YcUM key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
Y3E t out.
Proof.
intros(D & Rooms)Same;split.
- unfold Ya in *;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base & Word & Room).
exists base;split;[|exact Room];unfold Ya in *;rewrite Same by(right;exact Member);exact Word.
Qed.

Local Lemma YeBV {F}(s u:state 64 F)out key value:
~YcUM key ->Y3E s out ->
Y3E(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(YeBW s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Lemma YdBx {F}(s t:state 64 F)out key:
~YcUM key ->Y3E t out ->Y3E(YcP s t key)out.
Proof.
intros Temp Slots;apply(YeBW t _ out Slots);intros k K.
cbn[YcP set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Example degree_decl:
FLOOKUP Yi(strlit "fq_poly_deg")=
Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma YgDQ {F} key src tail(s t:state 64 F)base r:
mapped s ->Ya s src base ->Yb6w base ->resumes r ->
evaluate(YcNL key src tail,s)=(r,t) ->
exists v en finish,YcqJ s base v /\memory en=memory s /\mapped en /\
locals en=locals s |+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=YcP s finish key /\
(forall out,~YcUM key ->Y3E s out ->Y3E en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(YgVb _ _ _ _ _ _ _ r Flow Run)
as(vs & body & ls & rt & val & z & finish & Args & Lookup & Read & _ & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(YeRT s base Map Room)as Access.
pose proof(Ydwa callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst(@YRz F _(YsA 2)
(Yh guestFn_fq_poly_deg)eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(YP _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(YeBV s z out key val Temp Locals).
Qed.

Local Lemma Yin6 {F}(s t:state 64 F)r:
evaluate(Ybqg,s)=(r,t) ->r=None /\t=s \/r=Some panSem.Break /\t=s \/~resumes r.
Proof.
unfold Ybqg;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];
intros[= <- <-];auto.
Qed.

Local Lemma Yh34 {F}(s t:state 64 F)q a:
code s=Yi ->Ya s(strlit "q")q ->Yb6w q ->
scratchStart<=w2n a ->evaluate(YcLv,s)=(None,t) ->
locals t=locals s /\memory t a=memory s a.
Proof.
intros Code Q(_ & Room & Align)Above Run.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(vs & body & ls & rt & val & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as <-.
destruct(Y2T s z 416 q body ls rt val ltac:(vm_compute;reflexivity)
eq_refl Code Look Align ltac:(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.

Local Lemma YkA6 {F}(s t:state 64 F)out n a:
mapped s ->Y3E s out ->Ya s(strlit "d1")(n2w n) ->
n<13 ->Ybd8 s ->scratchStart<=w2n a ->
evaluate(YJr,s)=(None,t) ->
Y3E t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(Ya3 _ _ _ _ Run)as(u & Div & Rot).
destruct Slots as(D & Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst & R0 & Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src & R1 & Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
pose proof(YixI s u dst src q n a Map R0 R1 Q D1 Cap Index Dst
(proj1(proj2 Qroom))Above Div)as Division.
pose proof(YixH s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp & Tmp & TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(YkUZ u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _(YkU0 u t Cu U Rot))(eq_trans Rotation Division)).
unfold Ya in *.
rewrite(Ybl(strlit "d")YaKs eq_refl _ _ _ Rot Logic.I).
rewrite(Ybl(strlit "d") (While YO4 division_iteration)eq_refl _ _ _ Div Logic.I).
exact D.
Qed.

Local Lemma YjiG {F}(s t:state 64 F)out n a:
mapped s ->Y3E s out ->Ya s(strlit "d1")(n2w n) ->
n<13 ->Ybd8 s ->scratchStart<=w2n a ->
evaluate(Ycxv,s)=(None,t) ->
Y3E t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(YdH _ _ _ _ _ _ Run)as(lead & v & _ & Bind & ->).
set(with_lead:=set_var(strlit "lead")lead s)in *.
destruct(Yhj _ _ _ _ _ _ _ Bind)
as(vs & body & ls & rt & inv & z & finish & _ & Lookup & Read & Tail & ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=
Some([(strlit "a",YgM)],(Yh guestFn_fq_inv,YgM))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst(@YRz F _(YsA 9)
(Yh guestFn_fq_inv)inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(MapE:mapped en)by exact(YP _ _ _ _ Read Map).
assert(SlotsE:Y3E en out).
{ refine(YeBV with_lead z out(strlit "linv")inv _ _).
- missing_inverse_key.
- exact(YeBV s s out(strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:Ya en(strlit "d1")(n2w n)).
{ unfold en,with_lead,Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:Ybd8 en).
{ unfold Ybd8,Ya in *;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(YkA6 en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)
as(Final & Rotate).
split.
- apply YdBx;[missing_inverse_key|].
apply YdBx;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Local Lemma Yixn {F}(s t:state 64 F)out n a:
mapped s ->Y3E s out ->Ya s(strlit "d1")(n2w n) ->
n<13 ->scratchStart<=w2n a ->evaluate(YbX6,s)=(None,t) ->
Y3E t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst & Dst & Room).
destruct(YgDQ _ _ _ s t dst None Map Dst Room Logic.I Run)
as(v & en & final & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(Ya3 _ _ _ _ Tail)as(u & Clear & Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q & Q & Qroom).
destruct(Yh34 en u q a(proj1 MapE)Q Qroom Above Clear)as(Lu & Low).
assert(Counter:Ybd8 u).
{ unfold Ybd8,Ya;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> & _)|(d & D & -> & _)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:Ya u(strlit "d1")(n2w n)).
{ unfold Ya in *;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:Y3E u out).
{ apply(YeBW en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(YjiG u final out n a
(YP _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done & Rest).
split;[apply YdBx;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.

Theorem YiDp {F}(s t:state 64 F)r out a:
mapped s ->Y3E s out ->scratchStart<=w2n a ->
evaluate(YDj,s)=(r,t) ->resumes r ->
Y3E t out /\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base & Ptr & Room).
rewrite pass_scan_shape in Run.
destruct(YgDQ _ _ _ s t base r Map Ptr Room Flow Run)
as(v & en & finish & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:Y3E finish out /\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Ybqg,en))as[guard u]eqn:Guard.
destruct(Yin6 en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(YfEI YbX6 eq_refl _ _ Tail)).
- exact(False_rect _(Yc1k _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> & _)|(n & Cap & -> & _)].
+ exact(False_rect _(YewO en en Word Guard)).
+ exact(Yixn en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as <- <-;auto.
- destruct guard;[injection Tail as <- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final & Kept).
split;[apply YdBx;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.

Theorem YiDo {F}(s t:state 64 F)out a:
mapped s ->Y3E s out ->scratchStart<=w2n a ->
evaluate(YLm,s)=(None,t) ->
Y3E t out /\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall(u v:state 64 F)flag r,mapped u /\Y3E u out ->
eval u Ycmg=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(YDj,dec_clock u)=(r,v) ->resumes r ->
(mapped v /\Y3E v out) /\memory v a=memory u a).
{ intros u v flag r(M & Slots)_ _ Body Flow.
destruct(YiDp(dec_clock u)v r out a M Slots Above Body Flow)as(Next & Mem).
exact(conj(conj(YP _ _ _ _ Body M)Next)Mem). }
destruct(YgXl Ycmg YDj
(fun u=>mapped u /\Y3E u out)s t a Step(conj Map Locals)Run)
as((_ & Slots) & Keep);exact(conj Slots Keep).
Qed.
End Qdqg.

Module Qdqh.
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
Import Qa7T QAb Qch6 Qdw QcA Qae QbL QQ QU QN QT QaC.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma YgVE {F} key sh f args tail(s t:state 64 F)ret:
evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->
exists vs body ls rt v z finish,
extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(body,(ls,rt)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\
t=YcP s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.

Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=
Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Definition YcfQ {F}(s:state 64 F)hp i:Prop:=
mapped s /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(YY4 hp i)) /\
YsP(YY4 hp i) /\w2n(YY4 hp i)=w2n hp+416*i.

Local Lemma YhDW {F}(s t:state 64 F)hp i body ls rt val key:
YcfQ s hp i ->
lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let en:=set_var key val(set_locals(locals s)t)in
val=ValWord(YY4 hp i) /\YcfQ en hp(i+1) /\memory en=memory s.
Proof.
intros(Map & Ptr & (Low & High & Align) & Offset)Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(YdY _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(YdK(set_locals ls(dec_clock s))t(n2w 416)val Code Arg Run)
as(old & Old & Room & Fit & Value & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as <-.
pose proof(YjMm(YY4 hp i)Align High)as Next.
change(w2n(Yaa(YY4 hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:Yaa(YY4 hp i)(n2w 416)=YY4 hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,YcHL;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(YP _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(YY4 hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+ split;[rewrite <-Add,Next;lia|split;[rewrite <-Add;exact Fit|]].
rewrite <-Add;unfold Yaa;apply aligned_align.
+ rewrite <-Add,Next,Offset;lia.
Qed.

Local Lemma YhBw {F} names tail hp i(s t:state 64 F)ret:
YcfQ s hp i ->evaluate(Ybnt names tail,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,YcfQ en hp(i+N.of_nat(length names)) /\
locals en=bind_arrays hp i names(locals s) /\memory en=memory s /\
evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(YgVE _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & val & z & last & Args & Lookup & Alloc & Tail & ->).
injection Args as <-.
destruct(YhDW s z hp i body ls rt val key Entry Lookup Alloc)
as(-> & New & Same).
destruct(IH _ _ _ New Tail)as(en & finish & Cursor & Locals & Before & End & After).
exists en,finish;split.
+ change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+ exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.

Theorem YkQz {F}(s t:state 64 F)ret out:
mapped s ->Yf4 s ->Ya s(strlit "d")out ->
evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,
mapped en /\(forall key,In key YOO ->YbL9 en key) /\
Ya en(strlit "d")out /\memory en=memory s /\
evaluate(YajV,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp & Ptr & Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(YgVE _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & mark & z & last & Args & Lookup & Mark & Tail & ->).
injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 Map),YM5 in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold Yh in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Entry:YcfQ start hp 0).
{ unfold YcfQ,YY4;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(YhBw YOO YajV hp 0 start last ret Entry Tail)
as(en & finish & (MapE & _ & (_ & Upper & _) & Offset) & Locals & Before & End & After).
assert(Space:YbIF hp).
{ destruct Bounds as(Low & _ & Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _(conj _(conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx & Item).
exists(YY4 hp(N.of_nat idx));split.
+ exact(Ylc0 en hp _ Locals key idx Item).
+ assert(I:(idx<length YOO)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(YeBX hp(N.of_nat idx)Space ltac:(lia)).
- unfold Ya in *;rewrite Locals.
unfold start;cbn[YOO map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End Qdqh.

Module QaaP.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab.
Import Qa7T Qch6 QcXV Qdqg QaSf Qdqh QcA QQ QfE QiB QG Qau Qaj Qao Qaf Qaa Qh7 QaP QU QN QT Qcw Qav QeV Qd7 QtL QlG QJ.

Open Scope N_scope.
Local Opaque evaluate.

Local Example outer_is_euclid:YgcU=YLm.
Proof. reflexivity. Qed.

Local Example inverse_prefix_preserves_slots:
forallb(fun k=>framed k Ya5t)(strlit "d"::YOO)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_prefix_no_ret:no_return Ya5t=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_outer_no_ret:no_return YLm=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_quiet:Yeu(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_decl:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YjiD input ctxt initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=Yi.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.

Local Opaque Yi Ya5t YcpV YLm.

Local Lemma YgcV {F}(s t:state 64 F)key:
In key(strlit "d"::YOO) ->evaluate(Ya5t,s)=(None,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(Ybl key Ya5t
(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member)_ _ _ Run Logic.I).
Qed.

Theorem YkQG {F}(s t:state 64 F)ret out a:
mapped s ->Yf4 s ->Ya s(strlit "d")out ->
w2n out+384<=scratchStart ->scratchStart<=w2n a ->
evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(YkQz s t ret out Map Arena D Run)
as(en & last & MapE & Rooms & Dx & Before & Tail & Mem).
rewrite YjiM,outer_is_euclid in Tail.
destruct(Ydl _ _ _ _ _
(fun u v w E=>no_return_sound(Ya5t,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)
as(mid & Prefix & LoopPost).
destruct(Ydl _ _ _ _ _
(fun u v w E=>no_return_sound(YLm,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)
as(after & Loop & Post).
assert(Slots:Y3E mid out).
{ split.
- unfold Ya in *;rewrite(YgcV en mid(strlit "d")
(or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base & Bound & Span).
exists base;split;[|exact Span].
unfold Ya in *;rewrite(YgcV en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(YP _ _ _ _ Prefix MapE).
destruct(YiDo mid after out a MapM Slots Above Loop)as((Da & Ra) & Kept).
assert(MapA:mapped after)by exact(YP _ _ _ _ Loop MapM).
pose proof(YgcQ Ya5t en out a(or_introl eq_refl)
(proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(YgcQ YcpV after out a(or_intror eq_refl)
(proj1 MapA)Ra Da Dest Above(Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.

Theorem Yj5F {F}(s:state 64 F)args body ls rt a:
mapped s ->Yf4 s ->scratchStart<=w2n a ->
QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
YnE a s body ls.
Proof.
intros Map Arena Above Entry(dst & src & addr & -> & Addr & Fit)r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(YcG s t(strlit "fq12_inv")_ body ls rt r
Code inverse_quiet Entry Run Flow)as(ret & ->).
destruct(Ydi s(strlit "fq12_inv")[dst;src]body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & -> & Actual & Dest).
rewrite Addr in Actual;injection Actual as <-.
exact(YkQG(set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.

Local Example inverse_heap_mark:
QiB.heap_observer(Yh guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.

Theorem Yb1n input ctxt initial k p s args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)p s ->
YJ p(strlit "fq12_inv")args ->scratchStart<=w2n a ->
code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
YnE a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(YjiD input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
pose proof(Qau.Yad _ _ _ Decls)as Base.
assert(Body:body=Yh guestFn_fq12_inv).
{ destruct(Dest)as(dst & src & addr & -> & _ & _).
destruct(Ydi s(strlit "fq12_inv")[dst;src]body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & Exact & _).
exact Exact. }
subst body.
assert(Entered:reached QG.entry_call start(Yh guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(Yg8Y start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(Yj5F s args _ ls rt a(path_mapped _ _ _ _ Map Visit)
Cursor Above Entry Dest).
Qed.
End QaaP.

Module QQs.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:
forallb(fun f=>memb f dispatch_cases)YaYa=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases f:Yoh f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yoh;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YqT _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev:Yme(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YarB input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YgL en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(Ybd5 en t r(Yij a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 active_writer_table)YgL en
p s Code Preserve At));exact Active. }
pose proof(YN YgL en Code p s At)as Cs.
pose proof(Qcr.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YjbP input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YjbV input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yjb1 input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yjb7 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yjcd input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(Yb1n input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yjdi input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.

Theorem YjcK input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros D At Call Entry Active Fr Above Outside.
exact(YarB input ctxt initial k site caller args ls rt ev a r t
D At Call Entry Active Fr Above(or_introl Outside)).
Qed.
End QQs.

Module Qdqi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QmX Qcw QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_log(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_log se a && ev_stores_avoid_handles_log se b
|While _ b=>ev_stores_avoid_handles_log se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_log((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_log(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((24<=?w2n offset) && (w2n offset+8*count<=?88)) ||
((96<=?w2n offset) && (w2n offset+8*count<=?112)) ||
((120<=?w2n offset) && (w2n offset+8*count<=?136)) ||
((144<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YiDE {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles_log se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_log se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_log]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDz {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_log se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDE a u b t se' Ok Exact Edge).
Qed.

Theorem Ygh7 {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles_log se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YiDz root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_log]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_log:
forallb(fun item=>negb(YYn(fst item)) ||
ev_stores_avoid_handles_log(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YYn].
Local Lemma YfTV {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YYn f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _
(QnV.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QAP Q3q.
Theorem Ykdj {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->(off=88 \/ off=136 \/ off=112) ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YBm caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YafR u e offset ev dst Offset At Address).
assert(Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YNI body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(Ygh7 body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfTV caller f args body ls rt Code(YbMg f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(Yb6C caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(Ygh7 b(set_locals als(dec_clock s))u(params g)e value offset v
(YfTV s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YaCJ;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End Qdqi.

Module QaVe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Import Qb2G QAP QZ.
 
Import QKo Qdqi.

 
Definition Yaop(ev a:word 64) :=
Yaon ev a \/(exists off, (off=88 \/ off=136 \/ off=112) /\ a=(ev+n2w off)%w).

Theorem YgE3 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->Yaop ev a ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i & Off & ->)]Offset Address Value.
- exact(Yc2b caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Ykdj caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem Ycv4 {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yi5 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YJ site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YnE a s pc ls0) ->
YnE a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YaFb summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YaC2 caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(Yi5 e)as[offset|]eqn:Place.
* exact(YgE3 caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(Yjv _ _ _ _ _ _ _ At)Record Outside Place Address Value).
* apply YWe.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import QtL QCg QvK QbXk QlG Qd7 QeV Qeq Qap Qbw QbU Ql1 SiteEm QJ QN QT.

Import QFa.
Local Example buffer_read_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YcCj {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->YxO f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
YnE a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off & Handle & ->)].
{ exact(Ybzu s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a := (ev+n2w off)%w)in *.
unfold YxO in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(Yani s t f args body ls rt r Code Heap Entry Run a).
- apply(YEA s f args body ls rt a Code Entry).
exact(YbD4 s f args body ls rt scratchStart rs
(YqT _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YqT in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo3 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo2 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(YbVP s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(Ya2W s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvO in Eq
by(destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaVe.

Module Qbt1.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qhn Qua QY0 QvK Qh7 QzU QGt Qnp Qpj QAP QFa QFI QtL Qap QG QJ Qao Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Import Qaak QaVe.
Local Example batch1_call_check_lh:
forallb(fun r=>YQd isW1
(Qhn.bodyof r)(rootS r)YxO)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
YQd isW3
(Qhn.bodyof b2R)b2S YxO=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->Yoh r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YjbR input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv4 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _[]scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(Ya20 r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ya21 r Batch)).
- exact(Yciy r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en
(rootS r)YxO b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YciA r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcCj s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem Yjb9 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site b2R args ->
QJ.entry_call caller b2R args(Qhn.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
YnE a caller(Qhn.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yoh b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller b2R args
(Qhn.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv4 isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qhn.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YbCx).
- exact(Yciu scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW3(Qhn.bodyof b2R)en
b2S YxO b be p s f actual(proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(YBm caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Yciv scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcCj s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qbt1.

Module Qbzl.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qyq Qhn QvK Qh7 QGt Qnp Qpj QAP QFa QFI QtL Qap QbJJ QtW Qcr Qax Qaa QeV Qd7 QG QJ Qao Qaf QN QT QQ QaL Ql5 QbU Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qaal QaVe Qbt1.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:
forallb(YaE byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=YxO f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>YQd isW1(Qhn.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->Yoh r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YjbX input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv4 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y67 isW1 wreq1 spT _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(YbDp r Batch)).
- exact(Ycip r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isW1(Qhn.bodyof r)en(rootS r)
signature_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YbEf r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(YcCj s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(YEA s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(Yi5 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qhn.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YgE3 caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YWe.
pose proof(Yciq r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(Yeh _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcG s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(Yij a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yij a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YcpC input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(Yij a(memory s a))Fits Own).
Qed.
End Qbzl.

Module QbGr.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qua Qhn QvK Qh7 QGt Qnp Qpj ShaEffect RmdEffect QxL Qx4 QGH QeV Qd7 QAP QEh QFa QFI QtL Qap Ql5 QG QJ Qao Qaf QN QT QQ Qae Qad Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qaaj QaVe Qbt1 Qbzl.
Local Definition omitted3_lh := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>YxO f || memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>YboY isW3
(Qhn.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
YxO f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YqT in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YqT;exact Other.
- apply YqT in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->Yoh r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yjb3 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller r args
(Qhn.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Ycv4 isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y67 isW3 wreq3 spT3 _ statT scratchStart(Qhn.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YbDq r Batch)b be de dv s dst v At Raw Address Value).
- exact(Ycir r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YbEg r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YcCj s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(Ycit r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(YcG s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(Ycis r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YbTn isW3(Qhn.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbGr.

Module QbJK.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q7o Qhn Qua QvK Qh7 QB1 Qb20 Qnp QAP QEh QFa QFI QlG QtL Qap QG QJ Qao Qaf QN QT Qaa QQ Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Q9U QaVe Qbt1 Qbzl QbGr.
Local Definition pairing_helper_lh f:=YxO f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>YQd isWB
(Qhn.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->Yoh r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition YeBY {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi -> QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
YnE a s body ls.

Theorem Yjcf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YJ site r args ->
QJ.entry_call caller r args(Qhn.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qhn.bodyof r)en p s ->
YJ p(strlit "fq12_inv")actual ->YeBY s actual body als art a) ->
YnE a caller(Qhn.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(Yb1d input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qhn.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(Ycv4 isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(Qhn.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(YbnK r Batch)Room(okH5 _ _)(sok5 _)(YbnJ)).
- exact(YbWh r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YRu isWB(Qhn.bodyof r)en nSB
pairing_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(YBm caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YaGg r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YcCj s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(Yb1g input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(YaGg r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydi s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbJK.

Module QbXC.
Import QKo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qzo QDm Qhn Qua Qh7 QCj LinRel QAP QEh QFa QFI QlG QtL Qap QCg Qd7 QeV Qpl QGt Qvl Qzm QJ Qao Qaf QN QT QG QQ Ql1 SiteEm Qnp QU Qpj.

Open Scope N_scope.
Local Opaque evaluate.

Import Qwc QaVe Qbt1 Qbzl QbGr QbJK.
Local Definition modular_helpers_lh f:=Ya4Q f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
YQd isWR(Qhn.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:Yoh mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YQT scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YbwC vs j 1%Z[]len AtL),YbwD in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(YNu _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YaCp(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
refine(YaW7(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret & ->).
pose proof scratch_word_lh as Narrow.
destruct(YbbY(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition YjI4(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition YeJ8 {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YjI4 vs scratchStart ->
YnE a s body ls.

Theorem Yjdk input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site mR args ->
QJ.entry_call caller mR args(Qhn.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
@YeJ8 HostMemory.HostMemory a ->
YnE a caller(Qhn.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
refine(Ycv4 isWR caller mR args _ ls rt ev a Code modular_portable_lh Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(Qhn.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YbCy)
retsR_sound rrelR_sound).
- exact(Yciw scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YRu isWR(Qhn.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(YbWi scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(Yani s out f actual bd als art r Cs Heap Enter Run a).
+ apply YqT in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(YBm caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(YcCj s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(Ycix scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbXC.

Module QcXW.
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
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel QCj Qab QaC QDe QaY Qrr QdP QaP QED Qwi QCP.
Import QIO Qcr QIG QI3 QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
 
Lemma Yixy:FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma division_lookup(q r u m v n un vn:panSem.v 64)body ls rt:
lookup_code Yi(strlit "bn_divmnu")[q;r;u;m;v;n;un;vn]=Some(body,(ls,rt)) ->
body=YVz /\
ls=(FEMPTY |+ (strlit "q",q) |+ (strlit "r",r) |+ (strlit "u",u) |+ (strlit "m",m) |+ (strlit "v",v) |+ (strlit "n",n) |+ (strlit "un",un) |+ (strlit "vn",vn)).
Proof. unfold lookup_code;rewrite Yixy;destruct(_ && _)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
 
Theorem YhMX {F}(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
Yed1 en H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck & Na & No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach YVz en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H /\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YepY in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach YVz en p s0 ->okG H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:okR H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-.
+ rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);exists(8*Z.of_N(w2n m))%Z;split;[exact(Yadp en 8(lx vm)_(Yagn en vm m Lm))|lia].
+ rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(Yadp en 8(lx vn')_(Yagn en vn' n Ln))|lia].
+ rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(Yaj3 en(lconst 8)(lscale 8(lx vm))_ _(Y75 en 8)(Yadp en 8(lx vm)_(Yagn en vm m Lm)))|lia].
+ rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(Yadp en 8(lx vn')_(Yagn en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+ exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(YV8 en(lx vn')(lx vm)_ _(Yagn en vn' n Ln)(Yagn en vm m Lm))|lia].
+ exists(1-Z.of_N(w2n n))%Z;split;[exact(YV8 en(lconst 1)(lx vn')_ _(Y75 en 1)(Yagn en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(chkL_sound(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H YVz en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se & env & lr & ix & ie & A & O & ORs & Oi & Is & So).
assert(K:Yi5 de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YepZ]in X;destruct(Yi5 de);[discriminate X|reflexivity]. }
exact(storeL_site(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
 
Theorem YixV {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):
code s=Yi ->H<=w2n a ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs & Args & Look & _)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as <-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:Yed1 en(w2n a)).
{ apply(YhMX en(w2n a)q r m n un vn Ce(w2n_lt a));try reflexivity;try assumption;
intros p E;[pose proof(Bq p E)|pose proof(Br p E)|pose proof(Bun p E)|pose proof(Bvn p E)];lia. }
exact(YhMY en t a res Ce Bd Run).
Qed.
End QcXW.

Module Qo6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qwc QcXW Qzo QDm Qhn Qua Qh7 QCj LinRel QAP QEh QFa QFI QlG QtL Qap QCg Qd7 QeV Qpl QGt Qvl Qzm QJ Qao Qaf QN QT QG QQ Ql1 SiteEm Qnp QU Qpj.

Open Scope N_scope.

 
Theorem YZQ {F}(a:word 64):scratchStart<=w2n a ->@modular_division_memory_frame F a.
Proof.
intros Above s args vs body ls rt Code Entry Ops Room.
destruct Room as(q & r & u & m & v & n & un & vn & -> & Nm & N1 & M4 & Bq & Br & Bun & Bvn).
intros res t Run _.
exact(YixV a s args body ls rt q r u m v n un vn scratchStart Code Above Entry Ops
Nm N1 M4 Bq Br Bun Bvn res t Run).
Qed.

 
End Qo6.

Module QaNn.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QQs QaVe Qbt1 Qbzl QbGr QbJK QbXC.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)YaYa=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:Yoh f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yoh;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YqT _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:Yme(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem Yb1j input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaop ev a ->
let en:=set_locals ls(dec_clock caller)in
@YeJ8 HostMemory.HostMemory a ->
evaluate(YgL,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YgL en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(Ybd5 en t r(Yij a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 active_writer_table)YgL en
p s Code Preserve At));exact Active. }
pose proof(YN YgL en Code p s At)as Cs.
pose proof(Qcr.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YjbR input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YjbX input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yjb3 input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yjb9 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yjcf input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(Yb1n input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yjdk input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qo6 QZ.
 
Theorem Ya5f input ctxt initial k site caller args ls rt ev off r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args YgL ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->(off=88 \/off=136) ->
let en:=set_locals ls(dec_clock caller)in
evaluate(YgL,en)=(r,t) ->Yaf r ->
memory t(ev+n2w off)%w=memory caller(ev+n2w off)%w.
Proof.
intros D Visit Here Entry Active Record Off en Run Flow.
assert(Above:scratchStart<=w2n(ev+n2w off)%w).
{ pose proof Record as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yq by(destruct Off as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Wide:off=88 \/off=136 \/off=112)by tauto.
exact(Yb1j input ctxt initial k site caller args ls rt ev _ r t D Visit Here Entry Active Record Above
(or_intror(ex_intro _ off(conj Wide eq_refl))) (YZQ _ Above)Run Flow).
Qed.
End QaNn.

Module Qdqj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QmX Qcw QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_buffers(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_buffers se a && ev_stores_avoid_buffers se b
|While _ b=>ev_stores_avoid_buffers se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_buffers((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_buffers(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YiDv {F} p(s:state 64 F)q u se:
ev_stores_avoid_buffers se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_buffers se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_buffers]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDu {F} root(start s:state 64 F)se p:
ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_buffers se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDv a u b t se' Ok Exact Edge).
Qed.

Theorem Ygh3 {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_buffers se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YiDu root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_buffers]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_buffer_table:
forallb(fun item=>negb(YYn(fst item)) ||
ev_stores_avoid_buffers(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YYn].
Local Lemma YfTQ {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YYn f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _
(QnV.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QAP Q3q.
Theorem Ykdf {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->(off=24 \/ off=32 \/ off=40) ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YBm caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YafR u e offset ev dst Offset At Address).
assert(Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YNI body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(Ygh3 body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfTQ caller f args body ls rt Code(YbMg f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(Yb6C caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(Ygh3 b(set_locals als(dec_clock s))u(params g)e value offset v
(YfTQ s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YaCJ;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End Qdqj.

Module QbSP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Import Qdqj QAP QZ.
 
Definition YaYe(ev a:word 64) :=
(w2n a < w2n ev \/ w2n ev+280 <= w2n a) \/
(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem YgEZ {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->YaYe ev a ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Away|(i & Off & ->)]Offset Address Value.
- exact(YaQl caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Away Offset Address Value).
- exact(Ykdf caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem Ycv0 {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yi5 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YJ site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YnE a s pc ls0) ->
YnE a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YaFb summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YaC2 caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(Yi5 e)as[offset|]eqn:Place.
* exact(YgEZ caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(Yjv _ _ _ _ _ _ _ At)Record Outside Place Address Value).
* apply YWe.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QtL QCg QvK QbXk QlG Qd7 QeV Qeq Qap Qbw QbU Ql1 SiteEm QJ QN QT.

Import QFa.
Local Example buffer_read_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YcCh {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->YxO f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
YnE a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Beyond|(off & Handle & ->)].
{ exact(Yhag s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set(a := (ev+n2w off)%w)in *.
unfold YxO in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(Yani s t f args body ls rt r Code Heap Entry Run a).
- apply(YEA s f args body ls rt a Code Entry).
exact(YbD4 s f args body ls rt scratchStart rs
(YqT _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YqT in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo3 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo2 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(YbVP s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(Ya2W s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvO in Eq
by(destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbSP.

Module Qcsx.
Import QbSP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qzo QDm Qhn Qua Qh7 QCj LinRel QAP QEh QFa QFI QlG QtL Qap QCg Qd7 QeV Qpl QGt Qvl Qzm QJ Qao Qaf QN QT QG QQ Ql1 SiteEm Qnp QU Qpj.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=Ya4Q f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
YQd isWR(Qhn.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable:Yoh mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example Yql:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YQT scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YbwC vs j 1%Z[]len AtL),YbwD in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(YNu _ _ Shape).
Qed.

Local Lemma entered_arguments_length {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick)Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YaCp(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof Yql;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
refine(YaW7(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof Yql;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet Enter Run Flow)as(ret & ->).
pose proof Yql as Narrow.
destruct(YbbY(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
YnE a s body ls.

Theorem Yjdg input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site mR args ->
QJ.entry_call caller mR args(Qhn.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
YaYe ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
YnE a caller(Qhn.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof Yql;lia).
refine(Ycv0 isWR caller mR args _ ls rt ev a Code modular_portable Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(Qhn.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YbCy)
retsR_sound rrelR_sound).
- exact(Yciw scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YRu isWR(Qhn.bodyof mR)en rS
modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(YbWi scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(Yani s out f actual bd als art r Cs Heap Enter Run a).
+ apply YqT in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(YBm caller mR args _ ls rt ev Code modular_portable Entry Active
_ _ AtSite)as Current.
exact(YcCh s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(Ycix scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qcsx.

Module Q07.
Import QZf.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qarc Qaai Qj7 QkG QdW QG Qaf QJ Qa3 QEY QaU QlK Qah Qaa QlG QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Import QbXA Qwe Qb9H QaNh Qbe QfI Qag Qln Qat Qac Qav QaB Qnr Qay QaH Qbrl QaE Qj7 Qa4d Qax Qlb Qct Qcu QbO QfC QaIk Qf1 QaS QbJG QbOb.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.

Import QaEB QbaV Qf7 QR8 Qavb QqM QQ Qjz QBm QCq QQN QaZ2 QQs QaNn QY QwF QZ.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Y30 {F}(s t:state 64 F)p r a:
Ycp s p r ->(forall b,YdW s p b ->memory t b=memory s b) ->
YdW t p a ->YdW s p a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl)Keep A.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(K136:Yj t p 136=Yj s p 136)by(unfold Yj;apply Keep;left;exists tab;split;[exact P136|right;left;reflexivity]).
assert(Bd:forall b,YOS s tab b ->memory t b=memory s b)by(intros b B;apply Keep;left;exists tab;split;[exact P136|right;right;exact B]).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite K136,P136 in T';injection T' as <-.
left;exists tab;split;[exact P136|exact(proj1(Ya3F s t tab p Room Bd a)D)].
- destruct Own as(l' & data & count & c & L88 & _).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Keep;left;exists tab;split;[exact P136|left;reflexivity]).
rewrite K88,L88 in L;injection L as <-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

 
Lemma YeOg {F}(s t:state 64 F)p r a:
Ycp s p r ->(forall tab,Yj s p 136=panSem.Word tab ->forall b,Yxm s tab p b ->memory t b=memory s b) ->
YdW t p a ->YdW s p a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl)Keep A.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
specialize(Keep tab P136).
assert(K136:Yj t p 136=Yj s p 136)by(unfold Yj;apply Keep;right;left;reflexivity).
assert(Bd:forall b,YOS s tab b ->memory t b=memory s b)by(intros b B;apply Keep;right;right;exact B).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite K136,P136 in T';injection T' as <-.
left;exists tab;split;[exact P136|exact(proj1(Ya3F s t tab p Room Bd a)D)].
- destruct Own as(l' & data & count & c & L88 & _).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Keep;left;reflexivity).
rewrite K88,L88 in L;injection L as <-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

Import QJ Qaa Qah QlK QdW Qv5 QkG Qab Qaf QeV QhN Qcsx QDE QaE QG Qo6 Qcr QaV QQ QZ Qad Qae.

 
Definition Ybwo {F}(p:state 64 F)ev rec(x:state 64 F):=
Ycp x ev rec /\(forall a,YdW x ev a ->YdW p ev a) /\
memory x(ev+n2w 8)%w=memory p(ev+n2w 8)%w /\memory x(ev+n2w 232)%w=memory p(ev+n2w 232)%w /\
memory x(ev+n2w 88)%w=memory p(ev+n2w 88)%w.

Lemma YaDf {F}(p x y:state 64 F)ev rec:
Yx y=Yx x ->mapped x ->mapped y ->Ybwo p ev rec x ->Ybwo p ev rec y.
Proof.
intros E Mx My(Pk & Ow & K8 & K232 & K88).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split;[|split;[|split;[|split]]].
- apply(YmX x y ev rec Pk(Yzc x y Mx My));[intros low L;unfold YaG in *;rewrite Gl;exact L|intros a _;rewrite Mem;reflexivity].
- intros a A;apply Ow;exact(Y30 x y ev rec a Pk ltac:(intros b _;rewrite Mem;reflexivity)A).
- rewrite Mem;exact K8.
- rewrite Mem;exact K232.
- rewrite Mem;exact K88.
Qed.

Lemma q_step {F}(p u t:state 64 F)ev rec:
Ybwo p ev rec u ->mapped u ->mapped t ->
(forall low,YaG low(globals u) ->YaG low(globals t)) ->
(forall a,YdW u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->memory t a=memory u a) ->
Ybwo p ev rec t.
Proof.
intros(Pk & Ow & K8 & K232 & K88)Mu Mt Mono Keep.
assert(O88:YdW u ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[|split;[|split]]].
- exact(YmX u t ev rec Pk(Yzc u t Mu Mt)Mono(fun b B=>Keep b(or_introl B))).
- intros a A;apply Ow;exact(Y30 u t ev rec a Pk(fun b B=>Keep b(or_introl B))A).
- rewrite(Keep _(or_intror(or_introl eq_refl)));exact K8.
- rewrite(Keep _(or_intror(or_intror eq_refl)));exact K232.
- rewrite(Keep _(or_introl O88));exact K88.
Qed.

Lemma Y1u f:YFt f=true ->f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log".
Proof.
unfold YFt,YbMz;cbn[existsb];intros H;rewrite !orb_true_iff in H.
destruct H as[H|[H|[H|H]]];try discriminate H;apply bool_decide_spec in H;tauto.
Qed.

Local Example writer_bodies:bodyof(strlit "run_precompile")=YgL /\
bodyof(strlit "emit_transfer_log")=Yh guestFn_emit_transfer_log /\Yeu(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.

 
Theorem YeTN input ctxt s0 k p z rr ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YD p ev ->YG ev ->Ycp p ev rec ->
(forall a,YdW p ev a ->scratchStart<=w2n a) ->
(forall a,YdW p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,YdW p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yw2 p a) ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->Ybwo p ev rec z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(YdFB _ z(YP _ _ _ _ Run Mp)).
apply(Yb7c p z _ 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E L;exact(YgmS _ u t E L).
- intros y E My;apply(YaDf p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My.
pose proof(Yn _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YN _ _ Cp _ _ At)as Cu.
pose proof(YdFB _ u Mu Pu)as Qu.
set(en:=set_locals ls(dec_clock u))in *.
assert(Child:child_run site u body en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YP _ _ _ _ Ex Men)as Mt.
apply(YaDf p t y ev rec E Mt My).
pose proof(eq_trans(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaG low(globals u) ->YaG low(globals t))
by(intros low L;exact(YWn u t f args body ls rt r low Cu(Y1u f Wr)Enter L Ex Fl)).
destruct Qu as(Pk & Ow & K8 & K232 & K88).
assert(Sub:forall a,YdW u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YdW p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
destruct(Y1u f Wr)as[->|[->| ->]].
+ apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+ apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qo6.YZQ HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
* destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(Ya5f input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(Ya5f input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YarB input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
* refine(YarB input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
* refine(YarB input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+ pose proof(Yrw u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(Yjh(_,en)(YN _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yo u hp /\w2n hp<=w2n Yy)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp & H & Hi).
assert(Pen:Ycp en ev rec)by(apply(YmX u en ev rec Pk eq_refl);[intros low L;exact L|intros;reflexivity]).
assert(Sen:forall a,YdW en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(Y30 u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split;[|split;[|split;[|split]]].
* exact(Yeqj input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
* intros a A;apply Ow;apply(YeOg u t ev rec a Pk);[|exact A].
intros tab T b B;exact(Ydtg input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
* rewrite(YbqW input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
* rewrite(YbqW input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
* rewrite(YbqW input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
Qed.
End Q07.

Module Q61.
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

Local Opaque Yi guestAst.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.
Import QkD Qko Qf7 QqM QR8 QqG Qcu QbO QfC Qf1 Qax QdH Qj7 Qaw Qdd Q07 QaS QaH Qay.

Local Example prepare_heap_checks:YjK[]YaX=true /\YhO YaX=true /\
excludes_site YlV Yl9 YaX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



Lemma Yaxc {F}(x y:state 64 F)ev rec:
Yx y=Yx x ->mapped x ->mapped y ->Ycp x ev rec ->
Ycp y ev rec /\(forall a,YdW y ev a ->YdW x ev a).
Proof.
intros E Mx My Pk.
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
assert(Keep:forall a,YdW x ev a ->memory y a=memory x a)by(intros a _;rewrite Mem;reflexivity).
split;[|intros a A;exact(Y30 x y ev rec a Pk Keep A)].
apply(YmX x y ev rec Pk(Yzc x y Mx My));[intros low L;unfold YaG in *;rewrite Gl;exact L|exact Keep].
Qed.

 
End Q61.

Module QeX.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QbW QaO Qe0.
Import QmF QdL Qaq QaG.
Open Scope N_scope.

 
Theorem YaZf {F}(s:state 64 F)bs tx msg fence first owns p len:
YZ s bs tx msg fence first owns ->owns p len ->w2n msg+176<=w2n p ->
exists hp old fresh warm,Yo s hp /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
(forall r,List.In r((old++fresh)++warm) ->Ybb s hp r) /\
forall a,YhQ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n p \/w2n p+len<=w2n a.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Own Above.
exists h,old,fresh,warm;split;[exact H|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[intros r I;exact(proj1(proj1 Gr r I))|]]]]].
intros a[B|[T|[Msg|(r & b & n & I & Seg & Cell)]]];unfold YA in *;try(left;lia).
pose proof(proj2(proj1 Gr r I)p len b n Own Seg)as Ext;unfold YS in Ext;destruct Ext;[right|left];lia.
Qed.

Import QjA Qatv QQd Qyr QTi.
Import Parameters.
 
Definition Ycn {F}(s:state 64 F)bs tx msg fence first(frames:list(word 64*word 64)):=
exists owns,YZ s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,Yef s p b len ->owns b len /\w2n msg+176<=w2n b.

 
Theorem Yc10 {F}(u:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->
YUE u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall tab,Yj u parent 136=panSem.Word tab ->
forall keys nodes ord cap size stride,Ymt u tab keys nodes ord cap size stride ->
forall ns,Yj u tab 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->YMc u tab stride a.
Proof.
intros(owns & Rt & Res)In Lay tab P136 keys nodes ord cap size stride R ns N40 Heap a A.
refine(Yeyc u tab keys nodes ord cap size stride a R _ ns N40 Heap).
intros k o c K O C Small KO.
assert(Seg:Yef u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact P136|split;[exact K|split;[exact N40|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct(Res parent previous In _ _ Seg)as(Own & Above).
destruct(YaZf u bs tx msg fence first owns k _ Rt Own Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
destruct Lay as((Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd) & _).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Yg8 u hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Yg8 u hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Yg8 u hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
destruct(Apart a A);[left|right];lia.
Qed.

Import QSr Qow Qa1 Qf7 QbA QaS Qad Qae.
 



Import QqM QCq QBm.
 
Lemma YcAJ {F}(s:state 64 F)p b len:
(forall a,YdW s p a ->scratchStart<=w2n a) ->Yef s p b len ->False.
Proof.
intros Scr(tab & keys & nodes & ord & cap & P136 & K & N & O & C & Small & Heap & _).
assert(Own:YdW s p nodes).
{ left;exists tab;split;[exact P136|right;right;right;exists nodes,cap;repeat split;auto;lia]. }
pose proof(Scr nodes Own);lia.
Qed.

 
Lemma YkJ9 {F}(s:state 64 F)bs tx msg fence first owns ev rec:
YZ s bs tx msg fence first owns ->(forall a,YdW s ev a ->scratchStart<=w2n a) ->
Ycn s bs tx msg fence first[(ev,rec)].
Proof.
intros Rt Scr;exists owns;split;[exact Rt|].
intros p r[E|[]]b len Seg;injection E as E1 E2;subst p r;exfalso;exact(YcAJ s ev b len Scr Seg).
Qed.

Import QaA Qpb.
 



Import QmP Qf7 QwF Qov QZ.
 
Theorem Y8R {F}(s t:state 64 F)bs tx msg fence first frames:
Ycn s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->Ycp s p r) ->
memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall p r,List.In(p,r)frames ->forall a,YdW s p a ->memory t a=memory s a) ->
Ycn t bs tx msg fence first frames.
Proof.
intros(owns & Rt & Res)Full Dom Be Keys Low Keep.
exists owns;split;[exact(Yiz s t bs tx msg fence first owns Rt Dom Be Keys Low)|].
intros p r I b len(tab & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
apply(Res p r I).
destruct(Full p r I)as(tab0 & keys0 & nodes0 & ord0 & cap0 & size0 & stride0 & P136 & _ & Order & _).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
pose proof(Keep p r I)as Kp.
assert(A136:YdW s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hd:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i Li;unfold Yj;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite <-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.

Import Qjz Qad Qae Qap.
 
Lemma Ygzg {F}(s t:state 64 F)(hp sp:word 64)(frames:list(word 64*word 64)):
Yo s hp ->w2n hp<=w2n Yy ->
(forall p r,List.In(p,r)frames ->Ycp s p r /\YG p /\w2n sp<=w2n r+104) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
forall p r,List.In(p,r)frames ->forall a,YdW s p a ->memory t a=memory s a.
Proof.
intros Hp Lim Frames Low High p r I a A.
destruct(Frames p r I)as(Pk & Fr & Sp).
change(w2n Yy)with scratchStart in Lim.
destruct(YaXP s p r hp(Yev s p r Pk)Hp Fr a A)as[B|B];[apply Low;lia|apply High;lia].
Qed.

 
Theorem YkKb {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:
Ycn s bs tx msg fence first frames ->Yo s hp ->w2n hp<=w2n Yy ->
(forall p r,List.In(p,r)frames ->Ycp s p r /\YG p /\w2n sp<=w2n r+104) ->
memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
Ycn t bs tx msg fence first frames.
Proof.
intros C Hp Lim Frames Dom Be Keys Low High.
apply(Y8R s t bs tx msg fence first frames C(fun p r I=>proj1(Frames p r I))Dom Be Keys);[intros a A;apply Low;lia|].
exact(Ygzg s t hp sp frames Hp Lim Frames Low High).
Qed.

Import QiP QgB Qaw Qa2 QbA QbF QU QN QT QcW.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_open))Yxv=true.
Proof. vm_compute;reflexivity. Qed.

 



Import Qmh Qgg Qr1 QR8 Qag QJ.
 



Import Qaer QhH QeO QfF QwQ Qel QdW QaV QQ Q61 QmS Qah QlK Qce QbK.
Local Example handler_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ymd)Yxv=true.
Proof. vm_compute;reflexivity. Qed.

Definition YCj {F}(x:state 64 F)bs tx msg fence first frames:=
Ycn x bs tx msg fence first frames /\forall p r,List.In(p,r)frames ->Ycp x p r.

 



 
Lemma YkJ1 {F}(s:state 64 F)bs tx msg fence first frames child rec:
Ycn s bs tx msg fence first frames ->(forall a,YdW s child a ->scratchStart<=w2n a) ->
Ycn s bs tx msg fence first((child,rec)::frames).
Proof.
intros(owns & Rt & Res)Scr;exists owns;split;[exact Rt|].
intros p r[E|I]b len Seg;[injection E as E1 E2;subst p r;exfalso;exact(YcAJ s child b len Scr Seg)|exact(Res p r I b len Seg)].
Qed.

Import QsS Qbo.
 
Lemma Ya8f {F}(s t:state 64 F)p r b len:
Ycp s p r ->(forall a,YdW s p a ->memory t a=memory s a) ->
Yef t p b len ->Yef s p b len.
Proof.
intros Pk Kp(tab & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
destruct Pk as(tab0 & keys0 & nodes0 & ord0 & cap0 & size0 & stride0 & P136 & _ & Order & _).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(A136:YdW s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hd:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i Li;unfold Yj;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite <-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.

 
Theorem YkJ4 {F}(s t:state 64 F)bs tx msg fence first hp top frames:
Ycn s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->Ycp s p r) ->
table_heap_frame s t hp top ->
(forall p r,List.In(p,r)frames ->forall a,YdW s p a ->memory t a=memory s a) ->
Ycn t bs tx msg fence first frames.
Proof.
intros(owns & Rt & Res)Full[H Top Al Size BG TG Dom Byte Older]Keep.
exists owns;split;[exact(YEO s t bs tx msg fence first hp top owns Rt H Top Al Size BG TG Dom Byte Older)|].
intros p r I b len Seg;exact(Res p r I b len(Ya8f s t p r b len(Full p r I)(Keep p r I)Seg)).
Qed.

Import Qarc QatN QbK.
 
Theorem YizZ {F}(en t:state 64 F)hp ret bs tx msg fence first frames:
mapped en ->Yhq en(strlit "vm_system_address") ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YcQA en ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
YCj en bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YG p) ->
(forall p r,List.In(p,r)frames ->forall a,YdW en p a ->w2n r+104<=w2n a ->memory t a=memory en a) ->
YCj t bs tx msg fence first frames.
Proof.
intros M Sys H Al Max Layout Run(C & Full)Frs High.
pose proof(Yfff en t hp ret M Sys H Max Layout Run)as Older.
destruct(Yffe en t _ hp ret ltac:(left;reflexivity)M H Al Max Run Older)as(top & Th & _ & _).
assert(Keep:forall p r,List.In(p,r)frames ->forall a,YdW en p a ->memory t a=memory en a).
{ intros p r I a A;destruct(YaXP en p r hp(Yev en p r(Full p r I))H(Frs p r I)a A)as[B|B];
[exact(Older a B)|exact(High p r I a A B)]. }
split;[exact(YkJ4 en t bs tx msg fence first hp top frames C Full Th Keep)|].
destruct Th as[H0 Top Al2 Size BG TG Dom Byte Ow].
pose proof(YP _ _ _ _ Run M)as Mt.
intros p r I;apply(YmX en t p r(Full p r I)(Yzc en t M Mt));[|exact(Keep p r I)].
intros low(h & Hh & L);exists top;unfold Yo in H,H0;rewrite H in Hh;injection Hh as <-;split;[exact Top|lia].
Qed.

 
Theorem Ye0q {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:
YCj s bs tx msg fence first frames ->mapped s ->mapped t ->Yo s hp ->w2n hp<=w2n Yy ->
(forall p r,List.In(p,r)frames ->YG p /\w2n sp<=w2n r+104) ->
be t=be s ->(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
YCj t bs tx msg fence first frames.
Proof.
intros(C & Full)Ms Mt Hp Lim Frs Be Keys Low High.
assert(Frames:forall p r,List.In(p,r)frames ->Ycp s p r /\YG p /\w2n sp<=w2n r+104)
by(intros p r I;exact(conj(Full p r I)(Frs p r I))).
pose proof(Ygzg s t hp sp frames Hp Lim Frames Low High)as Keep.
split;[exact(YkKb s t bs tx msg fence first hp sp frames C Hp Lim Frames(Yzc s t Ms Mt)Be Keys Low High)|].
intros p r I;apply(YmX s t p r(Full p r I)(Yzc s t Ms Mt));[|exact(Keep p r I)].
intros low(h & H & L);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(left;reflexivity));exact(conj H L).
Qed.

 
Theorem YiP8 {F}(s t:state 64 F)parent kind msg hp fp sp len gas bank ret bs tx msgR fence first frames:
mapped s ->Ybd s ->YaL s hp fp sp ->YbK hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->YpE s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
YCj s bs tx msgR fence first frames ->
(forall p r,List.In(p,r)frames ->YG p /\w2n sp<=w2n r+104) ->
YCj t bs tx msgR fence first frames.
Proof.
intros M Em Ar Ord Place Room L120 Lr L40 L48 Ev Cont K Ms Run C Frames.
assert(Lt:w2n(Y8(memory s)msg 120)+63<dimword 64)by(unfold Y8;unfold Yj in L120;rewrite L120;exact Lr).
destruct(YTy s t parent kind msg hp fp sp ret M Em Ar Ord Place Room Lt Ev Cont K Ms Run)as(_ & Low & _).
pose proof Ar as(Hp & Fp & Sp).
pose proof Ord as(_ & HpLim & _ & FS & _).
destruct(YRU s t parent kind msg fp sp len gas bank ret M Ev Cont K Ms Fp Sp FS Place Room L120 Lr L40 L48 Run)
as(child & Far & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Keys:forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k H;pose proof open_registered_keys as Checked;rewrite forallb_forall in Checked.
exact(YbD k _(Ybw k 5)_(Checked k H)s t _(proj1 M)Run). }
exact(Ye0q s t bs tx msgR fence first hp sp frames C M(YP _ _ _ _ Run M)Hp ltac:(change(w2n Yy)with scratchStart;lia)Frames Be Keys Low(Far Em)).
Qed.

Theorem Yhzs {F} root(start s t:state 64 F)rec ret bs tx msg fence first(hp:word 64)frames:
reached root start Ymh s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n rec ->w2n rec+104<dimword 64 ->
YCj s bs tx msg fence first frames ->Yo s hp ->w2n hp<=w2n Yy ->
(forall p r,List.In(p,r)frames ->YG p /\w2n rec+104<=w2n r+104) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\
globals entry=globals s /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final /\
YCj entry bs tx msg fence first frames.
Proof.
intros Path Map Rec Keys Run Lo Room C Hp Lim Frames.
destruct(Yc6c root start s t rec ret Path Map Rec Keys Run)as(entry & final & out & Re & Me & G & _ & _ & Keep & Body & End).
exists entry,final,out;split;[exact Re|split;[exact Me|split;[exact G|split;[exact Keep|split;[exact Body|split;[exact End|]]]]]].
assert(Out:forall a,(w2n a<scratchStart \/w2n rec+104<=w2n a) ->~YHY rec a).
{ intros a Ra(off & Off & ->);rewrite Yq in Ra by lia;lia. }
apply(Ye0q s entry bs tx msg fence first hp(rec+n2w 104)%w frames C Map Me Hp Lim).
- intros p r I;destruct(Frames p r I)as(Fr & B);rewrite Yq by lia;auto.
- rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Path);reflexivity.
- intros k _;rewrite G;reflexivity.
- intros a A;apply Keep,Out;left;exact A.
- intros a A;apply Keep,Out;right;rewrite Yq in A by lia;exact A.
Qed.

Theorem YiQq {F}(s t:state 64 F)ev rec ret bs tx msg fence first frames:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall en z rr,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(rr,z) ->Yaf rr ->YCj en bs tx msg fence first frames ->YCj z bs tx msg fence first frames) ->
YCj s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YG p /\w2n ev+280<=w2n r+104) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YCj t bs tx msg fence first frames.
Proof.
intros M Empty Ev Cur Fr Gap Rlow Pro Cs Frames Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Cen:YCj en bs tx msg fence first frames).
{ destruct Cs as(Cc & Pk);split.
- apply(Y8R s en bs tx msg fence first frames Cc Pk);
[exact(f_equal memaddrs Entry)|exact(f_equal be Entry)|intros k _;rewrite Glo;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(Yaxc s en p r ltac:(unfold Yx;rewrite Mem,Glo;reflexivity)M Men(Pk p r I))). }
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Ev].
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Cur]. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k Yxv ->FLOOKUP(globals before)k=FLOOKUP(globals z)k) /\
memaddrs before=memaddrs z /\be before=be z /\
forall a,Yen ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|split;[exact(f_equal memaddrs S)|split;[exact(f_equal be S)|intros a _;reflexivity]]]]]].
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
destruct(Ynl st u ev rec err rv Yxv handler_registered_keys Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
destruct(evaluate_invariants _ _ _ _ Hand)as(Du & _ & Bu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(f_equal memaddrs Res:memaddrs before=memaddrs u),(f_equal be Res:be before=be u).
split;[exact B|split;[reflexivity|split;[exact Cu|split;[|split;[|split]]]]].
+ intros k H;rewrite(Keys k H);exact(f_equal(fun g=>FLOOKUP g k)Gs).
+ rewrite Du;exact(f_equal memaddrs Hst).
+ rewrite Bu;exact(f_equal be Hst).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Kb & Db & Bb & Mb).
destruct(YIT _ _ _ _ Rb Tail)as(G & W).
destruct(evaluate_invariants _ _ _ _ Tail)as(Dt & _ & Bt & _).
pose proof(Pro en z rr Site Entry B Flow Cen)as(Cz & Pz).
pose proof Cz as(owns & Rt & _).
pose proof Rt as(hz & _ & _ & _ & Hz & _ & HzLim & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->Yen ev rec a).
{ intros a A;split;[intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in A by lia;lia
|intro E;subst a;rewrite R32 in A;lia]. }
assert(Kt:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->memory t a=memory z a).
{ intros a A;rewrite(f_equal memory End:memory t=memory last),<-(Mb a(Away a A)).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2(Away a A)))]. }
pose proof(YP _ _ _ _ B Men)as Mz.
apply(Ye0q z t bs tx msg fence first hz(ev+n2w 280)%w frames(conj Cz Pz)Mz(YP _ _ _ _ Run M)Hz HzLim).
- intros p r I;destruct(Frames p r I)as(Fp & Lp);rewrite Off by lia;exact(conj Fp Lp).
- rewrite(f_equal be End:be t=be last),Bt;exact Bb.
- intros k H;rewrite(f_equal globals End:globals t=globals last),G;exact(Kb k H).
- intros a A;apply Kt;left;exact A.
- intros a A;apply Kt;right;rewrite Off in A by lia;exact A.
Qed.

Import Q6O.
 



 
Lemma YbxM {F}(s:state 64 F)bs tx msg fence first frames frames':
Ycn s bs tx msg fence first frames ->(forall x,List.In x frames' ->List.In x frames) ->
Ycn s bs tx msg fence first frames'.
Proof. intros(owns & Rt & Res)Sub;exists owns;split;[exact Rt|intros p r I;exact(Res p r(Sub _ I))]. Qed.

 
Lemma YAS {F}(s t:state 64 F)p tab b len:
Yj s p 136=panSem.Word tab ->memory t(p+n2w 136)%w=memory s(p+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->
Yef t p b len ->Yef s p b len.
Proof.
intros P136 K136 Kh(tab' & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
unfold Yj in *;rewrite K136,P136 in T136;injection T136 as <-.
rewrite(Kh 32 ltac:(cbn;auto))in K;rewrite(Kh 40 ltac:(cbn;auto))in N;rewrite(Kh 48 ltac:(cbn;auto))in O;rewrite(Kh 80 ltac:(cbn;auto))in C.
exists tab,keys,nodes,ord,cap;unfold Yj;auto 10.
Qed.

 
End QeX.

Module QQt.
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
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Definition segQ {F}(Q:word 64->N->Prop)(x:state 64 F)(ev:word 64):=forall b len,Yef x ev b len ->Q b len.

 
Theorem packet_state_preciseQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YdW s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->memory t a=memory s a) ->
segQ Q s ev ->YtC t ev rec tail /\segQ Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Sq;split;[exact(YQP s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
intros b len R;apply Sq;exact(Ya8f s t ev rec b len(proj1 Ps)Own R).
Qed.

Theorem swap_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail i j sp hp rv:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->mapped s ->
Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yaw s ev rec ->
(forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->YtC t ev rec tail /\segQ Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev & R & Empty & Placed) & Bank & Record)Place Run.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(YaEC s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaG in *;rewrite G;exact A.
- intros a A;apply Keep;unfold Ylg.
destruct(YP4 s ev rec b(w2n c)hp(Yev s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ylg;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ylg.
destruct(YF1 s p r b0 len a(Yev s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
Qed.

Theorem stack_phrase_packetQ {F}(Q:word 64->N->Prop)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
YZn s ev rec ->Yj s ev 88=panSem.Word l ->YBC s ev rec l ->
evaluate(stmt,s)=(r,t) ->YaU r ->segQ Q s ev ->YtC t ev rec tail /\segQ Q t ev.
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
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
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

Theorem exception_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp err rv:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->mapped s ->
Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->YtC t ev rec tail /\segQ Q t ev.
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
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(YaMR s ev rec hp a(Yev s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YF1 s p q b len a(Yev s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb;lia.
Qed.
End QQt.

Module QZq.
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
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qaa.
Import QfF.
Import Qak QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay Qbr.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.
Import QpG QsG.
Import QBl Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qaw Qkw QZ.
Import Qag QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QOF QK1 Qf7 Qjz QnQ QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad Qae Qa2 QBm QDE QdS Qb8 Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel Qgw.
Import Qt3 Qk5 Q06 QeX QjA.

Open Scope N_scope.

Import QQt QBl Qk5 Qt3 QMF QeJ Qbv.
Local Opaque Yi guestAst evaluate.

 
Lemma YhsM {F} root(start:state 64 F)rootf stack ev rec tail l:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,YcE f=true ->YJ site f args ->
YcC root start(fun x=>xinv ev rec tail l x)site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At Lx Enter Body Fl.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Lx as(Sx & Px & Plx & L88).
destruct(Y1I root start ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Plx L88))Enter Body Fl)as(St & Plt & L88t).
split;[exact St|split;[|exact(conj Plt L88t)]].
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & Stk) & Bank & Rx).
pose proof Stk as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YCm root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->Ytw x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,Yls ev rec a ->Ytw x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YBk root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yls ev rec a).
{ intros a[X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(YQP x t rootf stack ev rec tail hp N Px Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Body)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YOW YaOk Yie Ylu];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YP4 x ev rec base(w2n cap)hp(Yev x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YaL4 x ev rec hp a(Yev x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros pp q b len In Rs a Cw.
destruct(YF1 x pp q b len a(Yev x pp q(Tl pp q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.


Import QsS QeX QnQ QCq QaR.
 
Lemma YaKc {F} root(start:state 64 F)rootf stack ev rec tail l bs tx msg fence first:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,YcE f=true ->YJ site f args ->
YcC root start(fun x=>xinv ev rec tail l x /\Ycn x bs tx msg fence first((ev,rec)::tail))site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At(Lx & (owns & Rt & Res))Enter Body Fl.
split;[exact(YhsM root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl)|].
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Lx as(Sx & Px & Plx & L88).
destruct(YPz x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & Stk) & Bank & Rx).
pose proof Stk as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YCm root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->Ytw x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,Yls ev rec a ->Ytw x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YBk root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yls ev rec a).
{ intros a[X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
assert(Owned:forall a,YdW x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YP4 x ev rec base(w2n cap)hp(Yev x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YaL4 x ev rec hp a(Yev x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YOW)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YOW YaOk Yie Ylu];cbn;auto 12).
exists owns;split.
- apply(YEO x t bs tx msg fence first h h owns Rt H);
[unfold Yo in *;rewrite(Keys _(Kin _(or_introl eq_refl)));exact H|exact Ah|lia
|exact(Keys _(Kin _(or_intror(or_introl eq_refl))))|exact(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl)))))|exact Dom|exact Be|].
intros a A;apply Words;change(w2n Yy)with scratchStart in Hi;lia.
- intros pp q[E|I]b len Seg.
+ injection E as E1 E2;subst pp q.
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YAS x t ev tab b len P136);[|intros i Ii|exact Seg].
* apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
* apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(Yev x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YAS x t pp tab' b len Q136);[|intros i Ii|exact Seg].
* apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End QZq.

Module QaQ6.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import QaU Qax Qao QcR.


Import Qab QbB Qch QaOD Qj8 Qay QaH.
Definition YfM6(p:prog 64):=match p with Assign Global k(Op asm.Sub _) =>bool_decide(k=journal_key)|_=>false end.
Definition YinY(p:prog 64):=match p with Seq a _=>YfM6 a|_=>false end.
Example decrement_origins:Ypz YfM6 journal_body /\Ypz YinY YEQ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeVW {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start YbWJ s ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n.
Proof.
intros C At;destruct decrement_origins as(A & B).
destruct(Yks _ _ _ _ _ A C At eq_refl)as(body & AtBody & Step).
destruct(Yks _ _ _ _ _ B C AtBody eq_refl)as(head & AtHead & Enter).
change(child_run(Seq YbWJ journal_tail)body YbWJ s)in Step;inversion Step;subst.
change(child_run(While Qj8.journal_guard journal_body)head journal_body s)in Enter;inversion Enter;subst.
match goal with G:eval _ Qj8.journal_guard=Some(ValWord _),Nz:_<>n2w 0 |- _ =>
destruct(Yaj1 _ _ G Nz)as(snap & n & S & N & Less);exists n;split;[exact N|lia]end.
Qed.
End QaQ6.

Module Qa4e.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch Qao QcR.

Import Qj8 QauB ProtectedGlobal Qah QqC QaU Qax.

Import QbhS QaPb QaQ6 QaOD.
Definition Yf8T(p:prog 64):=match p with Assign Global k(Op asm.Add _)=>bool_decide(k=journal_key)|_=>false end.
Definition Ye2N(p:prog 64):=match p with If(Cmp asm.NotLower(Var Global k)(Var Global c))_ _=>bool_decide(k=journal_key)&&bool_decide(c=cap_key)|_=>false end.
Definition YcMe(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "trap_with").
Definition Yegn live p:=Ye2N p ||(live && keeps_key journal_key YcMe p).
Fixpoint checks_room(live:bool)(p:prog 64):bool:=
(negb(Yf8T p)||live) &&
match p with
|Seq a b=>checks_room live a && checks_room(Yegn live a)b
|If _ a b=>checks_room live a &&checks_room live b
|Dec _ _ _ a=>checks_room live a
|DecCall _ _ f _ a=>checks_room(live &&YcMe f)a
|While _ a=>checks_room false a
|Call(Some(_,Some(_,(_,a))))_ _=>checks_room false a
|_=>true end.
Definition Yehu(d:funname*(list(varname*shape)*(prog 64*shape))):=checks_room false(fst(snd(snd d))).
Example room_checks:forallb Yehu(functions guestAst)=true /\
forallb(entry_ok journal_key YcMe)(functions guestAst)=true /\
YeS Ye2N QG.entry_call=[QrK.journal_guard;YaAG].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst checks_room Yehu.
Lemma Yfzi {F}(s:state 64 F)f args b ls sh:
code s=Yi ->QJ.entry_call s f args b ls sh ->checks_room false b=true.
Proof.
intros C(vs & A & L & Tick);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
assert(Table:forall fs,forallb Yehu fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,rt)) ->checks_room false q=true).
{ intros fs T Found;rewrite FLOOKUP_FUPDATE_LIST in Found;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate Found];injection Found as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply forallb_forall with(x:=(f,(ps,(q,rt))))in T;assumption. }
apply(Table(functions guestAst));[exact(proj1 room_checks)|unfold Yi in D;exact D].
Qed.
Local Opaque Yi guestAst.
Definition has_room {F}(s:state 64 F):=exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbC.
Lemma YkTH {F}(start s t:state 64 F)live a:
code start=Yi ->YchD(globals start) ->reached QG.entry_call start a s ->
evaluate(a,s)=(None,t) ->(live=true ->has_room s) ->Yegn live a=true ->has_room t.
Proof.
intros C Seed At E Was H;unfold Yegn in H;apply orb_true_iff in H as[G|Old].
- pose proof(Yc9 Ye2N _ _ _ _ C At G)as Sites;rewrite(proj2(proj2 room_checks))in Sites.
destruct(Ykr0 start C Seed _ _ At)as(cap & V & Size);pose proof(YN _ _ C _ _ At)as Cs.
destruct Sites as[<-|[<-|[]]];[destruct(YaBs s t cap Cs V E)as(-> & n & N & L)|destruct(YaUF s t cap Cs V E)as(-> & n & N & L)];exists n;split;[exact N|lia|exact N|lia].
- apply andb_true_iff in Old as[On Keep];destruct(Was On)as(n & N & Size);exists n;split;[|exact Size].
rewrite(Yao _ _(proj1(proj2 room_checks))(a,s)(YN _ _ C _ _ At)Keep _ _ E);exact N.
Qed.
End Qa4e.

Module Qa4f.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch Qao QcR.

Import Qj8 QauB ProtectedGlobal Qah QqC QaU Qax.

Import Qa4e QaPb QaQ6 QaOD Qay QaH.
Local Opaque guestAst Yi.
Lemma YeWg {F}(start:state 64 F):
code start=Yi ->YchD(globals start) ->
forall p s,reached QG.entry_call start p s ->
exists live,checks_room live p=true /\(live=true ->has_room s).
Proof.
intros C Seed p s At;induction At as[|p u q z At IH Step].
{ exists false;split;[reflexivity|discriminate]. }
destruct IH as(live & Check & Room);pose proof(YN _ _ C _ _ At)as Cu.
destruct Step;cbn[checks_room Yf8T negb orb andb]in Check;repeat rewrite andb_true_iff in Check.
- exists live;split;[exact Check|exact Room].
- exists live;split;[tauto|exact Room].
- eexists;split;[exact(proj2 Check)|eapply YkTH;[exact C|exact Seed|eapply reached_child;[exact At|apply seq_left_run]|eassumption|exact Room]].
- exists live;destruct(negb _);split;tauto.
- exists false;split;[eapply Yfzi;eassumption|discriminate].
- exists false;split;[eapply Yfzi;eassumption|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists(live && YcMe f);split;[exact Check|].
intros Flag;apply andb_true_iff in Flag as[On Allowed];destruct(Room On)as(n & N & Size);exists n;split;[|exact Size].
pose proof(Yzm journal_key YcMe(proj1(proj2 room_checks))_ _ _ _ _ _ Cu H Allowed)as K.
lazymatch type of H0 with evaluate(?b,?en)=(_,?fin)=>change(FLOOKUP(globals fin)journal_key=Some(ValWord n));rewrite(Yao _ _(proj1(proj2 room_checks))(b,en)Cu K _ _ H0);exact N end.
Qed.
End Qa4f.

Module Qdqk.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import QqD Qdt QbP Qml Qb6 QG3 Qbfw QaET QAb Qaw QU Qb3.
Import alignment.
Import Qwv QcfT.
Import QcfU.
Import QNf Qj8 QaD Qa4f Q30.
Definition YhUX driver:=fold_left YNJ YeJu
(YeJF driver |+(strlit "state_restore",YgUN YbC)).
Local Opaque Yajo Ybkg YepP Yi Yh guestAst YaZ.




Definition YhUW:=YaZ(YhUX Yhrk)(strlit "process_message_call").
End Qdqk.

Module Qab1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Import Qbj QxK Qlg Qadt QbA Qek QQK QEv QEA QbIW QDH Qbq Qcc Q8Z Qbh Qq1 Qbeb.
Import Parameters.
Import QA3.
Import Qm0 QbRM QbyB QbB3 QboF Qbd9 Qa6o QbFE Qa88 Qo1 Q2W Qmf Qaf QyF.
Import QcfV Qa3R QbmL.
Import QqN.
Import Qq4 QNw QcY Qx3 Qwv.
Import Q30.
Import Qdqk.
Definition YfzZ:=Eval vm_compute in match YhUW with Some n=>n|None=>0 end.


Definition YhU1:=Y4F YfzZ Yav4.
Definition YhU0:=Eval vm_compute in match YhU1 with Some n=>n|None=>0 end.












Local Opaque YaZ YawR Ycj Y4F Ydj3 YfzZ YhU0 YbQr Yav4 YbO2 Ya3h.
End Qab1.

Module Qdql.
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
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP Qh9.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import QcD4.
Import Qm4.
Import QbCE Qbe Qi6.
Import QbD.
Import Q4S.

Import QbXb.

Import QbNG.
Import QbSh Qahf QbXa QbSi QbSj Qb2y Qb2z QbSk Qeg QcDB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ygjf {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(Yix u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(Yhac en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height FitsI FitsJ(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgiZ {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped x ->YG ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ybfn key a b,x)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(YaR9 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[YaR9 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ybrr key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ybrr;change(match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(YaR9 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ybfn in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Yix x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(YaYb a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Ygjf x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
* pose proof(Ygjf x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(YrN Ybez u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem YlrU {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yat5,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(Yads s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(YdqQ en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(YbzW,?st)]=>set(x:=st)in E end.
destruct(evaluate(YbzW,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yix last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YgiZ x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Yix u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yix u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YlrY {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(YaLn,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(Yads s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(Ye4 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Yat5,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yat5,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yix last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YlrU x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval(Yix u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yix u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YjRh {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaLn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(YrN _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YlrY x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YP _ _ _ _ Charge M)Fr(YrN _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YiET {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ybrf,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(Yads s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(YcSg false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ybrh,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ybrh,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "mx")(YVb false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Ya9i false i j)as Bound;cbn iota in Bound.
match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yix last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YgiZ x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YVb false i j)res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Yix u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yix u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YiE1 {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ybrg,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ybrg in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yavw,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(YrN Yavw s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live Branch Flow).
- pose proof(Ydul s x _ _ Q R Branch)as Facts.
pose proof(Ydum imm Small)as Fit;unfold YbYD in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(YiET x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first account storage(YP _ _ _ _ Branch M)Fr I J Bi Bj(Yix s x ev rec bs pl rows n bo arr tx log builder msg fence first account storage E Live)Run Flow).
Qed.
Theorem YiEP {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ybre,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
apply(Yix t5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage ltac:(congruence)).
exact(YiE1 s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Small eq_refl eq_refl(Yix s s5 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)E5 Flow).
Qed.
Lemma YiEL {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yaq7,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live E Good;unfold Yaq7 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YamN,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(YrN YamN s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[YamN Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(YiEP s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Imm Small Live E Good).
Qed.
Theorem YiEY {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(YaG4,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(Yads s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(YdnD en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(Yaq7,?st)]=>set(x:=st)in E end.
destruct(evaluate(Yaq7,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yix last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YiEL x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval Small(Yix u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as <- <-;match goal with |- Yg2 ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yix u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YjQ9 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))YaG4,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(YrN _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YiEY x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YP _ _ _ _ Charge M)Fr(YrN _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End Qdql.

Module QbaW.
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
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Q2A QbNs Qb8O QGs Qr9.
Import Qdql QiD.
Theorem YfWD {F}(s t:state 64 F)b bs pl rows n bo arr tx log builder msg fence first:
(b=231 \/b=232) ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->
YlD bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(Yz,s)=(None,t) ->YlD bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Choices Fetch M(ev & rec & a & st & Fr & Low & Gap & Live)Call.
exists ev,rec,a,st;refine(conj Fr(conj Low(conj Gap _))).
apply(YaO7 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in *.
pose proof(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
destruct Choices as[E|E];subst b.
- apply(YcZm en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_swapn")=Some([],(Yh guestFn_op_swapn,One)))by(vm_compute;reflexivity);rewrite H;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;exact(YjRh entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yix en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
- apply(YcZm en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_exchange")=Some([],(Yh guestFn_op_exchange,One)))by(vm_compute;reflexivity);rewrite H;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;exact(YjQ9 entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yix en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
Qed.
End QbaW.

Module Qbb9.
Import Base Classical.
Import words.
Import QiD QboX QGO Qer Qeg QeL Qd6.
Import panSem.
Open Scope N_scope.
Definition Yc51:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.

 
Definition YfII(i:nat):=
if List.existsb(Nat.eqb i)Yc51 then true
else Ybt8(N.of_nat i).
Lemma YlJB:List.forallb YfII(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlKx {F}(s:state 64 F)(op:word 8):~YaSB s op ->List.In(N.to_nat(w2n op))Yc51.
Proof.
intros Other.
pose proof YlJB as Check.
apply List.forallb_forall with(x:=N.to_nat(w2n op))in Check.
2:{ apply List.in_seq;pose proof(w2n_lt op)as Bound;change(w2n op<256)in Bound;lia. }
unfold YfII in Check;rewrite N2Nat.id in Check.
destruct(List.existsb _ _)eqn:E.
- apply List.existsb_exists in E as(i & Inside & Equal).
apply Nat.eqb_eq in Equal;now rewrite Equal.
- exfalso;apply Other;left;now left.
Qed.
End Qbb9.

Module Qblu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QiD QM0 Qep Qcz Qh8 QmV QeO QB2.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@YlD F bs pl rows n bo arr tx log builder msg fence first.


End Finish.
End Qblu.

Module Qbnh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QiD QM0 Qep Qcz Qh8 QmV QeO QB2.
Import extra.
Import QaV QzF Qamn Qnr QaH Qdt Qblu.


Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@YlD F bs pl rows n bo arr tx log builder msg fence first.




End Finish.
End Qbnh.

Module Qbni.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QcR QiD.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.


End Initialized.
End Qbni.

Module Qbpn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QcR QiD.
Import QbaW Qbb9 Qbnh Qbni Qblu Qep QmV Qcz QaV.
Definition YkGz:=List.filter(fun i=>negb(Nat.eqb i 231 || Nat.eqb i 232))Yc51.


Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@YlD F bs pl rows n bo arr tx log builder msg fence first.


End DriverRows.
End Qbpn.

Module QawN.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Import QDx QDa Qlt Qoa Qaw Qw3 Qff Qee QaL.
Import QIU QnH QHH QpY Qfo Qt2.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QHO Qch QAq QbD.

Import QIo QGe QEL QEG QIb Qao QaU.
Import QDu QIa Qdq Qx7 QZ.
Import QDJ QIW QIV QEa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Division.
Variable wide:bool.
Let arith_body:=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Example arith_writers_checked:effect_body YawI(fun _ _=>false)(returning_tree Ybwl 12)arith_body=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Definition YhDz {F}(en:state 64 F) (ws:word64):=
(forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->
exists p,Ya u(strlit "p")p /\w2n p+64<=w2n ws+640) /\
(forall u,reached arith_body en QAq.scan_body u ->exists buf m,
FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\Ya u(strlit "u")buf /\Ya u(strlit "m")m /\
YNW u(strlit "d") /\w2n m<=16).
Theorem YhDG {F}(en z:state 64 F)ws a rv:
mapped en ->w2n ws+640<=w2n a ->YhDz en ws ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound(Pack & Dig)Run.
assert(Front:YaKn arith_body en a Ybwl).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Pack _ At)as(p & Ptr & Fit).
apply(Ycnd _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(YcEd u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(Dig _ At)as(buf & m & W & U & L & N & Cap).
exact(YeON u t ws buf m a v(path_mapped _ _ _ _ M At)W U L N Cap Bound Body). }
exact(YaGb _ en a(proj1 M)YawI(fun _ _=>false)
(returning_tree Ybwl 12)(Yb9s _ _ en a(proj1 M)Front 12)(Yb29 _ en a)
ltac:(intros;discriminate)_ arith_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.

Theorem Yfq4 {F}(en u:state 64 F):code en=Yi ->
reached arith_body en QAq.scan_body u ->exists buf m,Ya u(strlit "u")buf /\Ya u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI false)(fun _=>false)(fun f=>bool_decide(f=Y3b false))Decls Parents _ en u _ C
(ltac:(destruct wide;reflexivity):excludes_site(YhI(YafI false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(YaT _ _ All arith_body _ _ _ C ltac:(destruct wide;reflexivity)At)as Good.
assert(Count:YbzQ args=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
change(negb(YbzQ args)=false)in Good;now apply negb_false_iff in Good. }
destruct(Yfce st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(YbPp,(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YN _ _ C _ _ At)in Lookup.
destruct(Yeox _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qdq QEL.
Theorem YhDy {F}(en z:state 64 F)ws a rv:
mapped en ->FLOOKUP(globals en)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->
exists p,Ya u(strlit "p")p /\w2n p+64<=w2n ws+640) ->
(forall u,reached arith_body en QAq.scan_body u ->YNW u(strlit "d")) ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(YhDG en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(Yfq4 en u(proj1 M)R)as(buf & m & U & L & Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)Yg3=Some(ValWord ws)).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 M)
(ltac:(destruct wide;reflexivity):keeps_key Yg3 YJm arith_body=true)R));exact W.
Qed.

Theorem Yfq5 {F}(start en u:state 64 F):
code start=Yi ->reached QG.entry_call start arith_body en ->
reached arith_body en QAq.scan_body u ->YNW u(strlit "d").
Proof.
intros C Root R;pose proof(YN _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI false)(fun _=>false)(fun f=>bool_decide(f=Y3b false))Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(YhI(YafI false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All & Safe & Four & Wide);pose proof(YaT _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:Yc7R p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with Ydv0 ?q=false=>change(negb(Yc7R q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc9 _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=Y3b false /\ YbLA=args)in Call;destruct Call as[_ <-].
exact(Yclt st(strlit "b")8 _ _ _(YN _ _ C _ _ Full)Entry(YdO0 _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(Yc9 _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];
destruct Call as[_ <-];[exact(Yclt st(strlit "m")4 _ _ _(YN _ _ C _ _ Full)Entry(Ycxq true _ _ C Full))|
exact(Yclt st(strlit "m")16 _ _ _(YN _ _ C _ _ Full)Entry(Ycxq false _ _ C Full))].
Qed.

Theorem Yc3J {F}(start en z:state 64 F)ws a rv:
mapped start ->reached QG.entry_call start arith_body en ->
FLOOKUP(globals en)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(YhDy en z ws a rv Me W Room);[|intros u R;exact(Yfq5 start en u(proj1 M)Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI true)(fun _=>false)(fun f=>bool_decide(f=Y3b true))Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(YhI(YafI true)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All & Safe & Pack);pose proof(YaT _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YcHj p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with Ydv1 ?q=false=>change(negb(YcHj q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)Yg3=Some(ValWord ws))by
(rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _ Ce(ltac:(destruct wide;reflexivity):keeps_key Yg3 YJm arith_body=true)At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc9 _ _ _ _ _(proj1 M)Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]];
[exact(YcqL false start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)|exact(YcqL true start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k & _ & P);pose proof(Yc9 _ _ _ _ _(proj1 M)Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(Yc2F k start st args ls rt ws(proj1 M)Full Wst Call Entry Fit).
Qed.

End Division.
End QawN.

Module QcFD.
Import QEH QM5 QaA.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU.
Import QPB QtZ Qap QbA QfY QsA QbbW Q2z.
Import Qa6 Qf8 Qbc QaG Qaq QbR7 QgW Qcd QeE Qcj.
Import QpP.
Lemma YhJp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeH s hp child a b ->Ybf s child msg ->YG child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
YeH t hp child a b /\Ybf t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(Yb9V s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A & B).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Ykg bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaM s hp r ->Yat owns r ->YaM t hp r).
{ intros r Row Sep;apply(Yed s t hp r Row Dom Byte);intros base len addr Seg(Start & End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(Yat9 s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).

assert(KeepC:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Around;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Around;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeH;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybf in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdN Qeg QdX Qcf QaE QbF QzF QiD.
Theorem YeFA {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
YG ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte W((Ev & Cur & Empty & St) & G & (hp & Rows) & Links).
pose proof(YhJp s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt & Lt).
pose proof(YkXm s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Small;unfold Yj;apply W.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya0,YD,Ybd,Yge in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QcFD.

Module QbJL.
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
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU QH3 QbtD QAq QbqU QEL Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcrN Qav QaB Qx7 QAq QEG QbCm QbCn QfI QQ QaX QbqU QbtD.
Import extra.
Import QI1 QIt QKy QEL QFS Qa0 Qaa QaM QGX QGe QG QFF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QawN QcFD Qeg Qa2 Qom QavI Qj6 Qdq QaV.
Definition arithmetic_kernel(wide:bool):=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Theorem YgLg {F} wide(start s t:state 64 F)ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:
mapped start ->reached QG.entry_call start(arithmetic_kernel wide)s ->YG ev ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n bs ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(arithmetic_kernel wide,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M At Fr Ws Fit L Run Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro key.
exact(YbD key _(Ybw key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YeFA s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Gl Dom Byte);[|exact L].
intros addr Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yc3J wide start s t ws addr rv M At Ws ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End QbJL.

Module QZS.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Definition division_boundary(f:mlstring):=YcE f || bool_decide(f=strlit "u256_divmod") || bool_decide(f=strlit "u256_mulmod").
Definition Yavl op:=YvU division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma YcHH site f args:YcE f=true ->YJ site f args ->
YcC Yz s P site f args.
Proof.
intros Check Here;pose proof(path_mapped _ _ _ _ M Root)as Ms.
intros x p ls rt o z Visit((Ex & Cur & Empty & St) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(Ye8T x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdMB(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Yoe x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUs(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Yoe x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma Yfre site f args:division_boundary f=true ->YJ site f args ->
YcC Yz s P site f args.
Proof.
intros B Here;unfold division_boundary in B;repeat rewrite orb_true_iff in B.
destruct B as[[Stack|Div]|Mul];[exact(YcHH _ _ _ Stack Here)|apply bool_decide_spec in Div;subst f|apply bool_decide_spec in Mul;subst f];
intros x p ls rt o z Visit L Enter Run Good;
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C;
pose proof Enter as(vs & _ & Look & _).
- assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(arithmetic_kernel false,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(arithmetic_kernel false)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
apply(YgLg false start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(Yn _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(Yix x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yg3 YJm Yz=true)Entry));exact Ws.
- assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(arithmetic_kernel true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(arithmetic_kernel true)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
apply(YgLg true start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(Yn _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(Yix x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yg3 YJm Yz=true)Entry));exact Ws.
Qed.
Theorem YhDN(t:state 64 F)op:
Yavl op=true ->eval s Yan=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YaO7 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold Yavl,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in *;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YtX Yz s P Transport _(Yoq _ _ P Transport division_boundary Yfre Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End ArithmeticDispatch.
Example arithmetic_dispatch_bytes:List.forallb(fun i=>Yavl(n2w i))[4;5;6;7;9]=true.
Proof. vm_compute;reflexivity. Qed.
End QZS.

Module Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QcR QiD.
Import QbaW Qbb9 Qbnh Qbni Qblu Qep QmV Qcz QaV.
Import Qbpn.
Import SourceSemantics.
Import QZS Qnz QcM Qau Qaj Qdq.
Definition YcfP:list N:=[4;5;6;7;9].
Definition YhyZ:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))YcfP))YkGz.




Theorem Ygaq input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->List.In(w2n op)YcfP ->
eval s Yan=Some(ValWord(w2w(op:word 8))) ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(Yz,s)=(None,t) ->YlD bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev & rec & a & b & Fr & Lo & Gap & L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(Y3B input ctxt s0 k s D Site)as(block & ws & B & W & Fit).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YhDN start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End Q6W.

Module QaQ7.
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
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import Qis Qa3.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->Yha root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem YaAd:YeM Ysa allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->YaU r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YJ site f args ->Yha root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D & B);apply(Get t D B).
eapply(ProofBatch0063.Qis.YbgE root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End QaQ7.

Module Qdqm.
Import QEH QM5 QaA.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU.
Import QPB QtZ Qap QbA QfY QsA QbbW Q2z.
Import Qf8 Qbc QaG Qaq QbR7 QgW Qcd QeE Qcj.
Import QpP.
Import QdN Qeg QdX Qcf QaE QbF QzF QiD.
Import QD8 Qdl Q39 Qa6 Qaz.
Theorem Yjt0 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b ret:
YG ev ->code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr C Key Ord((Ev & Cur & Empty & St) & G & (hp & Rows) & Links)Run.
destruct Ord as(Lo & Hi).
destruct(Yjn s t(YE bs)ret C Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YaaA s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr(conj Lo Hi)Dom Byte W)as(Rt & Lt).
pose proof(Yatw s t _ _ _ _ _ _ _ _ _ _ _ _ G Lo Hi Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Small;unfold Yj;apply W;right.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya0,YD,Ybd,Yge in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qdqm.

Module Qdqn.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import Qdqm Qby Qaz Qb4 QhF Qom.
Definition Yldj(f:mlstring):=bool_decide(f=strlit "sk_make").
Section TransientRead.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis Ms:mapped s.
Hypothesis Fr:YG ev.
Hypothesis Order:Yah bs tx.
Hypothesis Keys:forall q u,reached Yz s q u ->installed_key_address u.
Lemma YlCy:YdX Yz s P(Yh guestFn_get_transient_storage).
Proof.
refine(YtX Yz s P(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)Yldj _ Ms _ _).
2:vm_compute;reflexivity.
intros site f args Check Here x p ls rt r z At L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(YN _ _(proj1 Ms)_ _ At)as C.
assert(D:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
destruct(Keys _ _ At)as(bs' & B & K).
pose proof L as(_ & (hp & old & fresh & warm & Ptr & Al & Limit & BsF & TxF & Mf & Top & First & Bs & _) & _).
rewrite Bs in B;injection B as <-.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- apply(Yjt0(set_locals ls(dec_clock x))z ev rec bs pl rows n bo arr tx log builder msg fence first a b ret Fr C K Order);[exact(Yix x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
Qed.
End TransientRead.
End Qdqn.

Module Qdqo.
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
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a && nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) && nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) && match k with Some(_,Some(_,(_,h)))=>nocall f h |_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F)q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F)q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~YJ q f args.
Proof.
destruct q;cbn[nocall YJ];intros N H;try exact H;destruct H as[-> _];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F)q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p /\u=s) \/exists v,eval s e=Some v /\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
 
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F)k v:code s=Yi ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key /\code(set_var k v(set_locals(locals s)z))=Yi.
Proof.
intros C(vs & _ & L & _)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(Ybw key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Import Qnf QcFD Qeg QhF Qom QaV.
Theorem YlmS {F} fn(e u z:state 64 F)q args body ls rt r(ev rec kb:word 64)bs pl rows n bo arr tx log builder msg fence first a b:
List.In fn YFM ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
YG ev ->lreach(Yh fn)e q u ->YJ q(strlit "u256_to_be32")args ->entry_call u(strlit "u256_to_be32")args body ls rt ->
let en:=set_locals ls(dec_clock u)in
Yg2 en ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(body,en)=(r,z) ->Yaf r ->Yg2 z ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros In C Kb Bound Fr R Here En en Live Run Flow;unfold en in *.
assert(Cu:code u=Yi)by exact(YcV _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YgfC fn e u q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock u))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:Ya entry YNh kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaSo entry z kb rv Ce Out ltac:(pose proof(w2n_lt bs);lia)Run)as(Gl & W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YeFA entry z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[intros;apply W;right;lia|exact Live].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
End Qdqo.

Module Qdqp.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS QaQ7 Qdqn Qd1 Qis Qa3 Qnf Qdqo Qb4.
Definition Yfeo f:=YcE f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example tload_callees_checked:YeM Ysa Yfeo(Yh guestFn_op_tload)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tload.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Hypothesis Order:Yah bs tx.
Hypothesis Keys:forall q u,reached Yz s q u ->installed_key_address u.
Theorem YlyM e kb:
reached Yz s(Yh guestFn_op_tload)e ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
forall r z,P e ->evaluate(Yh guestFn_op_tload,e)=(r,z) ->YaU r ->P z.
Proof.
intros At Kb Fit;pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(path_mapped _ _ _ _ Ms At)as Me.
refine(YaAd _ e P(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)Yfeo _ Me tload_callees_checked).
Unshelve.
intros site f args Check Here x p ls rt o z Reach L En Run Flow.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Reach))as Visit.
unfold Yfeo in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Emit]|Get].
- exact(YcHH start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here x p ls rt o z Visit L En Run Flow).
- apply bool_decide_spec in Emit;subst f.
exact(YlmS guestFn_op_tload e x z site args p ls rt o ev rec kb bs pl rows n bo arr tx log builder msg fence first a b(or_intror(or_intror(or_introl eq_refl))) (proj1 Me)Kb Fit Fr Reach Here En(Yix x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)Run Flow).
- apply bool_decide_spec in Get;subst f.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _(proj1 Ms)_ _ Visit)D Look)as ->.
eapply(YlCy s ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Fr Order Keys).
+ eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En].
+ exact(Yix x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
+ exact Run.
+ destruct o;exact Flow || exact Logic.I.
Qed.
End Tload.
End Qdqp.

Module Qbrm.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS Qdqp Qb4 Q6C QR6.
Definition Yfen(f:mlstring):=bool_decide(f=strlit "op_tload").
Definition Yfep op:=YvU Yfen 1 op.
Example tload_dispatch_checked:Yfep(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Section TloadDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Hypothesis Order:Yah bs tx.
Hypothesis Keys:forall q u,reached Yz s q u ->installed_key_address u.
Variable kb:word 64.
Hypothesis Kb:FLOOKUP(globals s)Yd2=Some(ValWord kb).
Hypothesis Fit:w2n kb+32<=w2n bs.
Lemma YlyX site f args:Yfen f=true ->YJ site f args ->YcC Yz s P site f args.
Proof.
intros Check Here x p ls rt o z Visit L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(YN _ _(proj1 M)_ _ Root)as Cs.
assert(D:FLOOKUP Yi(strlit "op_tload")=Some([],(Yh guestFn_op_tload,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Cs _ _ Visit)D Look)as ->.
set(e:=set_locals ls(dec_clock x))in *.
assert(At:reached Yz s(Yh guestFn_op_tload)e)by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]).
refine(YlyM start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr Order Keys e kb At _ Fit o z(Yix x e ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)Run _).
- change(FLOOKUP(globals e)Yd2=Some(ValWord kb));rewrite(proj2(Yam _ _(proj1(proj2(proj2 evm_startup_checks)))_ _ _ _ Cs(eq_refl:keeps_key Yd2 YbIZ Yz=true)At));exact Kb.
- destruct o;exact Flow || exact Logic.I.
Qed.
Theorem YlyR(t:state 64 F)op:
Yfep op=true ->eval s Yan=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YaO7 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold Yfep,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in *;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YtX Yz s P Transport _(Yoq _ _ P Transport Yfen YlyX Ms 1)Ms leaf Check en r z At _ Body _).
- exact(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End TloadDispatch.
End Qbrm.

Module Qa02.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QcI QaD2 Qba QcG Qct Qdg Qd8.
Local Abbreviation txkey:=(strlit "ts").
Definition Yd25:=Yaql txkey 72.
Definition Yff1:=YbG3 txkey 72.
Example tx_attempt_checks:
forallb(YaE Yff1 Ydm)(functions guestAst)=true /\
excludes_site Yff1 Ydm Yec=true /\
forallb(YaE Yd25 Qct.writer_family)(functions guestAst)=true /\
forallb(entry_ok txkey Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfkY(low:N)(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g txkey=Some(ValWord w) /\(w=n2w 0 \/low<=w2n w).
Lemma YlDY {F}(s:state 64 F)low:code s=Yi ->YjF(Ykk low)s ->YVZ(YfkY low)0(YbbW txkey 72)s.
Proof.
intros C(hp & Hp & Floor)r t Run Ok Low(old & Old & OldRange).
unfold YbbW in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72)])as[[p[ls rt]]|]eqn:L;[|injection Run as <- <-;contradiction].
destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(proj2(proj2(proj2 tx_attempt_checks)))as Callees.
assert(G:FLOOKUP(globals fin)txkey=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yao _ _ Callees(body,entry)C ltac:(apply(YbJG _ _ _ _ _ _ Callees Yet);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as <- <-;contradiction || (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <- <-|injection Run as <- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdK entry fin(n2w 72)v C eq_refl Body)as(ptr & Start & Space & End & -> & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as <-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|right;exact(proj1 Floor)].
Qed.
Theorem Yff0 {F}(st:state 64 F)low:code st=Yi ->YjF(Ykk low)st ->
FLOOKUP(globals st)txkey=Some(ValWord(n2w 0)) ->forall p s,reached Yec st p s ->YfkY low(globals s).
Proof.
intros C Floor Zero;destruct tx_attempt_checks as(Closed & Safe & Obs & Callees).
apply(Ydxz[txkey] (YfkY low)).
- intros g h Same(w & W & Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact C.
- intros p s At Simple;pose proof(YaT _ _ Closed _ _ _ _ C Safe At)as Good.
unfold Yff1,YbG3 in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key txkey(fun _=>true)p)eqn:Keeps;[left;intros k[<-|[]];exact Keeps|right].
assert(Mark:Yd25 p=true)by(unfold Yd25;destruct(Yaql txkey 72 p);[reflexivity|discriminate Good]).
pose proof(YfxC _ _ _ Mark)as E;subst p.
apply YlDY;[exact(YN _ _ C _ _ At)|].
exact(Yo8 Yd25 Yec st s _ low Obs C(proj1(proj2 initialized_tail_checked))Floor At Mark).
- exists(n2w 0);auto.
Qed.
End Qa02.

Module Qa03.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qan Qab.
Import Qdo Qats Qdq.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import alignment.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YlEr:prog 64:=Seq(Assign Global(strlit "ts")(Const(n2w 0)))(panLang.Return(Const(n2w 0))).
Definition YlEq(p:prog 64):=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ts")|_=>false end.
Example tx_zero_reached:prefix_target YlEq[] (Yh guestFn_state_init)=Some YlEr.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylkc {F}(s t:state 64 F)ret:evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intro Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ tx_zero_reached root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl;rewrite Gl.
destruct(YaB(Assign Global(strlit "ts")(Const(n2w 0)))_ u last ret eq_refl Whole)as(e & T & Done).
change(evaluate(panLang.Return(Const(n2w 0)),e)=(Some(panSem.Return ret),last))in Done;rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T;cbn[evaluate_body eval]in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T].
cbn[empty_locals set_locals set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YeAt input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->FLOOKUP(globals st)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ylkc _ _ _ Run).
Qed.
End Qa03.

Module QuH.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qan Qab.
Import Qdo Qats Qdq.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import alignment.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa02 Qa03 Qb4 QaD QeH Qaz Qht Qa6.
Theorem Yfb input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yy ->Yah bs tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(YBd start st M(Yad _ _ _ D)Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:YjF(Ykk(w2n(YE block)+64))st).
{ exists stop;split;[exact Pt|unfold Ykk;lia]. }
destruct(Yff0 st _ Cs Floor(YeAt input ctxt s0 k st D Visit)_ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-;split;[exact(YlI _ Limit)|].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
End QuH.

Module QGB.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qan Qab.
Import Qdo Qats Qdq.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import alignment.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb4.
Theorem Ylm input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
reached Yz s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QGB.

Module Qaam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QcR QiD.
Import QbaW Qbb9 Qbnh Qbni Qblu Qep QmV Qcz QaV.
Import Qbpn.
Import SourceSemantics.
Import QZS Qnz QcM Qau Qaj Qdq.
Import Q6W Qbrm QuH Qawa QGB.
Definition YhzE:=List.filter(fun i=>negb(N.eqb(N.of_nat i)92))YhyZ.




Theorem Ygbh input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->w2n op=92 ->
eval s Yan=Some(ValWord(w2w(op:word 8))) ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(Yz,s)=(None,t) ->YlD bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev & rec & a & b & Fr & Lo & Gap & L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(YJf input ctxt s0 k s D Site)as(block & key & Al & B & K & Space).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BsF ltac:(lia))as Ord.
assert(Op:w2w op=(n2w 92:word 64))by(unfold w2w;now rewrite In).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YlyR start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr Ord(fun q u=>Ylm input ctxt s0 k s q u D Site)key K ltac:(lia)t _ tload_dispatch_checked Fetch Lo Gap L Call).
Qed.
End Qaam.

Module QaiT.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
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
Import Qaq Qbm Qcq QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Lemma Ydcm {F}(s:state 64 F)hp r(bs:word 64)base len:
Ybb s hp r ->YV r base len ->
YS(n2w 88)(w2n bs+80-88)base len ->w2n bs+80<=w2n base.
Proof.
intros(Base & Width & Wide & Rep)Seg Sep.
destruct(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold YS in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma YkXn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

Yak s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall row,List.In row(block_rows++[YaC]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Gl Dom Byte Fields W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len(Ykg bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(Ydcm s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QaiT.

Module QcXX.
Import QEH QM5 QaA.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU.
Import QPB QtZ Qap QbA QfY QsA QbbW Q2z.
Import Qa6 Qf8 Qbc QaG Qaq QbR7 QgW Qcd QeE Qcj.
Import QpP.
Import QaiT.
Lemma YhLq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeH s hp child a b ->Ybf s child msg ->YG child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
YeH t hp child a b /\Ybf t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(Yb9V s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A & B).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Ykg bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaM s hp r ->Yat owns r ->YaM t hp r).
{ intros r Row Sep;apply(Yed s t hp r Row Dom Byte);intros base len addr Seg(Start & End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(Ydcm s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).

assert(KeepC:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Around;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Around;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeH;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybf in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdN Qeg QdX Qcf QaE QbF QzF QiD.
Theorem Yjtf {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
YG ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaC]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte Fields W((Ev & Cur & Empty & St) & G & (hp & Rows) & Links).
pose proof(YhLq s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt & Lt).
pose proof(YkXn s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte Fields W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Small;unfold Yj;apply W.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya0,YD,Ybd,Yge in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QcXX.

Module QQB.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QcXX QtO QaO QZS QbL QhF Qom Qbb Qcq Qa9.
Definition Ya17 f:=YcE f || bool_decide(f=strlit "track_ancestor_access").
Definition YaiF op:=YvU Ya17 5 op.
Example ancestor_byte_checked:YaiF(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section AncestorDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Lemma YhCj site f args:Ya17 f=true ->YJ site f args ->YcC Yz s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Stack|Action];[exact(YcHH start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here)|].
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(D:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ D Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- pose proof L as(_ & (hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & _) & _).
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YW7 en z bs off(n2w 0)ret Bs Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(Gl & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yjtf en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte).
+ intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yif 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Off:record_offset row<=72)by lia.
refine(proj2(YW7 en z bs off _ ret Bs Of Bound _ Run));rewrite Yq by lia;lia.
+ intros addr Above;assert(Away:w2n bs+72<=w2n addr)by lia;exact(proj2(YW7 en z bs off addr ret Bs Of Bound(or_intror Away)Run)).
+ exact(Yix x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 6) (Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
Theorem YhB6(t:state 64 F)op:
YaiF op=true ->eval s Yan=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YaO7 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YaiF,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in *;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YtX Yz s P Transport _(Yoq _ _ P Transport Ya17 YhCj Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End AncestorDispatch.
End QQB.

Module Qab2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Import QcR QiD.
Import QbaW Qbb9 Qbnh Qbni Qblu Qep QmV Qcz QaV.
Import Qbpn.
Import SourceSemantics.
Import QZS Qnz QcM Qau Qaj Qdq.
Import Q6W Qbrm QuH Qawa QGB.
Definition YhR4(bytes:list nat) {F}(start:state 64 F):Prop:=
forall x y,reached QG.entry_call start Ycq x ->evaluate(start_call,x)=(None,y) ->
exists bs pl rows n bo arr tx log builder msg fence first,
let live:=YlD bs pl rows n bo arr tx log builder msg fence first in
live y /\ forall head,reached QG.entry_call start driver head ->Yl head=Yl y ->
(forall s ep,reached driver head Ybv s ->Ya s(strlit "done")(n2w 1) ->live s ->
evaluate(epilogue_call,s)=(None,ep) ->~YWZ s ->live ep) /\
(forall en r z,reached driver head finish_body en ->live en ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->live z) /\
(forall s t(op:word 8),reached driver head Yz s ->eval s Yan=Some(ValWord(w2w op)) ->
List.In(N.to_nat(w2n op))bytes ->~YaSB s op ->
evaluate(Yz,s)=(None,t) ->live s ->live t).
Definition Yd5E(bytes:list nat)(done:N):=List.filter(fun i=>negb(N.eqb(N.of_nat i)done))bytes.
End Qab2.

Module Qacm.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Definition YhyX:=Yd5E YhzE 64.
End Qacm.

Module Q8K.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS Qkp Qom.
Definition Yd2I f:=division_boundary f || bool_decide(f=strlit "trap_with").
Definition Yffv op:=YvU Yd2I 5 op.
Section TrapDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma YlCF site f args:Yd2I f=true ->YJ site f args ->YcC Yz s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(Yfre start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr ws Ws Fit site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof En as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C YLJ Look)as ->.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction;exfalso.
- exact(YNE _ _ _ Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YjP _(Yju 1) (Yh guestFn_trap_with)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
Qed.
Theorem YlCE(t:state 64 F)op:
Yffv op=true ->eval s Yan=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YaO7 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold Yffv,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in *;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YtX Yz s P Transport _(Yoq _ _ P Transport Yd2I YlCF Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End TrapDispatch.
Example blobbasefee_checked:Yffv(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Q8K.

Module QacG.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Definition Yhy4:=Yd5E YhyX 74.
End QacG.

Module QcXY.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Import QDx QDa Qlt Qoa Qaw Qw3 Qff Qee QaL.
Import QIU QnH QHH QpY Qfo Qt2.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QHO Qch QAq QbD.

Import QIo QGe QEL QEG QIb Qao QaU.
Import QDu QIa Qdq Qx7 QZ.
Import QDJ QIW QIV QEa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QFF QIo QIa QDu QauX.
Definition Yfny:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example add_path_checked:unique_route Yfny(Ycwt 10)(Yh guestFn_u256_addmod)(Ybwk 10) /\branch_slot_route(strlit "m")Yfny(Yh guestFn_u256_addmod)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhxl {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start(Ybwk 10)s ->YNW s(strlit "m").
Proof.
intros C At;destruct add_path_checked as(U & Slot).
destruct(Ye9 _ _ _ _ _ _ U C At)as(v & V & Path).
pose proof(YcgZ _ _ _ _ _ _ _ U Slot(YN _ _ C _ _ V)Path)as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(YdNG,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(YgBF _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
Definition YfRt(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Y3b false)|_=>false end.
Example four_division_sites:YeS YfRt QG.entry_call=[YaXG;Ybwk 10;Ybwk 4;Ybwk 16].
Proof. vm_compute;reflexivity. Qed.
Theorem YjcI {F}(start u:state 64 F):code start=Yi ->
reached QG.entry_call start(Ybqu false)u ->exists m,Ya u(strlit "m")m /\w2n m<=16 /\YNW u(strlit "d").
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI false)(fun _=>false)(fun f=>bool_decide(f=Y3b false))Decls Parents QG.entry_call start u _ C eq_refl eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YfRt p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(Yc9 _ _ _ _ _ C At Mk)as In;rewrite four_division_sites in In;destruct In as[<-|[<-|[<-|[<-|[]]]]].
- change(strlit "digits_divmod"=Y3b false /\ YbLA=args)in Call;destruct Call as[_ <-].
destruct(YbFG st(strlit "b")(n2w 8)_ ls rt(YN _ _ C _ _ At)(YdO0 _ _ C At)Entry)as(_ & L & N);exists(n2w 8);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(YbFG st(strlit "m")(n2w 10)_ ls rt(YN _ _ C _ _ At)(Yhxl start st C At)Entry)as(_ & L & N);exists(n2w 10);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(YbFG st(strlit "m")(n2w 4)_ ls rt(YN _ _ C _ _ At)(Ycxq true start st C At)Entry)as(_ & L & N);exists(n2w 4);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(YbFG st(strlit "m")(n2w 16)_ ls rt(YN _ _ C _ _ At)(Ycxq false start st C At)Entry)as(_ & L & N);exists(n2w 16);split;[exact L|split;[vm_compute;discriminate|exact N]].
Qed.
End QcXY.

Module Qdqq.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Import QDx QDa Qlt Qoa Qaw Qw3 Qff Qee QaL.
Import QIU QnH QHH QpY Qfo Qt2.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QHO Qch QAq QbD.

Import QIo QGe QEL QEG QIb Qao QaU.
Import QDu QIa Qdq Qx7 QZ.
Import QDJ QIW QIV QEa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJk QJs QcXY QawN Qdq QAq QGX QEL.

Definition add_store de dv:=add_mark add_high_one(panLang.Store de dv)||add_mark add_high_zero(panLang.Store de dv).
Example add_body_checked:effect_body YawI add_store(returning_tree Ybwl 12)(Yh guestFn_u256_addmod)=true.
Proof. vm_compute;reflexivity. Qed.
Example high_add_sites k:YeS(add_mark(if k:bool then add_high_one else add_high_zero))QG.entry_call=[YcGY(if k then add_high_one else add_high_zero)].
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma Yfnw {F} k(start s t:state 64 F)ws addr r:
let site:=YcGY(if k:bool then add_high_one else add_high_zero)in
code start=Yi ->reached QG.entry_call start site s ->FLOOKUP(globals s)Yg3=Some(ValWord ws) ->
w2n ws+640<=w2n addr ->evaluate(site,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros site C At W Bound Run.
pose proof(YfnA _ start s ws C At W)as U.
set(off:=if k then 64 else 72);set(v:=if k then 1 else 0).
assert(Shape:site=panLang.Store(Op asm.Add[Var Local(strlit "u");Const(n2w off)])(Const(n2w v)))by(destruct k;reflexivity);rewrite Shape in Run.
assert(Ad:eval s(Op asm.Add[Var Local(strlit "u");Const(n2w off)])=Some(ValWord((ws+n2w 424)+n2w off)%w)).
{ apply(YamU(strlit "u")_ off s _);[destruct k;reflexivity|exact U]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ad in Run;cbn[eval ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec _)in Run;[injection Run as <- <-|injection Run as <- <-;reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Ne];[|reflexivity].
exfalso;apply(f_equal w2n)in Eq;assert(S:off<=72)by(destruct k;vm_compute;discriminate);pose proof(w2n_lt addr);rewrite !Yq in Eq by(rewrite ?Yq by lia;lia);lia.
Qed.
End Qdqq.

Module QaxX.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Import QDx QDa Qlt Qoa Qaw Qw3 Qff Qee QaL.
Import QIU QnH QHH QpY Qfo Qt2.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QHO Qch QAq QbD.

Import QIo QGe QEL QEG QIb Qao QaU.
Import QDu QIa Qdq Qx7 QZ.
Import QDJ QIW QIV QEa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJk Qdqq QJs QcXY QawN Qdq QAq QGX QEL.
Theorem YiWo {F}(en u:state 64 F):code en=Yi ->
reached QG.entry_call en QAq.scan_body u ->exists buf m,Ya u(strlit "u")buf /\Ya u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI false)(fun _=>false)(fun f=>bool_decide(f=Y3b false))Decls Parents _ en u _ C
(ltac:(reflexivity):excludes_site(YhI(YafI false)(fun _=>false))(fun _=>true)QG.entry_call=true)ltac:(reflexivity)R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(YaT _ _ All QG.entry_call _ _ _ C ltac:(reflexivity)At)as Good.
assert(Count:YbzQ args=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
change(negb(YbzQ args)=false)in Good;now apply negb_false_iff in Good. }
destruct(Yfce st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(YbPp,(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YN _ _ C _ _ At)in Lookup.
destruct(Yeox _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Local Abbreviation Yww:=(Yh guestFn_u256_addmod).
Theorem YeVT {F}(start en z:state 64 F)ws a rv:
mapped start ->reached QG.entry_call start Yww en ->
FLOOKUP(globals en)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(Yww,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Bound Run;pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Visit:forall p u,reached Yww en p u ->reached QG.entry_call start p u)by(intros;eapply Yn;eassumption).
assert(Workspace:forall p u,reached Yww en p u ->FLOOKUP(globals u)Yg3=Some(ValWord ws)).
{ intros p u At;rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 Me) (eq_refl:keeps_key Yg3 YJm Yww=true)At));exact W. }
assert(Front:YaKn Yww en a Ybwl).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Yjdu start u ws(proj1 M) (Visit _ _ At) (Workspace _ _ At)ltac:(pose proof(w2n_lt a);lia))as(p & Ptr & Fit).
apply(Ycnd _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(YcEd u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(YiWo start u(proj1 M)(Visit _ _ At))as(buf & len & U & _).
destruct(YjcI start u(proj1 M)(Visit _ _ At))as(m & L & Cap & N).
exact(YeON u t ws buf m a v(path_mapped _ _ _ _ Me At) (Workspace _ _ At)U L N Cap Bound Body). }
refine(YaGb _ en a(proj1 Me)YawI add_store
(returning_tree Ybwl 12)(Yb9s _ _ en a(proj1 Me)Front 12)(Yb29 _ en a)
_ _ add_body_checked _ _ _(reached_root _ _)Run Logic.I).
intros de dv Check u t r At E Good.
apply orb_true_iff in Check as[One|Zero].
- pose proof(Yc9 _ _ _ _ _(proj1 M) (Visit _ _ At)One)as In;rewrite(high_add_sites true)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite <-Eq in E,Full;exact(Yfnw true start u t ws a r(proj1 M)Full Wu Bound E).
- pose proof(Yc9 _ _ _ _ _(proj1 M) (Visit _ _ At)Zero)as In;rewrite(high_add_sites false)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite <-Eq in E,Full;exact(Yfnw false start u t ws a r(proj1 M)Full Wu Bound E).
Qed.
End QaxX.

Module QacH.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS Qkp Qom.
Import QaxX.
Import QcFD.
Definition Yd8N f:=YcE f || bool_decide(f=strlit "u256_addmod").
Definition Yd8O op:=YvU Yd8N 5 op.
Section AddmodDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma YhxA site f args:Yd8N f=true ->YJ site f args ->YcC Yz s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(YcHH start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(At:reached Yz s(Yh guestFn_u256_addmod)en)by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]).
assert(We:FLOOKUP(globals en)Yg3=Some(ValWord ws))by(rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yg3 YJm Yz=true)At));exact Ws).
assert(Gl:globals z=globals en)by(apply fmap_eq_flookup;intro key;exact(YbD key _(Ybw key 8)(Yh guestFn_u256_addmod)ltac:(vm_compute;reflexivity)en z o C Run)).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YeFA en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[|exact(Yix x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)].
intros addr Above;destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- exact(YeVT start en z ws addr ret M(Yn _ _ _ _ _ _ Root At)We ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjP _(Yju 14) (Yh guestFn_u256_addmod)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
Theorem Yhxy(t:state 64 F)op:
Yd8O op=true ->eval s Yan=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YaO7 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold Yd8O,YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in *;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yis Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YEN _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkK _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YtX Yz s P Transport _(Yoq _ _ P Transport Yd8N YhxA Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End AddmodDispatch.
Example addmod_byte_checked:Yd8O(n2w 8)=true.
Proof. vm_compute;reflexivity. Qed.
End QacH.

Module Qad5.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Definition Yd9h:=Yd5E Yhy4 8.
End Qad5.

Module QadA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import QhS.
Definition YcPU(p:prog 64):=match p with Seq(If(Cmp _(Var Local x)(panLang.Const _))_ _)_=>bool_decide(x=strlit "expand_by")|_=>false end.
Example expansion_external:forallb(YaE YcPU YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_after_entry:forallb(YaE YcPU Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfVR {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start YcX u ->Y7 u.
Proof.
intros M B Saved Site;destruct(YhG _ M B(YhK _(proj1 M)Saved))as(Standalone & Pairs).
refine(YkX YcPU start u YcX 0 expansion_external expansion_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QadA.

Module Qxp.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import QadA QrH QNx QhS QbV QG.
Definition YdJt f:=negb(bool_decide(f=strlit "extend_memory")).
Definition Ycuj:=excludes_site YcPU YdJt.
Definition YerZ d:=Ydv YbcH(fst d) ||YaE YcPU YdJt d.
Example expansion_owners_checked:forallb YerZ(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeS2 b:=exists f ps sh,List.In f YbcH /\FLOOKUP Yi f=Some(ps,(b,sh)).
Lemma YiGx(fs:list(funname*(list(varname*shape)*(prog 64*shape))))f ps b sh:
forallb YerZ fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->
Ydv YbcH f=false ->YdJt f=true ->Ycuj b=true.
Proof.
intros Checked D Root Allowed;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checked;specialize(Checked _ V).
unfold YerZ,YaE in Checked;cbn[fst snd]in Checked;rewrite Root,Allowed in Checked;exact Checked.
Qed.
Local Opaque guestAst.
Lemma YfVT {F}(s:state 64 F)f args b ls rt:
code s=Yi ->QJ.entry_call s f args b ls rt ->YdJt f=true ->
Ycuj b=true \/YeS2 b.
Proof.
intros C(vs & _ & L & _)Allowed;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as -> _ _|discriminate L].
destruct(Ydv YbcH f)eqn:Root;[right;exists f,ps,sh;split;[now apply Ymf|exact D]|left].
exact(YiGx(functions guestAst)f ps b sh expansion_owners_checked D Root Allowed).
Qed.
Lemma YjYP {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->
Ycuj p=true ->Ycuj q=true \/YeS2 q.
Proof.
intros C Edge;destruct Edge;unfold Ycuj;cbn[excludes_site];intros Q;apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YfVT _ _ _ _ _ _ C H);destruct kind as[[dst[hd|]]|];try exact Q;destruct hd as[k[sh z]];apply andb_true_iff in Q;tauto.
- apply(YfVT _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem Yrr {F}(start u:state 64 F):code start=Yi ->
reached QG.entry_call start YcX u ->YcgT u.
Proof.
intros C Hit.
assert(Paths:forall p s,reached QG.entry_call start p s ->
Ycuj p=true \/exists body en,YeS2 body /\reached QG.entry_call start body en /\reached body en p s).
{ intros p s Site;induction Site as[|p s q t Site[Outside|(b & en & Price & At & Path)]Edge];[left;reflexivity| |].
- destruct(YjYP _ _ _ _(YN _ _ C _ _ Site)Edge Outside)as[H|H];[now left|right;exists q,t;split;[exact H|split;[eapply reached_child;eassumption|apply reached_root]]].
- right;exists b,en;split;[exact Price|split;[exact At|eapply reached_child;eassumption]]. }
destruct(Paths _ _ Hit)as[Bad|(b & en & (f & ps & sh & In & Fn) & At & Path)];[discriminate Bad|].
exact(Yh4Z f ps b sh en u In Fn(YN _ _ C _ _ At)Path).
Qed.
End Qxp.

Module Qacn.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS Qkp Qom.
Import asm.
Import Q8K.
Lemma YdfN {F}(s t:state 64 F)r:
Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->
Yl t=Yl s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Definition YjEE f:=Yd2I f || bool_decide(f=strlit "extend_memory").


Section MemoryDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qar.table_instance.
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Grow:forall u z r,reached Yz s(Yh guestFn_extend_memory)u ->
~Ya u(strlit "expand_by")(n2w 0) ->P u ->evaluate(Yh guestFn_extend_memory,u)=(r,z) ->Yaf r ->P z.





End MemoryDispatch.
End Qacn.

Module QadQ.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS Qkp Qom.
Import asm.
Import Q8K.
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
Import QzF.
Import QdN Qamn Qeg Qcf.

Import Qacn QbQ Qaw Qkw QbA Q8K Qom QZS QCW QiD.


Section GrowingDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached Yz s(Yh guestFn_extend_memory)u ->
~Ya u(strlit "expand_by")(n2w 0) ->P u ->
Y7 u /\Qkw.child_arena u rec /\Yab u ev /\
exists amount,Ya u(strlit "expand_by")amount /\w2n(Y8(memory u)ev 32)+w2n amount+1024<dimword 64.





End GrowingDispatch.
End QadQ.

Module Qaee.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Definition Yhzq:=Yd5E Yd9h 81.
End Qaee.

Module Qxl.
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
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL.
Definition Yj7 special allow:=YeM(fun p=>special p || arithmetic_read_only(arithmetic_reader 5)p)(YDL allow).
Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis mapped_start:mapped start.
Variable special:prog 64->bool.
Hypothesis special_sound:forall p,special p=true ->YdX root start P p.
Lemma Yzp p:Yj7 special allow p=true ->YdX root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdX root start Lift p).
{ refine(YxF root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Special|Pass].
+ destruct(Run q x r t At E)as(D & B);exists t;refine(conj _(conj D(conj B eq_refl))).
apply(special_sound q Special x r t At);[apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]|exact E|exact Flow].
+ apply(Same x t);[exact(Ydf _(YbP 5)q Pass x t r(YN _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbP 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qxl.

Module Q7I.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import QhS Qak QZ Qjb QRT Qax QbV Qit Qao Qeg QdN QdX QdS QbA.
Definition output_body(revert:bool):=Yh(if revert then guestFn_op_revert else guestFn_op_return).
Definition YdJP(a:exp 64):=match a with Op asm.Add[Var Global k;panLang.Const w]=>bool_decide(k=strlit "ev")&&
(bool_decide(w=n2w 104)||bool_decide(w=n2w 120)||bool_decide(w=n2w 128))|_=>false end.
Definition Yb5j(p:prog 64):=match p with Store a _=>YdJP a|_=>false end.
Definition YjXP:=Eval vm_compute in grow_preparation 12(source_callees(output_body false)++source_callees(output_body true)).
Definition YeNU:=Ydv YjXP.
Example output_helpers_closed:forallb(YaE Yb5j YeNU)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_scalar_scope revert:scalar_store_scope Yb5j YeNU FEMPTY(output_body revert)=true.
Proof. destruct revert;vm_compute;reflexivity. Qed.
Lemma YeNY a:YdJP a=true ->exists i,(i=104 \/i=120 \/i=128) /\a=Yfl(strlit "ev")i.
Proof.
intro Q;unfold YdJP in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K;subst.
apply orb_true_iff in W as[W|W];[apply orb_true_iff in W as[W|W]|];apply bool_decide_spec in W;subst;[exists 104|exists 120|exists 128];split;[tauto|reflexivity|tauto|reflexivity|tauto|reflexivity].
Qed.
End Q7I.

Module QjI.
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
Import Qeg QbJL Qdq QCW QiU QiD Q5c.
Import QZS Qkp Qom.
Import asm.
Import Q8K.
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
Import QzF.
Import QdN Qamn Qeg Qcf.

Import Qacn QbQ Qaw Qkw QbA Q8K Qom QZS QCW QiD.
Import QadQ Qxl Q7I.
Definition Ybvs(rev:bool):=if rev then strlit "op_revert" else strlit "op_return".
Definition YJ0(rev:bool):N:=if rev then 253 else 243.
Definition output_callee rev f:=bool_decide(f=Ybvs rev).
Example output_code rev:FLOOKUP Yi(Ybvs rev)=Some([],(output_body rev,One)).
Proof. destruct rev;vm_compute;reflexivity. Qed.




Section OutputDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YG ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached Yz s(Yh guestFn_extend_memory)u ->
~Ya u(strlit "expand_by")(n2w 0) ->P u ->
Y7 u /\Qkw.child_arena u rec /\Yab u ev /\
exists amount,Ya u(strlit "expand_by")amount /\w2n(Y8(memory u)ev 32)+w2n amount+1024<dimword 64.
Section HandlerCalls.
Hypothesis HandlerCalls:forall st g argv,YjEE g=true ->YJ st g argv ->YcC Yz s P st g argv.




End HandlerCalls.




End OutputDispatch.
End QjI.

Module Qaes.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Definition YiGu(byte:N) {F}(start:state 64 F):=forall s u ev rec bs pl rows n bo arr tx log builder msg fence first a b scratch,
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w byte)) ->
reached Yz s YcX u ->~Ya u(strlit "expand_by")(n2w 0) ->
Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord scratch) ->
Yab u ev /\w2n scratch<=w2n rec.








Local Opaque YhR4 YiGu Yhzq.
End Qaes.

Module Qaef.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QhS.
Import Q29.

Import QNx.

Import Qacn Qkl QbQ Qpd.
Import Q35 QLI QcrP QaOz QaNR.
Theorem YhQj {F}(v out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b amount val:
mapped v ->YG ev ->Y7 v ->
Yab v ev ->Ya v(strlit "expand_by")amount ->
w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64 ->
Yg2 v ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(YcX,v)=(Some(panSem.Return val),out) ->
Yg2 out ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Mv Ev Arena(fp & Fp & Floor & Length & Cap)Sz Safe(Stack & Driver)Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- exact(Yix v out ev rec bs pl rows n bo arr tx log builder msg fence first a b(YdfN v out _ Sz Expand) (conj Stack Driver)).
- pose proof Stack as(Active & _ & _ & _ & _ & _ & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
apply(Yjtu v out ev rec bs pl rows n bo arr tx log builder msg fence first a b Ev(expansion_arenas v out val Mv Arena Expand)).
+ intros key Key;exact(YbGr v out key val Key(proj1 Mv)Expand).
+ exact(proj1(evaluate_invariants _ _ _ _ Expand)).
+ exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Expand)))).
+ set(base:=Y8(memory v)ev 24)in *;set(len:=Y8(memory v)ev 32)in *;set(cap:=Y8(memory v)ev 40)in *.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybo).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
* exact(Yd5D v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia)Expand).
* exact(YdxP v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand).
+ exact(conj Stack Driver).
Qed.
End Qaef.

Module Qakh.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QhS.
Import Q29.

Import QNx.

Import Qacn Qkl QbQ Qpd.
Import Q35 QLI QcrP QaOz QaNR.
Import Qet QdX QcWO QadA Qxp.
Theorem Yjco input ctxt s0 k v out ev amount rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YcX v ->
YG ev ->YD v ev ->Yge v ev ->Yab v ev ->
Ya v(strlit "expand_by")amount ->evaluate(YcX,v)=(Some(panSem.Return rv),out) ->Yab out ev.
Proof.
intros D start Pairs Hit Ev Active Stack Buf Sz Expand.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Hit)as Mv.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yej v out ev);[|exact Buf].
pose proof(YdfN v out _ Sz Expand)as E;change(Yx(Yl out)=Yx(Yl v));now rewrite E.
- pose proof(YfVR start v M(Yad _ _ _ D)Pairs Hit)as Arena.
destruct(Yrr start v(proj1 M)Hit)as(d & Arg & Small);unfold Ya in Arg;rewrite Sz in Arg;injection Arg as <-.
pose proof Buf as(fp & Fp & Floor & Length & Cap).
destruct Stack as(b & h & c & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in *;set(len:=Y8(memory v)ev 32)in *;set(cap:=Y8(memory v)ev 40)in *.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybo).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(Yhqj v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia)Expand Buf).
+ exact(Yf4i v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Buf).
Qed.
End Qakh.

Module Qab3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Qxl Qkp Q8K QoH Qet Qakh QBE Q7I.
Definition Ycg3 f:=YcE f || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").




Section Handler.
Context {input:InputBlob} {ctxt:list(stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Ygw start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:YG ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yab x ev.
Lemma YdkR x y:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof. intros E A B(L & Buf);split;[exact(Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E A B L)|exact(Yej x y ev E Buf)]. Qed.
Lemma YhQs site f args:YcE f=true ->YJ site f args ->YcC Yz s P site f args.
Proof.
intros Check Here x p ls rt o z Visit(Live & Buf)En Run Good.
split;[exact(YcHH start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M At Fr site f args Check Here x p ls rt o z Visit Live En Run Good)|].
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Visit)as Mx.
destruct(proj1 Live)as(Ex & _ & _ & St).
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ybzc x z f args p ls rt ev o Slot Mx Ex En Run Buf).
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
exact(Ybv4(set_locals ls(dec_clock x))z ev o Mx Fr Ex Run Good Buf).
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)En)as(-> & Width).
exact(Ya7y(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Run Good Buf).
Qed.
Lemma YdkQ site f args:Ycg3 f=true ->YJ site f args ->YcC Yz s P site f args.
Proof.
intros Check Here;unfold Ycg3 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Trap]|Grow];[exact(YhQs site f args Stack Here)| |].
- apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit Live En Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Visit))as C.
pose proof En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C YLJ Found)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
+ exact(YNE _ _ _ Run).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exact(YjP _(Yju 1) (Yh guestFn_trap_with)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
- apply bool_decide_spec in Grow;subst f;intros x p ls rt o z Visit(Live & Buf)En Run Good.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Visit))as C.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ At Visit)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
+ pose proof(YfVR start u M(Yad _ _ _ D)Pairs Hit)as Arena.
destruct(Yrr start u(proj1 M)Hit)as(amount & Arg & Small).
split.
* apply(YhQj u z ev rec bs pl rows n bo arr tx log builder msg fence first a b amount rv(path_mapped _ _ _ _ M Hit)Fr Arena Buf Arg);[|exact(Yix x u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)|exact Run].
destruct Arena as(h & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & Bound & _).
change(Yab u ev)in Buf;destruct Buf as(f & Fp' & Floor & Len & Cap);rewrite Fp in Fp';injection Fp' as <-.
change(w2n sp<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia.
* destruct(proj1 Live)as(Ex & _ & _ & St);exact(Yjco input ctxt s0 k u z ev amount rv D Pairs Hit Fr Ex St Buf Arg Run).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _ C Run).
Qed.
End Handler.
End Qab3.

Module QafP.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import QhS Qak QZ Qjb QRT Qax QbV Qit Qao Qeg QdN QdX QdS QbA.
Import Qet QbQ Q7I.
Lemma YeNZ {F}(en s t:state 64 F)revert ev i rhs r:
mapped en ->YG ev ->YD s ev ->(i=104 \/i=120 \/i=128) ->
reached(output_body revert)en(Store(Yfl(strlit "ev")i)rhs)s ->
evaluate(Store(Yfl(strlit "ev")i)rhs,s)=(r,t) ->
globals t=globals s /\forall x,Ylg(w2n(ev+n2w i)%w)8 x ->memory t x=memory s x.
Proof.
intros M Fr Ev Off At Run.
assert(Slot:YdJP(Yfl(strlit "ev")i)=true)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Room:w2n ev+280<dimword 64)by(destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(I:i+8<=280)by intuition lia.
assert(Width:forall v,eval s rhs=Some v ->8*N.of_nat(List.length(flatten v))<=8).
{ intros v V;destruct(YKT Yb5j YeNU output_helpers_closed(output_body revert)FEMPTY(output_scalar_scope revert)en s _ rhs(proj1 M)
ltac:(intros k sh Bad;discriminate Bad)At Slot v V)as(w & ->);cbn;lia. }
exact(YKr _ _ s t r(ev+n2w i)%w 8(Ydy s _ ev i Ev)ltac:(rewrite Yq by lia;lia)Width Run).
Qed.
End QafP.

Module QamZ.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.
Local Opaque guestAst.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM QQ.
Import Qacm Q8K Qnz.
Import QacG QacH.
Import Qad5 QadA Qxp QadQ QhS QNx QbQ Qacn Qaw Qkw QbA.
Import Qaee QjI.
Import HostMemory.
Import Qaes Qaef QaV Qbv Qao.
Import Qbr Qab3 Qbc Qet QdX ProtectedGlobal QdN Qbe QaF Qom QcE Qf2.
Import Qla QhF Qmt.
Theorem Yhwe {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b start size:
YG ev ->w2n(Y8(memory s)ev 24)<=start -> start+size<=w2n(Y8(memory s)ev 24)+w2n(Y8(memory s)ev 32) ->
YML s t start size ->memaddrs t=memaddrs s ->be t=be s ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yab s ev ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yab t ev.
Proof.
intros Fr From To(G & W)D Byte(Stack & Driver)Buf.
pose proof Buf as(fp & Fp & Floor & Length & Cap).
pose proof Stack as(Ev & Cur & Empty & base & height & cap & other & sp & B & H & C & Rest).
destruct Rest as(Sz & CapS & Bot & Fit & Sp & Fp' & Floor' & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
set(mem:=Y8(memory s)ev 24)in *;set(len:=Y8(memory s)ev 32)in *.
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply W;right;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split|].
- split;[unfold YD;now rewrite G|split;[now rewrite G|split;[unfold Ybd in *;now rewrite G|]]].
exists base,height,cap,fp,sp;rewrite !Field by lia;rewrite G;auto 12.
- apply(Yx2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Driver).
+ intros;now rewrite G.
+ exact D.
+ exact Byte.
+ intros x X;apply W;left;lia.
+ intros i I;apply Field;cbn in I;intuition lia.
- apply(Yio s t ev);[now rewrite G|intros i I;apply Field;unfold Ymm in I;lia|exact Buf].
Qed.
End QamZ.

Module QaoY.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qp4.
Import alist.
Import Qpy Ql5 QpI QnV QkV QJ QbU QZ Qnx.
Import Qrb Qyg QB5 Qbw QbqX QAF QCh Qks.
Import Qr0 Q3q Qob QeN Qbi QmJ Qbe Qax Qah Qdc QgM QcZ Qbq QaE.
Import QZ1 Qit QbV Qhz.
Definition wide_body:=Yh guestFn_op_mstore.
Definition wide_args:=[Var Local(strlit "value");Op asm.Add[Yf3 24;Var Local(strlit "s")]]:list(exp 64).
Definition YbSu:=panLang.Call(Some(None,None))(strlit "u256_to_be32")wide_args.
Definition Ya1m(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32")|_=>false end.
Definition YlL9:=Eval vm_compute in grow_preparation 16(map strlit["stack_pop";"charge_with_memory";"sat_word";"pc_add";"u256_to_be32"]).
Definition YbaS:=Ydv YlL9.
Example YcFw:forallb(YaE Ya1m YbaS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example wide_callees:YbaS(strlit "stack_pop")=true /\YbaS(strlit "charge_with_memory")=true /\YbaS(strlit "sat_word")=true /\YbaS(strlit "pc_add")=true /\YbaS(strlit "u256_to_be32")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfiE {F}(s:state 64 F)f args body ls rt q u:code s=Yi ->entry_call s f args body ls rt ->YbaS f=true ->
Ya1m q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(Yeh Ya1m YbaS YcFw s f args body ls rt C E A)as X.
pose proof(YaT Ya1m YbaS YcFw body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma YfiC {F}(s:state 64 F)k sh f args q tg u:code s=Yi ->YbaS f=true ->Ya1m tg=true ->
reached(DecCall k sh f args q)s tg u ->
exists val z body ls rt,entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(Ya5 _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(YfiE _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma Yhpm {F}(s:state 64 F)f args q tg u:code s=Yi ->YbaS f=true ->bool_decide(f=strlit "u256_to_be32")=false ->Ya1m tg=true ->
reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->
exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A N Mq R;destruct(Ya5 _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(Ya5 _ _ _ _ More)as[(Eq & _)|(p' & st' & Step' & More')].
{ rewrite <-Eq in Mq;change(bool_decide(f=strlit "u256_to_be32")=true)in Mq;congruence. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(YfiE _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Lemma YlMm {F}(s t:state 64 F)tg:code s=Yi ->Ya1m tg=true ->reached YbSu s tg t ->tg=YbSu /\t=s.
Proof.
intros C Mark R;destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(p & u & Edge & More)];[auto|].
unfold YbSu in Edge;inversion Edge;subst;exfalso;eapply YfiE;[exact C|eassumption|vm_compute;reflexivity|exact Mark|exact More].
Qed.
End QaoY.

Module Qdqr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 QrP Qob QmJ QeT QJw.
Lemma YjY5 {F}(s t:state 64 F)off size rv:
mapped s ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->
dimword 64<=w2n off+w2n size ->evaluate(YQq,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord Yjz;ValWord(n2w 0)].
Proof.
intros M Off Size Over Run.
unfold YQq,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(Ybkq entry mid off out eq_refl Body)as(endpoint & -> & Min).
assert(Max:endpoint=Yjz).
{ destruct(decide(endpoint=Yjz))as[Yes|No];[exact Yes|].
destruct(Y8g entry mid off size(ValWord endpoint)eq_refl eq_refl Body ltac:(intro H;injection H as H;contradiction))as(w & Eq & Sum).
pose proof(w2n_lt w);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const Yjz))=Some(ValWord(if bool_decide(endpoint=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
assert(Test:bool_decide(endpoint=Yjz)=true)by(now apply bool_decide_spec).
rewrite Test in G;pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early.
change(Some(panSem.RStruct[ValWord Yjz;ValWord(n2w 0)])=Some rv)in Early;now injection Early.
Qed.
Local Opaque YQq.
Lemma YjY6 {F}(s t:state 64 F)a b c d h i j k rv:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
dimword 64<=w2n(Yhb a b c d)+w2n(Yhb h i j k) ->
evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord Yjz;ValWord(n2w 0)].
Proof.
intros M Start Size Over E;destruct(decide(YiK h i j k=YIc))as[Z|NZ].
{ injection Z as -> -> -> ->;change(w2n(Yhb(n2w 0)(n2w 0)(n2w 0)(n2w 0)))with 0 in Over;pose proof(w2n_lt(Yhb a b c d));lia. }
unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(Ycw8 s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(YiK h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(Yb4w en mid h i j k out A NZ))E)as(u & z & Mu & Du & Lu & Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(YiK a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YbO8 _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(YiK h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YbO8 _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
apply(YjY5 w final(Yhb a b c d)(Yhb h i j k)rv Mw);try assumption.
- unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
- unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdqr.

Module Qdqs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY.
Import Qdr Qav QA2 QhY Qac Qbe Qag Qdqr Qr0 Qagg QqO.
Lemma YhN1 {F}(s t:state 64 F)q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
dimword 64<=w2n(Yhb a b c d)+w2n(Yhb h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\Yx mid=Yx s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
f=Yjz /\dl=n2w 0.
Proof.
intros M Sa Sz Over Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(V:val=panSem.RStruct[ValWord Yjz;ValWord(n2w 0)])by(exact(YjY6 entry z a b c d h i j k val M eq_refl eq_refl Over Body));subst val.
pose proof(Ydf _(YbP 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists Yjz,(n2w 0),mid,u end.
split;[exact(YP _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;reflexivity]]]]]].
Qed.
Theorem YjY4 {F}(s t:state 64 F)ev base a b c d h i j k rv:
mapped s ->YD s ev ->Ya s(strlit "base")base ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
dimword 64<=w2n(Yhb a b c d)+w2n(Yhb h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall addr,addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr.
Proof.
intros M Ev Bs Sa Sz Over Run;unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YhN1 s t _ rv a b c d h i j k M Sa Sz Over Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Max & ->).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yp5 _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Yjz))as[->|NE];[eexists;reflexivity|].
destruct(Y8g aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydf _(YbP 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YI8 gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(Yp5 _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
assert(Zero:Ya een(strlit "expand_by")(n2w 0))by reflexivity.
pose proof(YfS1 een z3 v3 Zero Cr3)as Frame.
destruct(Ybj1 _ _ _ _ Tail4)as(Mt & Gt).
split.
- rewrite Gtl,Elast;change(globals u=globals s);rewrite Gt;change(globals z3=globals s);rewrite(f_equal(@globals 64 F)Frame:globals z3=globals z2),Gz2;exact Ggen.
- intros addr A B;rewrite Mtl,Elast;change(memory u addr=memory s addr);rewrite Mt;change(memory z3 addr=memory s addr);rewrite(f_equal(@memory 64 F)Frame:memory z3=memory z2),Mz2 by assumption;now rewrite <-Mgen.
Qed.
End Qdqs.

Module QapG.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qp4.
Import alist.
Import Qpy Ql5 QpI QnV QkV QJ QbU QZ Qnx.
Import Qrb Qyg QB5 Qbw QbqX QAF QCh Qks.
Import Qr0 Q3q Qob QeN Qbi QmJ Qbe Qax Qah Qdc QgM QcZ Qbq QaE.
Import Qbd Qhw QeT QZ1 QcED.
Import QaoY.
Definition YfiI:=match wide_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yd47:=match YfiI with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yd48:=match Yd47 with Seq _ q=>q|_=>panLang.Skip end.
Definition Yhpa:=match Yd47 with Seq c _=>c|_=>panLang.Skip end.
Definition YfiJ:=match Yd48 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yhpp:=match YfiJ with Seq _ b=>b|_=>panLang.Skip end.
Example wide_shape:
wide_body=DecCall(strlit "start")quad(strlit "stack_pop")[]YfiI /\
YfiI=DecCall(strlit "value")quad(strlit "stack_pop")[]Yd47 /\
Yd47=Seq Yhpa Yd48 /\
Yhpa=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 32);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
Yd48=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]YfiJ /\
YfiJ=Seq YbSu Yhpp /\
Yhpp=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QbR8.
Local Opaque evaluate Yi guestAst.
Import Qdqs QbA.
Theorem YfDx {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(YiK a b c d)),z) ->w2n(Yhb a b c d)+32<=w2n cur \/ (w2n(Yhb a b c d)+32<=dimword 64+w2n(Y8(memory e)ev 40) /\ P(Yhb a b c d)))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached wide_body e tg u ->Ya1m tg=true ->
tg=YbSu /\exists len offset,Yj u ev 32=panSem.Word len /\Ya u(strlit "s")offset /\(w2n offset+32<=w2n len \/ (heapEnd<=w2n offset /\ w2n offset+32<=dimword 64+w2n(Y8(memory u)ev 40) /\P offset)).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yj e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct wide_shape as(B0 & B1 & B2 & Bc & B3 & B4 & B5).
destruct wide_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,YgM)))by(vm_compute;reflexivity).
 
rewrite B0 in R.
destruct(YfiC e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(YDF(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(YeC _ ev 16 sp0 Ev(Yca _ ev 16 M1 Fr ltac:(lia)eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(YP _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia)N)). }
 
rewrite B1 in R1.
assert(C1:code e1=Yi)by exact(proj1 Me1).
destruct(YfiC e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(YDF(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(YeC _ ev 16 _ Ev1(Yca _ ev 16 M2 Fr ltac:(lia)eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(YP _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia)N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
 
rewrite B2,Bc in R2.
assert(C2:code e2=Yi)by exact(proj1 Me2).
destruct(Yhpm e2 _ _ _ _ u C2 Mc eq_refl Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YH2 v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(YiK a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(YiK(n2w 32)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:YD en ev)by(unfold YD;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->Yj en ev o=Yj e ev o).
{ intros o Ho N;unfold Yj;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
w2n(Yhb a1 b1' c1 d1)+32<=w2n cur \/ (w2n(Yhb a1 b1' c1 d1)+32<=dimword 64+w2n(Y8(memory e)ev 40) /\ P(Yhb a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(YbJX e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)YgM b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=Yhb a1 b1' c1 d1)in *.
assert(Class:exists len,Yj z ev 32=panSem.Word len /\(w2n off+32<=w2n len \/ (heapEnd<=w2n off /\w2n off+32<=dimword 64+w2n(Y8(memory z)ev 40) /\P off))).
{ destruct(classic(w2n gas<18446744073709551615 \/ w2n off+32<=w2n cur \/w2n off+32<=68719476736))as[Bound|Big].
- destruct(YfwT en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
exists len;split;[exact Z32|left;exact Cov].
- destruct Safe as[Low|[Old|[Span Case]]];[tauto|tauto|].
assert(Enough:w2n off+32<=dimword 64+w2n(Y8(memory z)ev 40)).
{ destruct(N.lt_ge_cases(w2n off+32)(dimword 64))as[Small|Over];[lia|].
destruct(YjY4 en z ev(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)vr Men Evn Lb Lst Lsz Over Run)as(_ & Words).
assert(Same:Yj z ev 40=Yj e ev 40).
{ rewrite <-(Kn 40 ltac:(lia)ltac:(lia));apply Words;apply Off;lia. }
change(w2n off+32<=dimword 64+w2n(theWord(Yj z ev 40)));now rewrite Same. }
destruct(Yj z ev 32)as[len];exists len;split;[reflexivity|right;split;[change heapEnd with 33806089704;lia|auto]]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YP _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
 
rewrite B3 in R3.
destruct(YfiC e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(YiK a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(Yalb(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(Ydf _(YbP 5)_ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(Yhb a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
 
assert(C4:code e4=Yi)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=YbSu /\u=e4).
{ destruct(Ya5 _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- exact(YlMm _ _ _ C4 Mq More).
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(Yhpm st _ _ _ _ u Cst Mpc eq_refl Mq More)as(t' & _ & Rr).
destruct(Ya5 _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(Yhb a1 b1' c1 d1);split].
- unfold Yj;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaS|change(memory e4)with(memory z4);rewrite Mz4;exact Cov].
Qed.
End QapG.

Module Q42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qa3 QJ QbU.
Open Scope N_scope.

 
Section Split.
Context {F:Type}(isW:funname->bool)(rb:prog 64)(start:state 64 F).

Lemma act_step b0 e0 p(s:state 64 F)q u:act isW rb start b0 e0 p s ->lchild p s q u ->act isW rb start b0 e0 q u.
Proof.
intros A L;inversion A;subst.
- apply act0;eapply lrs;eassumption.
- eapply act1;try eassumption;eapply lrs;eassumption.
Qed.

Theorem YfmX q(u:state 64 F):reached rb start q u ->
(exists b0 e0,act isW rb start b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s /\YJ p f args /\isW f=true /\
QJ.entry_call s f args bd ls rt /\reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;exists rb,start;apply act0;apply lr0|].
destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
- destruct(YaGf p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
+ left;exists b0,e0;exact(act_step b0 e0 p s q u A L).
+ destruct(isW f)eqn:Wf.
* right;exists b0,e0,p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|apply reached_root]]]].
* left;exists q,(set_locals ls(dec_clock s));eapply act1;[exact A|exact Here|exact Wf|exact En|apply lr0].
- right;exists b0,e0,p0,s0,f,args,bd,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]]].
Qed.

Theorem Yaus(a:word 64):
(forall b0 e0 de dv s dst v,act isW rb start b0 e0(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
misses_words a dst(flatten v)) ->
(forall b0 e0 de dv s dst,act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->a<>byte_align dst) ->
(forall b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s ->YJ p f args ->isW f=true ->
QJ.entry_call s f args bd ls rt ->YeI bd(set_locals ls(dec_clock s))a) ->
YeI rb start a.
Proof.
intros Ws Wb Calls;split.
- intros de dv s dst v R D V.
destruct(YfmX _ _ R)as[(b0 & e0 & A)|(b0 & e0 & p & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
+ exact(Ws b0 e0 de dv s dst v A D V).
+ exact(proj1(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst v Rb D V).
- intros de dv s dst R D.
destruct(YfmX _ _ R)as[(b0 & e0 & A)|(b0 & e0 & p & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
+ exact(Wb b0 e0 de dv s dst A D).
+ exact(proj2(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst Rb D).
Qed.
End Split.
End Q42.

Module QPx.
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
Import QbV Qao QN QT QJ Qaf Qax Q42 Qjb Qa3 QaE.
Lemma YOv {F} mark allow root(start:state 64 F)q u:
forallb(YaE mark allow)(functions guestAst)=true ->
forallb(YaE(fun _=>false)allow)(functions guestAst)=true ->
excludes_site(fun _=>false)allow root=true ->code start=Yi ->
reached root start q u ->mark q=true ->lreach root start q u.
Proof.
intros Marks Calls Root C R Mark;destruct(YNI _ _ _ _ R)as[L|(site & x & f & args & b & ls & rt & At & Here & En & Inside)];[exact L|].
assert(Scope:excludes_site(fun _=>false)allow site=true).
{ clear -At Root Calls C;induction At;[exact Root|eapply YDk;[exact Calls|exact(YN _ _ C _ _ At)|eassumption|assumption]]. }
assert(A:allow f=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[excludes_site]in Scope.
- repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto.
- cbn in Scope;repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto. }
pose proof(YN _ _ C _ _ At)as Cx.
pose proof(Yeh mark allow Marks _ _ _ _ _ _ Cx En A)as Free.
pose proof(YaT mark allow Marks _ _ _ _(Cx:code(set_locals ls(dec_clock x))=Yi)Free(Yac _ _ _ _ Inside))as Bad;congruence.
Qed.
Definition YFW:=Yh guestFn_copy_from_buffer.
Definition Yc4a(p:prog 64):=match p with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "buffer_read")|_=>false end.
Definition YkwQ:=Eval vm_compute in grow_preparation 16(source_callees YFW).
Definition reader_member:=Ydv YkwQ.
Example reader_lexical_scope:
forallb(YaE Yc4a reader_member)(functions guestAst)=true /\
forallb(YaE(fun _=>false)reader_member)(functions guestAst)=true /\excludes_site(fun _=>false)reader_member YFW=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhQa {F}(en u:state 64 F)q:code en=Yi ->reached YFW en q u ->Yc4a q=true ->lreach YFW en q u.
Proof. destruct reader_lexical_scope as(M & C & B);exact(YOv _ _ _ _ _ _ M C B). Qed.
End QPx.

Module Qb9I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Import Qbo5 QaY Qne QgR QZ QapV QLI.
Import Qcrd Qae.
Import QbtK QaC.

Import QbA QY.
Import Q29 Qbwa.
Import QcgZ QbQ.
Import Qb2h Qcg0 Qcre Qcrf QaE QaNR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab QJ Qao Qaa Qac Qa2 Qah QsP SiteEm Qga QaP.
Import QcrQ.
Definition expansion_result_length {F}:=@QcrQ.expansion_result_length F.
Theorem YgaG {F}(start s t:state 64 F)ev rv:
mapped start ->reached QG.entry_call start YcX s ->YG ev ->YD s ev ->Ydp s ev ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->Ydp t ev.
Proof.
intros M At Fr Ev(len & L & Al)Run.
destruct(Yeqb QG.entry_call start s(proj1 M)eq_refl At)as(size & Sz & Bound & Align).
rewrite <-(n2w_w2n len)in L;rewrite <-(n2w_w2n size)in Sz.
pose proof(expansion_result_length s t ev(w2n len)(w2n size)rv(path_mapped _ _ _ _ M At)Fr Ev L Sz Run)as New.
exists(n2w(w2n len+w2n size));split;[exact New|].
rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n size)18446744073709551616 ltac:(discriminate))as E.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n size)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
End Qb9I.

Module QaoZ.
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
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qbg Qa6 QaV Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import Qmw QpI PlacedSites QsM Qqc Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qrj QeV Qnv SiteEm QsP QhS QqO QrS.
Import Qb9I QbQ QcK QbA QLI Qd9 QdP Qrl Qql QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM Qam Qag Qp4 QhI QeT QrH QcZ Qbq QkV Qa7 Qax Qa3 Qao.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YkNt {F}(e u:state 64 F)q args(ev cur gas:word 64):
mapped e ->YG ev ->YD e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
lreach(Yh guestFn_op_returndatacopy)e q u ->YJ q(strlit "memcpy")args ->
Yab u ev ->forall dst src sz,extra.OPT_MMAP(eval u)args=Some[ValWord dst;ValWord src;ValWord sz] ->
w2n(Y8(memory u)ev 24)<=w2n dst /\w2n dst+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Here Buf.
destruct(Yj e ev 16)as[sp0]eqn:S16;destruct(Yj e ev 24)as[mem]eqn:M24;destruct(Yj e ev 40)as[cap]eqn:M40.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_op_returndatacopy body]in R.
 
destruct(Ynb _ _ _ _ _ _ _ _ R)as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & En1 & E1 & Sh1 & R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1 & S1 & G1).
destruct(YH2 v1 Sh1)as(a & b & c & d & ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
 
destruct(Ynb _ _ _ _ _ _ _ _ R1)as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & En2 & E2 & Sh2 & R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "rstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2 & S2 & G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
 
destruct(Ynb _ _ _ _ _ _ _ _ R2)as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & En3 & E3 & Sh3 & R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3 & S3 & G3).
destruct(YH2 v3 Sh3)as(h & i & j & k & ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite Ylx by discriminate;unfold s2;rewrite Ylx by discriminate;unfold s1;exact(Yr9 _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(Yr9 _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
 
destruct(Ynb _ _ _ _ _ _ _ _ R3)as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & En4 & E4 & Sh4 & R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4 & Mz4).
destruct(YpR s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "v",YgM)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YiK h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yalb _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
 
destruct(Ynb _ _ _ _ _ _ _ _ R4)as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & En5 & E5 & Sh5 & R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5 & Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !Ylx by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !Ylx by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(Yhb h i j k)))by(unfold s5;rewrite Ylx by discriminate;unfold s4;exact(Yr9 _ _ _ _)).
 
destruct(Ynb _ _ _ _ _ _ _ _ R5)as[(-> & _)|(b6 & ls6 & rt6 & v6 & z6 & En6 & E6 & Sh6 & R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6 & Mz6).
destruct(YpR s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YaxF in Q6;[|exact(proj1 W5)];destruct Q6 as(fee & dl & -> & Bd).
assert(Cov:fee<>Yjz ->Yhb h i j k=n2w 0 \/
w2n(Yhb a b c d)+w2n(Yhb h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5 & M5 & G5 & C24 & C32 & C40).
refine(Ya9H _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold YD;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
 
assert(Gas6:Yj s6 ev 64=panSem.Word gas).
{ unfold Yj,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite Ylx by discriminate;unfold s5;exact(Yr9 _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yr9 _ _ _ _)).
 
destruct(Ynb _ _ _ _ _ _ _ _ R6)as[(-> & _)|(b7 & ls7 & rt7 & v7 & z7 & En7 & E7 & Sh7 & R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7 & Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7 & A7 & _ & _).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(YpR s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as <-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa & Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yj s7 ev 64=panSem.Word gas)by(unfold Yj,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
 
destruct(lreach_seq _ _ _ _ _ R7)as[(-> & _)|[Rl|(w8 & E8 & R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8 & ls8 & rt8 & v8 & z8 & En8 & Eb8 & ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(YpR s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yr9;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7 & M7 & G7 & C24_7 & C32_7 & C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ya7(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeC gen ev 64 gas EvG);[exact(Yca gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(Y45 gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after & _ & Debit).
assert(Fin:fee<>Yjz).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Yjz))as[Eq|NE].
- injection Eq as ->;change(w2n Yjz)with 18446744073709551615 in Debit;lia.
- destruct(Y8g aen z7 xa Yjz(ValWord tot)Ha Hb E7 NE)as(sum & Es & Ex);injection Es as <-.
change(w2n Yjz)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YI8 gen z8 ev v8 EvG Eb8)as(Gz8 & Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YP _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yj,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite Ylx by discriminate;exact Lx6).
 
destruct(Ynb _ _ _ _ _ _ _ _ R8)as[(-> & _)|(b9 & ls9 & rt9 & v9 & z9 & En9 & E9 & Sh9 & R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "sat_word")_ b9 ls9 rt9(strlit "rs")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9 & Mz9).
set(s9:=set_var _ _ _)in R9,W9.
destruct(Ynb _ _ _ _ _ _ _ _ R9)as[(-> & _)|(b10 & ls10 & rt10 & v10 & z10 & En10 & E10 & Sh10 & R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "endp")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10 & Mz10).
set(s10:=set_var _ _ _)in R10,W10.
assert(Lx10:FLOOKUP(locals s10)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s10,s9;rewrite !Ylx by discriminate;exact Lx8).
 
destruct(lreach_seq _ _ _ _ _ R10)as[(-> & _)|[Rl|(w11 & E11 & R11)]];[notsite Here| |].
{ destruct(Yar0 _ _ _ _ _ _ Rl)as[(-> & _)|(gw & _ & Rb)];[notsite Here|].
destruct(negb _);apply YLq in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)|subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
apply YcTK in E11;subst w11.
 
destruct(lreach_seq _ _ _ _ _ R11)as[(-> & _)|[Rl|(w12 & E12 & R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12 & ls12 & rt12 & v12 & z12 & En12 & Eb12 & ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(YpR s10 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W10)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx10;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(YcX,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W10 as(C10 & M10 & G10 & C24_10 & C32_10 & C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yj z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite <-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YD;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:YD z12 ev).
{ unfold YD;rewrite(YbGr een z12(strlit "ev")v12 ltac:(cbn;auto 12)C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s10)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhb h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !Ylx by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !Ylx by discriminate;unfold s6,s5;rewrite !Ylx by discriminate;unfold s4;exact(Yr9 _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !Ylx by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !Ylx by discriminate;unfold s6;rewrite Ylx by discriminate;exact Lm5. }
 
destruct(lreach_seq _ _ _ _ _ R12)as[(-> & _)|[Rl|(w13 & E13 & R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> & _)|[Rl|(w14 & _ & Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YLq in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Yar0 _ _ _ _ _ _ Rl)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YLq in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Ynb _ _ _ _ _ _ _ _ Rb)as[(-> & _)|(b14 & ls14 & rt14 & v14 & z14 & En14 & E14 & Sh14 & R14)];[notsite Here|].
apply YGB in R14;destruct R14 as(-> & ->).
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(YpR s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "v",YgM)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(YiK a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yalb _ z14 a b c d v14 FLm E14)as ->.
destruct(YAp s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14 & Gz14).
assert(NZ:Yhb h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(u:=set_var(strlit "ms")(ValWord(Yhb a b c d))(set_locals(locals s12)z14)).
set(mem_now:=Y8(memory u)ev 24).
assert(U24:Yj u ev 24=panSem.Word mem_now)by apply Ybo.
assert(U32:Yj u ev 32=panSem.Word(cur+dl)%w)by(unfold Yj,u;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:YD u ev)by(unfold YD,u;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros dst src sz A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
destruct(YHu _ _ _ _ A1)as(aa1 & bb1 & L1 & B1 & Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
unfold u in B1;cbn[eval]in B1;rewrite Yr9 in B1;injection B1 as <-.
unfold u in A3;cbn[eval]in A3;rewrite Ylx in A3 by discriminate;rewrite Ln12 in A3;injection A3 as <-.
assert(End:Y8(memory u)ev 32=(cur+dl)%w)by(unfold Y8;unfold Yj in U32;rewrite U32;reflexivity).
change(Yab u ev)in Buf;destruct Buf as(ptr & Ptr & BaseLow & Length & Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+Yhb a b c d)%w=w2n mem_now+w2n(Yhb a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End QaoZ.

Module QaNo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QoH Qet QdX Qcf QbF QaE QY QOM Qa2 QaL Qom QaV QN QJ QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfxL:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
Lemma YcJX {F}(s t:state 64 F)ev rec:
(forall k,List.In k YfxL ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall off,off<=232 ->Yj t ev off=Yj s ev off) ->Yik s ev rec ->Yik t ev rec.
Proof.
intros Keys Field((Ev & Cur & (w & Ew) & base & ht & cap & fp & sp & B & H & C & Rest) & Buf).
split;[unfold Ya0,YD,Ybd,Yge|].
- rewrite !Keys by(cbn;tauto);split;[exact Ev|split;[exact Cur|split;[exists w;exact Ew|]]].
exists base,ht,cap,fp,sp;rewrite !Field by lia;exact(conj B(conj H(conj C Rest))).
- apply(Yio s t ev);[apply Keys;cbn;tauto|intros i I;apply Field;unfold Ymm in I;lia|exact Buf].
Qed.
Definition Ya0Q f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release").
Lemma Ydcy f:Ya0Q f=true ->
returning_memory_reader 6 f=true /\primitive_evm_safe_callee 6 f=true /\
List.forallb(fun k=>preserves_key k 7 f)YfxL=true.
Proof.
unfold Ya0Q;rewrite !Bool.orb_true_iff,!bool_decide_spec;
intros[[->| ->]| ->];vm_compute;repeat split;reflexivity.
Qed.
Theorem Yd1W {F}(s t:state 64 F)f(vs:list(panSem.v 64))(b:prog 64)ls rt r ev rec:
Ya0Q f=true ->code s=Yi ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
evaluate(b,s)=(r,t) ->Yaf r ->Yik s ev rec ->Yik t ev rec.
Proof.
intros Built C Found Run Flow;destruct(Ydcy _ Built)as(Read & NoErr & K).
apply(YcJX s t ev rec).
- intros key I;exact(Ybw key 7 f((proj1(List.forallb_forall _ _))K key I)vs b ls rt Found s t r C Run).
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ intros off _;unfold Yj;set(addr:=(ev+n2w off)%w).
exact(YaRl b s(Yij addr(memory s addr))6 C f vs b ls rt Read Found s t rv(reached_root _ _)Run eq_refl).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yju 6 f NoErr vs b ls rt Found s t ex C Run).
Qed.
End QaNo.

Module QaPW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qbj Qa5 QaQ QbE Qcy Qac QaE QHo QbQ QaK.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qdy Qa1.
Definition dispatch_edges:=Qbwf.dispatch_edges.
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YU Yz.
Proof. exact(@Qbwf.dispatch_iteration_route). Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->Yl u=Yl s.
Proof. exact(Qbwf.first_frame_edge p q s u). Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->Yl u=Yl s.
Proof. exact(Qbwf.decl_frame_edge k sh e p s u). Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->Yl u=Yl s.
Proof. exact(Qbwf.if_frame_edge g p q t s u). Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges YU s Yz t ->Yl t=Yl s.
Proof. exact(Qbwf.dispatch_route_frame s t). Qed.
End QaPW.
