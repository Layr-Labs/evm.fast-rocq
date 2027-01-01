From Candidate Require Import ProofBatch0163 ProofBatch0024 ProofBatch0012 ProofBatch0001 ProofBatch0007 ProofBatch0008 ProofBatch0000 ProofBatch0004 ProofBatch0002 ProofBatch0003 ProofBatch0006 ProofBatch0010 ProofBatch0014 ProofBatch0005 ProofBatch0041 ProofBatch0039 ProofBatch0044 ProofBatch0028 ProofBatch0030 ProofBatch0048 ProofBatch0154 ProofBatch0155 ProofBatch0073 ProofBatch0042 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0026 ProofBatch0043 ProofBatch0019 ProofBatch0029 ProofBatch0119 ProofBatch0120 ProofBatch0059 ProofBatch0034 ProofBatch0015 ProofBatch0017 ProofBatch0018 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0020 ProofBatch0021 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0161 ProofBatch0064 ProofBatch0093 ProofBatch0051 ProofBatch0037 ProofBatch0162 ProofBatch0046 ProofBatch0068 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0040 ProofBatch0047 ProofBatch0083 ProofBatch0049 ProofBatch0025 ProofBatch0058 ProofBatch0086 ProofBatch0104 ProofBatch0053 ProofBatch0069 ProofBatch0128 ProofBatch0061 ProofBatch0070 ProofBatch0054 ProofBatch0056 ProofBatch0055 ProofBatch0036 ProofBatch0050 ProofBatch0057 ProofBatch0062 ProofBatch0074 ProofBatch0071 ProofBatch0075 ProofBatch0066 ProofBatch0031 ProofBatch0033 ProofBatch0085 ProofBatch0090 ProofBatch0089 ProofBatch0129 ProofBatch0138 ProofBatch0078 ProofBatch0125 ProofBatch0134 ProofBatch0118 ProofBatch0067 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0095 ProofBatch0132 ProofBatch0133 ProofBatch0126 ProofBatch0080 ProofBatch0077 ProofBatch0123 ProofBatch0124 ProofBatch0076 ProofBatch0087 ProofBatch0131 ProofBatch0135 ProofBatch0139 ProofBatch0092 ProofBatch0099 ProofBatch0081 ProofBatch0084 ProofBatch0082 ProofBatch0091 ProofBatch0072 ProofBatch0060 ProofBatch0088 ProofBatch0100 ProofBatch0101 ProofBatch0098 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0097 ProofBatch0116 ProofBatch0117 ProofBatch0127 ProofBatch0111 ProofBatch0113 ProofBatch0137 ProofBatch0079 ProofBatch0130 ProofBatch0142 ProofBatch0145 ProofBatch0141 ProofBatch0156 ProofBatch0102 ProofBatch0096 ProofBatch0103 ProofBatch0094 ProofBatch0143 ProofBatch0157 ProofBatch0109 ProofBatch0146 ProofBatch0159 ProofBatch0158 ProofBatch0160 ProofBatch0140 ProofBatch0144.
From Stdlib Require Arith Lia List Classical FunctionalExtensionality Relations ZArith.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters SourceAllocation.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.semantics Require ast.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QdZR.
Import Arith Lia List Stdlib.Logic.Classical.
Import QdZP.
Section Pack.
Context {A:Type} (step:A->A) (cells:list A) (xs:list A).
Hypothesis mono:forall x y,step x=step y ->x=y.
Fixpoint lanes(n:nat):list A:=match n with|0=>nil|S m=>xs++map step(lanes m)end.
Lemma YlEs n z:In z(lanes n) ->exists j x,j<n/\ In x xs/\ z=Nat.iter j step x.
Proof.
revert z;induction n as[|n IH];intros z H;[contradiction|].
cbn[lanes]in H;apply in_app_iff in H as[H|H].
- exists 0,z;split;[lia|auto].
- apply in_map_iff in H as(w& <- &H);destruct(IH w H)as(j&x&J&X& ->).
exists(S j),x;split;[lia|split;[exact X|reflexivity]].
Qed.
Lemma YlEt n:length(lanes n)=n*length xs.
Proof. induction n;[reflexivity|cbn[lanes];rewrite length_app,length_map,IHn;reflexivity]. Qed.
Lemma YlEu n:NoDup xs -> (forall x y,In x xs ->In y xs ->forall j,j<n ->x<>step(Nat.iter j step y)) ->NoDup(lanes n).
Proof.
intros D;induction n as[|n IH];intro Apart;[constructor|].
cbn[lanes];apply YlEr;[exact D| |].
- apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply IH;intros x y X Y j J;exact(Apart x y X Y j ltac:(lia)).
- intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(YlEs n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
Qed.
Lemma YlEv n:NoDup xs -> (forall x y,In x xs ->In y xs ->forall j,S j<n ->x<>step(Nat.iter j step y)) -> (forall y,In y xs ->forall j,j<n ->In(Nat.iter j step y)cells) ->n*length xs<=length cells.
Proof.
intros D Apart Live;rewrite<-YlEt;destruct n as[|n];[cbn;lia|].
apply NoDup_incl_length.
- cbn[lanes];apply YlEr;[exact D| |].
+apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply YlEu;[exact D|intros x y X Y j J;apply Apart;auto;lia].
+intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(YlEs n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
- intros z H;destruct(YlEs _ _ H)as(j&x&J&X& ->);exact(Live x X j J).
Qed.
End Pack.
Lemma YlEw {W:Type} (x:nat->W)c: (exists i j,i<j<=c/\x i=x j) ->exists i j,i<j<=c/\x i=x j/\forall u v,u<v<j ->x u<>x v.
Proof.
induction c as[|c IH];intros(i&j&L&E);[lia|].
destruct(classic(exists u v,u<v<=c/\x u=x v))as[H|H].
- destruct(IH H)as(u&v&B&Eq&D);exists u,v;split;[lia|auto].
- exists i,j;split;[exact L|split;[exact E|]];intros u v B Eq;apply H;exists u,v;split;[lia|exact Eq].
Qed.
End QdZR.
Module QdZS.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdZQ QdZR.
Section Walk.
Context {W V:Type} (zero:V) (word:W->V) (mid child:W->W) (cell:W->W->Prop).
Variables(x sl:nat->W) (mem:nat->W->V) (nodes:list W).
Variables(a n cmax:nat) (tag:V).
Variable step:W->W.
Variable qmax:nat.
Hypothesis word_inj:forall u v,word u=word v ->u=v.
  Hypothesis in_nodes:forall i,i<=cmax ->In(x(a+i))nodes/\ In(mid(x(a+i)))nodes/\ In(child(x(a+i)))nodes.
Hypothesis small:length nodes<3*cmax.
Hypothesis mono:forall y z,mid y=mid z ->y=z.
Hypothesis twice:forall y,mid(mid y)=child y.
Hypothesis cache:forall y,cell y(mid y).
Hypothesis child_inj:forall y z,child y=child z ->y=z.
Hypothesis tags:forall i,i<n ->mem(a+i)(x(a+i))=tag.
Hypothesis nz:tag<>zero.
Hypothesis other:forall i,i<=n ->word(x(a+i))<>tag.
Hypothesis nonzero:forall i,i<=n ->word(x(a+i))<>zero.
Hypothesis next_cell:forall i,i<n ->sl(a+S i)=child(x(a+i)).
Hypothesis next_node:forall i,i<n ->mem(a+S i)(sl(a+S i))=word(x(a+S i)).
Hypothesis cleared:forall i c,i<n ->cell(x(a+i))c ->c<>sl(a+i) ->mem(a+S i)c=zero.
Hypothesis kept:forall i c,i<n ->~(cell(x(a+i))c/\c<>sl(a+i)) ->mem(a+S i)c=mem(a+i)c.
Lemma falls i d c:i+d<=n ->mem(a+(i+d))c=mem(a+i)c \/mem(a+(i+d))c=zero.
Proof.
induction d as[|d IH];intro Le;[left;now rewrite Nat.add_0_r|].
replace(i+S d)with(S(i+d))by lia.
destruct(classic(cell(x(a+(i+d)))c/\c<>sl(a+(i+d))))as[[C D]|Out].
- right;exact(cleared(i+d)c ltac:(lia)C D).
- rewrite(kept(i+d)c ltac:(lia)Out);exact(IH ltac:(lia)).
Qed.
Lemma second_lap i p t:x(a+i)=x(a+(i+p)) ->i+p+t<=n ->x(a+(i+t))=x(a+(i+p+t)).
Proof.
intros Same;induction t as[|t IH];intro Le;[now rewrite !Nat.add_0_r|].
specialize(IH ltac:(lia)).
replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
pose proof(next_node(i+t)ltac:(lia))as First;pose proof(next_node(i+p+t)ltac:(lia))as Second.
rewrite(next_cell(i+t)ltac:(lia))in First;rewrite(next_cell(i+p+t)ltac:(lia)),<-IH in Second.
destruct(falls(S(i+t))p(child(x(a+(i+t))))ltac:(lia))as[Keep|Zero];replace(S(i+t)+p)with(S(i+p+t))in*by lia.
- apply word_inj;congruence.
- exfalso;apply(nonzero(S(i+p+t))ltac:(lia));congruence.
Qed.
Hypothesis inj_step:forall y z,step y=step z ->y=z.
Hypothesis listed:forall i,i<=cmax ->forall j,j<4 ->In(Nat.iter j step(x(a+i)))nodes.
Hypothesis writes:forall y j,S j<4 ->cell y(step(Nat.iter j step y)).
Hypothesis fewer:length nodes<4*qmax.
Theorem YlEx:cmax+qmax+2<=n ->exists i p,0<p/\i+p<=n/\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
Proof.
intro Long.
assert(Apart:forall i j,i<=cmax ->j<=cmax ->x(a+i)<>child(x(a+j))).
{ intros i j I J Eq;pose proof(tags i ltac:(lia))as T;rewrite Eq in T.
pose proof(next_node j ltac:(lia))as Ptr;rewrite next_cell in Ptr by lia.
pose proof(other(S j)ltac:(lia))as Diff;pose proof(nonzero(S j)ltac:(lia))as Live.
destruct(falls 0 i(child(x(a+j)))ltac:(lia))as[A|A];destruct(falls 0(S j) (child(x(a+j)))ltac:(lia))as[B|B];cbn in A,B;congruence. }
  assert(Repeat:exists i j,i<j<=cmax/\ x(a+i)=x(a+j)).
{ apply NNPP;intro No.
assert(Gap:forall i j,S i<=cmax ->S j<=cmax ->x(a+S i)<>mid(x(a+S j))).
{ intros i j I J Eq.
destruct(Nat.lt_ge_cases(S j) (S i))as[L|L].
- assert(Away:x(a+S i)<>sl(a+S j)).
{ rewrite next_cell by lia;exact(Apart(S i)j I ltac:(lia)). }
assert(C:cell(x(a+S j))(x(a+S i)))by(rewrite Eq;apply cache).
pose proof(cleared(S j)_ ltac:(lia)C Away)as Z.
pose proof(tags(S i)ltac:(lia))as T.
destruct(falls(S(S j)) (S i-S(S j)) (x(a+S i))ltac:(lia))as[H|H];replace(S(S j)+(S i-S(S j)))with(S i)in H by lia;congruence.
- assert(C:cell(x(a+S i))(child(x(a+S j))))by(rewrite Eq,<-twice;apply cache).
assert(Away:child(x(a+S j))<>sl(a+S i)).
{ rewrite next_cell by lia;intro E;apply child_inj in E;apply No;exists i,(S j);split;[lia|symmetry;exact E]. }
pose proof(cleared(S i)_ ltac:(lia)C Away)as Z.
pose proof(next_node(S j)ltac:(lia))as T;rewrite next_cell in T by lia.
pose proof(nonzero(S(S j))ltac:(lia))as Nz.
destruct(falls(S(S i)) (j-i) (child(x(a+S j)))ltac:(lia))as[H|H];replace(S(S i)+(j-i))with(S(S j))in H by lia;congruence. }
destruct(three_cells nodes(fun i=>x(a+S i))mid child 0(cmax-1)ltac:(lia)ltac:(intros i Hi;cbn[Nat.add];apply in_nodes;lia)ltac:(intros i j I J;cbn[Nat.add];apply Apart;lia)ltac:(intros i j I J;cbn[Nat.add];apply Gap;lia)mono twice child_inj)as(i&j&L&E).
apply No;exists(S i),(S j);split;[lia|exact E]. }
destruct(YlEw(fun i=>x(a+i))cmax Repeat)as(i&j&Ord&Same&Dist).
set(p:=j-i);replace j with(i+p)in*by lia.
assert(P:0<p)by lia.
assert(Short:p<=qmax).
{ destruct(Nat.le_gt_cases p qmax)as[H|H];[exact H|exfalso].
set(ys:=map(fun u=>x(a+(i+S u)))(seq 0 qmax)).
assert(Which:forall y,In y ys ->exists u,u<qmax/\ y=x(a+(i+S u))).
{ intros y Y;apply in_map_iff in Y as(u& <- &U);apply in_seq in U;exists u;split;[lia|reflexivity]. }
assert(B:4*length ys<=length nodes).
{ apply(YlEv step nodes ys inj_step).
- apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros u v U Vv Eq;apply in_seq in U,Vv.
destruct(Nat.lt_trichotomy u v)as[Huv|[Huv|Huv]];[|exact Huv|];exfalso.
+exact(Dist(i+S u) (i+S v)ltac:(lia)Eq).
+exact(Dist(i+S v) (i+S u)ltac:(lia) (eq_sym Eq)).
- intros y z Y Z d D Eq.
destruct(Which y Y)as(u&U& ->);destruct(Which z Z)as(v&Vv& ->).
assert(Away:x(a+(i+S u))<>sl(a+(i+S v))).
{ replace(i+S v)with(S(i+v))by lia;rewrite next_cell by lia;apply Apart;lia. }
pose proof(cleared(i+S v)_ ltac:(lia) (eq_ind_r(cell(x(a+(i+S v)))) (writes _ d D)Eq)Away)as Gone.
pose proof(second_lap i p(S u)Same ltac:(lia))as Again.
pose proof(tags(i+p+S u)ltac:(lia))as Tag;rewrite<-Again in Tag.
destruct(falls(S(i+S v))(i+p+S u-S(i+S v))(x(a+(i+S u)))ltac:(lia))as[F|F];replace(S(i+S v)+(i+p+S u-S(i+S v)))with(i+p+S u)in F by lia;congruence.
- intros y Y d D;destruct(Which y Y)as(u&U& ->);apply listed;lia. }
unfold ys in B;rewrite length_map,length_seq in B;lia. }
  assert(Cells:forall t,i+p+S t<=n ->sl(a+(i+S t))=sl(a+(i+p+S t))).
{ intros t Le;replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
rewrite !next_cell by lia;f_equal;exact(second_lap i p t Same ltac:(lia)). }
  assert(Quiet:forall t c,t<=p ->mem(a+(i+p+1+t))c=mem(a+(i+p+1))c).
{ induction t as[|t IH];intros c Le;[now rewrite Nat.add_0_r|].
rewrite<-(IH c ltac:(lia));replace(i+p+1+S t)with(S(i+p+1+t))by lia.
destruct(classic(cell(x(a+(i+p+1+t)))c/\c<>sl(a+(i+p+1+t))))as[[C D]|Out];[|exact(kept(i+p+1+t)c ltac:(lia)Out)].
rewrite(cleared(i+p+1+t)c ltac:(lia)C D).
pose proof(second_lap i p(S t)Same ltac:(lia))as Node;pose proof(Cells t ltac:(lia))as Cell.
replace(i+p+1+t)with(i+p+S t)in*by lia.
rewrite<-Node in C;rewrite<-Cell in D.
pose proof(cleared(i+S t)c ltac:(lia)C D)as Z.
destruct(falls(S(i+S t))(p-1)c ltac:(lia))as[K|K];replace(S(i+S t)+(p-1))with(i+p+S t)in K by lia;congruence. }
exists(i+p+1),p.
assert(Later:x(a+(i+p+1))=x(a+(i+p+1+p))).
{ pose proof(second_lap i p 1 Same ltac:(lia))as One.
pose proof(second_lap i p(1+p)Same ltac:(lia))as Two.
replace(i+(1+p))with(i+p+1)in Two by lia;replace(i+p+(1+p))with(i+p+1+p)in Two by lia;exact Two. }
split;[exact P|split;[lia|split;[exact Later|split;[|split;[|lia]]]]].
- pose proof(Cells p ltac:(lia))as K;replace(i+S p)with(i+p+1)in K by lia;replace(i+p+S p)with(i+p+1+p)in K by lia;exact K.
- intro c;symmetry;exact(Quiet p c(Nat.le_refl p)).
Qed.
End Walk.
End QdZS.
Module QdZT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaO QaB QJ QgB QU QnL QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F QgE QaR Qa6K Qa6L QQ Qaz.
Import finite_map.
Import QN QT Qa6K QU QQ QJ QgB Qa6F QaO QgE QaB QnL QGo Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ QdK1.
Local Opaque source_work.
Import QdZJ QdZK.
Theorem YlEy {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yrb,s)=(None,t) ->Y8E t \/(empty_step s t/\ bill s Yrb<=208/\ forall a,Ya s(strlit "node")a ->memory s a=panSem.Word(n2w 2)).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybf(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
destruct(YcCW s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yri _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ym8 _ _ _ _ Guard)in E;destruct(YdW _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqr _ _ _ _ Run)as(u&Check&Tail).
pose proof(YID _ _ entry u Code Check)as ->;destruct(Yqr _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YbiY entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y8E fin \/(empty_step z fin/\ bill z actions<=134/\ memory s node=panSem.Word(n2w 2))).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(YlEn z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
split.
2:{ pose proof(QCJ.YeTH s _ _ _ _ N Read)as V.
change(val=Val(memory s(node+(n2w 0+n2w 0))%w))in V.
assert(E0:(node+(n2w 0+n2w 0))%w=node)by(rewrite<-(n2w_w2n node),!word_add_n2w,N.add_0_r;reflexivity).
rewrite E0 in V.
destruct(memory s node)as[tag]eqn:Kind;subst val.
- assert(Key:Ya z(strlit "k")tag).
{ unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Qxv.eq_guard z _ _ _ _ Key G2)as Eq.
destruct(bool_decide _)eqn:B in Eq;[apply bool_decide_spec in B;subst tag;reflexivity|subst w2;vm_compute in B2;discriminate].
}
unfold actions;rewrite(YlEi _ _ _ _ _ G1),B1,(YlEi _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1h z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns) [Price Kind]]].
+left;exact(Yb1d(strlit "k")s fin eq_refl P).
+right;split.
2:{ split;[|intros a Ha;change(Ya s(strlit "node")node)in N;unfold Ya in Ha,N;rewrite N in Ha;injection Ha as<-;exact Kind]. let p:=eval hnf in Yrb in change(bill s p<=208).
rewrite(YlEi _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YlEg _ _ _ _ Check),(YlEg _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YlEl;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YlEl;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply Ycy;[discriminate|assumption])]].
Qed.
End QdZT.
Module QdZU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QaB QJ QgB QXv QU QnL QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qa6G QgE QaR Qbe Qa6K QQ Qa6M Qaz.
Import finite_map.
Import QN QT QmT Qa6K QU QQ QJ QgB Qa6G Qa6F QaO QgE QaFe QXv QaB QnL Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ.
Local Opaque source_work.
Import QdZJ QdZT.
Theorem YlEz {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydz,s)=(None,t) ->~inactive(strlit "go")t -> (Yre t "level"<Yre s "level" \/ (bill s Ydz<=268/\ exists node,Ya s(strlit "node")node/\memory s node=panSem.Word(n2w 2) /\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdW _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdW _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdW _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqr _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Yqr _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcZ _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcU s(YcU(set_var(strlit "r")x1 s)(YcU(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcU(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb17 by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaT).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(YlEy mid z level M Lm Om Choose)as Step.
change(evaluate(YUi,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Yqr _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns) [Price Kind]]].
+destruct(Yb1m z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yre z "level"=Yre s "level").
{ apply remaining_frame;[rewrite(Ybf(strlit "klen")Yrb eq_refl mid z None Choose I)|rewrite(Ybf(strlit "level")Yrb eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply YlEh;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YlEg _ _ _ _ Reset0);fold mid;rewrite(YlEg _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaR;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply YlEl;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
split;[exact(Kind node Nm)|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybf(strlit "next_level")Y43 eq_refl z w None Parent I),(Ybf(strlit "next_slot")Y43 eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Yqr _ _ _ _ Rotate)as(a&A&Ra);destruct(Yqr _ _ _ _ Ra)as(b&B&C).
destruct(YcZ _ _ _ _ A)as(va&Va& ->);destruct(YcZ _ _ _ _ B)as(vb&Vb& ->);destruct(YcZ _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybf(strlit "result")Y6E eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yrb eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybf(strlit "result")Yrb eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y43 in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ym8 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybf(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdZU.
Module QdZV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QJ QU QnL QiN QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K Qaz.
Import finite_map.
Import QN QT QmT QiN Qa6K QU QJ QaO QnL QaFi Q1e QaFk QaFn QaFq Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK4 QaFv QaK5 QdK0 QdK2.
Import SourceSemantics.
Import QaFi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK3 QdZS QdZO QdZU.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdK3.walking entry extra).
Theorem triple_rounds f m r t:rounds YeD Ydz walking f m r t ->r<>Some TimeOut ->Yre(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y2E entry(f i) /\evaluate(Ydz,dec_clock(f i))=(None,f(S i)) /\Y2E entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(Ykaq _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yre(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yre(f(S i))"level"<Yre(f i)"level" \/ (Yre(f(S i))"level"=Yre(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybf(strlit "klen")Ydz eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(Ykaa level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yre(f(Datatypes.S(b+i)))"level"=Yre(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCj(f i)"node");set(sl:=fun i=>YcCj(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YKM _ _ _ N);exact D. }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YKM _ _ _ N),(YKM _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(Ybud(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YKM _ _ _ N),(YKM _ _ _ S);exact(Data c). }
destruct(YlEx(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)YbuX x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed,Dom;lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YlEz(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yre(f(Datatypes.S(b+i)))"level"<Yre(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YKM _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(Ykal _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(Ykal _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(Ykal _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YKM _ _ _ N')in*;rewrite(YKM _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(Ykal _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;apply Dom;lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ YbvA(f(b+(i+q))%nat)=YbvA(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YKM _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(Ykal _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Ykag YeD Ydz walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCu entry _ _ R1 R2).
*apply Ykap;intros k K;cbn[YcCs List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YKM _ _ _ U),(YKM _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YKM _ _ _ U),(YKM _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybvf;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End QdZV.
Module QdZW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QJ QU QnL QiN QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K Qap Qaz.
Import finite_map.
Import QN QT QmT QiN Qa6K Qa6P QU QJ Qap QaO QnL Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK5 QdK0 QdK2.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdK3 QdZJ QdZM QdZN QdZO QdZV.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While YeD Ydz.
Local Abbreviation walking:=(QdK3.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydz,dec_clock s)=(None,u) ->Y2E entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydz,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YE Ydz(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydz,dec_clock s)=(None,u) ->walking u ->source_work YE Ydz(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yre s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YE loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlEq YeD Ydz walking last 268(fun z=>Yre z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(Ykaq _ _ _ Run Rep);subst res.
destruct(Ykar entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(Ykaq _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(YlEp(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yre u "level"<Yre a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yre u "level"=Yre a "level").
{ apply remaining_frame;[exact(Ybf(strlit "klen")Ydz eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top f m r t Rounds NT Top)as M.
change(YE(While YeD Ydz))with 4 in Cost;nia.
Qed.
End Count.
End QdZW.
Module QdZX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QnQ QaM QJ QcW QU QnL QiN QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QgE QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QmT QiN QnQ Qa6P QcW QU Qb4 QO8 QQ QJ Qap QgE QnL Q1e QaFk QaFn QaFo Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaFv QaK1 QaK5 Qa7m QG Qbt QdK3 QdIr QdIp QaQv Qh0 QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydz.
  Import QdZW QdZO.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2E s u ->exists w,eval u YeD=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[YeD YvF eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While YeD Ydz)s ->mapped s ->Y2E s s ->Qb4.Ybr s(While YeD Ydz)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While YeD Ydz)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydz(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeD Ydz u w G Nz ltac:(lia))). }
refine(QdZW.priced_descent s extra 64 last_row next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run YeD Ydz a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(YcaC start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOs start s(proj1 M0)At)as(len&L&Small).
unfold YNM at 1 in Rest;unfold Yva in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb4.Ybr(set_var key v s)q n) ->Qb4.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPe;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While YeD Ydz)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb4.Ybr s(While YeD Ydz) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YE(While YeD Ydz)+(YE(While YeD Ydz)+last_row)*1).
{ eapply(Yn7 YE YeD Ydz(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run YeD Ydz s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Ybvj _ _ Rn)|exact(Bad(YcCY(dec_clock s)u Rn))]. }
change(YE(While YeD Ydz))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While YeD Ydz) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:YbY root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(Qb4.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YbH0 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While YeD Ydz)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIW(While YeD Ydz) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:Ybuz Ybuy entry).
{ intros key In;cbn[Ybuy List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybuc entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End QdZX.
Module QdZY.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ Qgb Qnj QbZ Qa6Q QfO QcL QjG Qgf QdK6 QdK4 QdK8 QdK9 QnU Qfb Qaw Qdk.
Open Scope N_scope.
Import Qx0 QdKS.
Theorem deletion_covered:Yjy(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw Ykav)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Yke6 start M B Descent).
Qed.
Local Transparent over walk_row YbGC.
Import QdZX.
Theorem insert_covered:Yjy(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yac _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",QdYH.fill_price)].
Definition leaf_cost(m:list(mlstring*N))p:=match YmB(over m)2 p with Some k=>k|None=>0 end.
Definition YlF0:=(strlit "_mpt_delete_node",deletion_literal+33)::trie_layers.
Definition YlF1:N:=Eval vm_compute in leaf_cost YlF0(Yh guestFn_node_rlp).
Definition YlF2:=(strlit "node_rlp",YlF1)::YlF0.
Definition YlF3:N:=Eval vm_compute in leaf_cost YlF2(Yh guestFn_node_hash).
Definition set_price:N:=Eval vm_compute in match YmB(over([(strlit "node_hash",YlF3);(strlit "node_rlp",YlF1);(strlit "_mpt_delete_node",deletion_literal+33)]++trie_layers))2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Print deletion_literal.
Definition root_price:N:=Eval vm_compute in leaf_cost((strlit "mpt_set",set_price)::(strlit "node_hash",YlF3)::YlF2) (Yh guestFn_mpt_root).
Print root_price.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",root_price);(strlit "mpt_set",set_price);(strlit "node_hash",YlF3);(strlit "node_rlp",YlF1);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y3n trie_layers.
Proof.
refine(YRu _ _ _ _ _ _ _ Yb23 insert_covered).
refine(YRu _ _ _ _ _ _ _ Yb24 deletion_covered).
exact(YRu _ _ _ _ _ _ Ykbc Yb25 QdYH.fill_covered).
Qed.
Theorem trie_env_covered:Y3n(trie_tops++trie_layers).
Proof. exact(Ykbh _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjy YkKl set_price.
Proof. refine(Ybk _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb26(proj1 tops_named)). Qed.
Theorem sharp_root:Yjy YkKm root_price.
Proof. refine(Ybk _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb27(proj2 tops_named)). Qed.
End QdZY.
Module QdZZ.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK QcL Qgf Qdk Qy8 Qll QzV QaR QbZ.
Import QzZ QA3 QJ QAB QBd Qdk Qx0 QBh QdZB QcM QdYL QdZC QdYn QdYr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qdk QdZG.
Theorem YlF4:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->YYZ replay en QdZH.YlEe).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkML YkLN)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(QdZH.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.
Definition sharper:=(strlit "htab_set",QdVI.YLk)::(strlit "mpt_set",QdZY.set_price)::(strlit "mpt_root",QdZY.root_price)::cached.
Lemma YlF5:Y3n sharper.
Proof.
refine(YRu _ _ _ _ _ _ _ QdXZ.set_declared _).
2:{ unfold Yjy,covered_starts;intros;apply Ydy,QdVI.YUT. }
refine(YRu _ _ _ _ _ _ _ _ QdZY.sharp_set).
2:{ vm_compute;reflexivity. }
refine(YRu _ _ _ _ _ _ cached_prices_ok _ QdZY.sharp_root).
vm_compute;reflexivity.
Qed.
Definition frost_witness:=QdZ7.from_base.
Definition state_at n:=low_root_calc n QdZH.YlEe rate root_paid(over sharper)frost_witness.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End QdZZ.
Module QdZa.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN QQ.
Open Scope N_scope.
Import QJ.
  Definition ends(r:option(panSem.result 64)):bool:=match r with None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Definition pair_price:=(option N*N)%type.
Definition within(v:pair_price)(r:option(panSem.result 64))k:Prop:=if ends r then match fst v with Some n=>k<=n|None=>False end else k<=snd v.
Definition pair_at {F}(s:state 64 F)p v:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->within v r k.
  Definition pair_budget {F}(valid:prog 64 ->state 64 F ->Prop)p v:=forall s:state 64 F,valid p s ->mapped s ->pair_at s p v.
Definition YlF6 {F}(valid:prog 64 ->state 64 F ->Prop):=forall p s q u,mapped s ->valid p s ->child_run p s q u ->valid q u.
Definition pay n(v:pair_price):pair_price:=(option_map(N.add n)(fst v),n+snd v).
Definition follow(v w:pair_price):pair_price:=match fst v with|Some n=>(option_map(N.add n)(fst w),N.max(snd v)(n+snd w))|None=>(None,snd v)end.
  Fixpoint no_exit(p:prog 64):bool:=match p with|Seq a b|If _ a b=>no_exit a&&no_exit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_exit b|panLang.Return _|panLang.Break|panLang.Continue|While _ _|panLang.Call None _ _=>false|_=>true end.
Definition after(quiet:bool)(v w:pair_price):pair_price:=let o:=follow v w in(match fst o with Some n=>Some n|None=>if quiet then None else fst v end,snd o).
Definition choose(v w:pair_price):pair_price:=(match fst v,fst w with Some a,Some b=>Some(N.max a b)|Some a,None=>Some a|None,o=>o end,N.max(snd v)(snd w)).
  Definition settle(v:pair_price):pair_price:=(fst v,N.max(snd v)(match fst v with Some n=>n|None=>0 end)).
Definition caught(v w:pair_price):pair_price:=choose(settle v)(option_map(N.add(snd v))(fst w),snd v+snd w).
Definition YlF7 {A B D}(f:A ->B ->D)(a:option A)(b:option B):option D:=match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.
Section Quote.
Variable marks:prog 64 ->option pair_price.
Variable callee:mlstring ->option pair_price.
Fixpoint pair_quote(p:prog 64):option pair_price:=match marks p with Some v=>Some v|None=>option_map(pay(YE p))(match p with|Dec _ _ _ b=>pair_quote b|Seq a b=>YlF7(after(no_exit a))(pair_quote a)(pair_quote b) |If _ a b=>YlF7 choose(pair_quote a)(pair_quote b) |DecCall _ _ f _ b=>YlF7(fun v w=>follow(settle v)w)(callee f)(pair_quote b) |panLang.Call(Some(_,Some(_,(_,b))))f _=>YlF7 caught(callee f)(pair_quote b) |panLang.Call _ f _=>option_map settle(callee f) |While _ _=>None|Raise _ _=>Some(None,0) |_=>Some(Some 0,0)end)end.
Fixpoint pair_checks {F}(valid:prog 64 ->state 64 F ->Prop)(p:prog 64):Prop:=match marks p with Some v=>pair_budget valid p v|None=>match p with|Seq a b|If _ a b=>pair_checks valid a/\pair_checks valid b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>pair_checks valid b|_=>True end end.
End Quote.
Definition pair_env {F}(valid:prog 64 ->state 64 F ->Prop)(callee:mlstring ->option pair_price):=forall name args p sh v,FLOOKUP Yi name=Some(args,(p,sh)) ->callee name=Some v ->pair_budget valid p v.
Lemma YlF8 n v r k:within v r k ->within(pay n v)r(n+k).
Proof. unfold within,pay;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YlF9 v w r k:ends r=false ->within v r k ->within(follow v w)r k.
Proof. unfold within,follow;intros ->;destruct(fst v);cbn;lia. Qed.
Lemma YlFA v w r0 r j h:ends r0=true ->within v r0 j ->within w r h ->within(follow v w)r(j+h).
Proof. unfold within,follow;intros ->;destruct(fst v);[|intros[]];destruct(ends r),(fst w);cbn;lia. Qed.
Lemma YlFB q v w r k:within(follow v w)r k ->within(after q v w)r k.
Proof. unfold within,after;destruct(ends r),(fst(follow v w));cbn;tauto. Qed.
Lemma YlFC v w r k:ends r=true ->within v r k ->within(after false v w)r k.
Proof. unfold within,after,follow;intros ->;destruct(fst v),(fst w);cbn;try lia;tauto. Qed.
Lemma YlFD v w r k:within v r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YlFE v w r k:within w r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YlFF v r k:within v r k ->within(settle v)r k.
Proof. unfold within,settle;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YlFG v r0 r k:within v r0 k ->ends r=false ->within(settle v)r k.
Proof. unfold within,settle;intros H ->;revert H;destruct(ends r0),(fst v);cbn;lia. Qed.
Lemma YlFH v r0 r k:within v r0 k ->ends r0=true ->ends r=true ->within(settle v)r k.
Proof. unfold within,settle;intros H E1 E2;rewrite E1 in H;rewrite E2;exact H. Qed.
Lemma YlFI v w r k:within(settle v)r k ->within(caught v w)r k.
Proof. exact(YlFD _ _ r k). Qed.
Lemma YlFJ v w r0 r j h:ends r0=false ->within v r0 j ->within w r h ->within(caught v w)r(j+h).
Proof.
intros E V W;unfold caught;apply YlFE;unfold within in*;rewrite E in V;destruct(ends r);cbn[fst snd];[destruct(fst w);cbn;[lia|contradiction]|lia].
Qed.
Lemma YlFK n v r:ends r=false ->within(pay n v)r(n+0).
Proof. unfold within,pay;intros ->;cbn;lia. Qed.
Lemma pay_eq n v r h k:within v r h ->Some(n+h)=Some k ->within(pay n v)r k.
Proof. intros V[= <-];exact(YlF8 n v r h V). Qed.
Lemma YlFL n v r h k:within v r h ->Some(n+(h+0))=Some k ->within(pay n v)r k.
Proof. rewrite N.add_0_r;exact(pay_eq n v r h k). Qed.
Lemma YlFM n v r k:ends r=false ->Some(n+0)=Some k ->within(pay n v)r k.
Proof. intros B[= <-];exact(YlFK n v r B). Qed.
Ltac fail_case W E:=injection E as<- _;refine(YlFM _ _ _ _ _ W);reflexivity.
Ltac paid_by W:=first[refine(pay_eq _ _ _ _ _ _ W)|refine(YlFL _ _ _ _ _ _ W)].
Local Opaque Yi evaluate source_work.
Lemma YlFN {F} p:no_exit p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(Some r,t) ->ends(Some r)=false.
Proof.
revert p;fix IH 1;intros p N s t r E;destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[no_exit]in N;try discriminate N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match goal with H:(_&&_)%bool=true|-_=>apply Bool.andb_true_iff in H as[? ?]end.
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity].
- destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u]eqn:B;injection E as ->_;exact(IH _ N _ _ _ B).
- destruct(evaluate(p1,s))as[[z|]u]eqn:L;[injection E as<- _;exact(IH _ H _ _ _ L)|exact(IH _ H0 _ _ _ E)].
- destruct(eval s e)as[[[v]| |]|];try solve[injection E as<- _;reflexivity].
destruct(negb _);[exact(IH _ H _ _ _ E)|exact(IH _ H0 _ _ _ E)].
- destruct kind as[[dst[[tag[key b]]|]]|];try discriminate N.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity];destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|injection E as<- _;reflexivity];destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
all:repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x eqn:? end end;try discriminate E;try solve[injection E as<- _;reflexivity].
all:try exact(IH _ N _ _ _ E).
- destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity].
destruct(lookup_code _ _ _)as[[body[ls sh1]]|];[|injection E as<- _;reflexivity].
destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
destruct(andb _ _);[|injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u1]eqn:B1;injection E as ->_;exact(IH _ N _ _ _ B1).
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
Qed.
Ltac call_done E W X:=injection E as<- _;paid_by W;rewrite ?N.add_0_r;first[apply YlFI|idtac];first[apply YlFF;exact X|refine(YlFG _ _ _ _ X _);reflexivity|refine(YlFH _ _ _ _ X _ _);reflexivity].
Theorem YlFO {F}(valid:prog 64 ->state 64 F ->Prop)marks callee:YlF6 valid ->pair_env valid callee ->forall p v,pair_checks marks valid p ->pair_quote marks callee p=Some v ->pair_budget valid p v.
Proof.
intros down prices;fix IH 1;intros p v checked Q s V M r t k E good W.
destruct(marks p)as[m0|]eqn:Mk.
{ assert(m0=v)by(destruct p;cbn[pair_quote]in Q;rewrite Mk in Q;congruence);subst m0.
assert(B:pair_budget valid p v)by(destruct p;cbn[pair_checks]in checked;rewrite Mk in checked;exact checked).
exact(B s V M r t k E good W). }
assert(step:forall q u,child_run p s q u ->valid q u)by(intros q u;exact(down p s q u M V)).
pose proof W as full;rewrite YaR in W.
destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[pair_quote]in Q;rewrite Mk in Q;cbn[pair_checks]in checked;rewrite Mk in checked;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection Q as<-;cbn in W;injection W as<-;unfold within,pay;cbn;destruct(ends r);lia].
- destruct(pair_quote marks callee p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
destruct(eval s e)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[fail_case W E].
rewrite<-?YaR in W.
match type of W with context[source_work _ _ ?entry]=>destruct(YaB YE p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry(step _ _(dec_run _ _ _ _ _ _ Val(proj1(bool_decide_spec _)Sh)))M _ _ j B good J)as X end.
exact(pay_eq _ _ _ _ _ X W).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L good J)as X;paid_by W.
destruct(ends(Some z))eqn:N;[|exact(YlFB _ _ _ _ _(YlF9 _ _ _ _ N X))].
destruct(no_exit p1)eqn:Ne;[pose proof(YlFN _ Ne _ _ _ L);congruence|exact(YlFC _ _ _ _ N X)].
+destruct(YaB YE p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L ltac:(discriminate)J)as X.
pose proof(IH _ _ right B u(step _ _(seq_right_run _ _ _ _ L))(YI _ _ _ _ L M)_ _ _ E good H)as Y.
paid_by W;exact(YlFB _ _ _ _ _(YlFA _ _ None _ _ _ eq_refl X Y)).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(eval s e)as[[[w]|fs|nm fs]|]eqn:Val;try solve[fail_case W E].
pose proof(step _ _(branch_run _ p1 p2 s w Val))as Branch.
destruct(negb _);rewrite<-?YaR in W;match type of E with evaluate(?q,_)=_=>destruct(YaB YE q s)as[j J];rewrite J in W end;paid_by W; [exact(YlFD _ _ _ _(IH _ _ left A s Branch M _ _ _ E good J))|exact(YlFE _ _ _ _(IH _ _ right B s Branch M _ _ _ E good J))].
- discriminate Q.
- unfold YgT in W;destruct(callee f)as[a|]eqn:A;destruct kind as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(pair_quote marks callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E];destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[call_done E W X].
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x end end;call_done E W X].
destruct(bool_decide(m=tag))eqn:Tag;[destruct(FLOOKUP(eshapes s)m)as[sx|]eqn:Shape;[destruct(bool_decide(shape_of v=sx)&&is_valid_value s Local var v)eqn:Valid|]|];try solve[call_done E W X].
apply bool_decide_spec in Tag;subst m;apply Bool.andb_true_iff in Valid as(Sh&Valid);apply bool_decide_spec in Sh.
match type of W with context[source_work _ h ?entry]=>destruct(YaB YE h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply handler_run;eassumption)mid _ _ _ E good H)as Y end.
paid_by W;exact(YlFJ _ _(Some(Exception tag v))_ _ _ eq_refl X Y).
- unfold YgT in W;destruct(callee f)as[a|]eqn:A,(pair_quote marks callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E].
destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YlF9;[reflexivity|first[apply YlFF;exact X|refine(YlFG _ _ _ _ X _);reflexivity]]].
match type of E with context[if ?c then _ else _]=>destruct c eqn:Fit end;[|injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YlF9;[reflexivity|refine(YlFG _ _ _ _ X _);reflexivity]].
apply Bool.andb_true_iff in Fit as(Fit1&Fit2);apply bool_decide_spec in Fit1,Fit2.
match type of W with context[source_work _ p ?entry]=>destruct(YaB YE p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[r1 u1]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply continuation_run;eassumption)mid _ _ _ T good H)as Y end.
paid_by W;exact(YlFA _ _(Some(panSem.Return v))_ _ _ eq_refl(YlFF _ _ _ X)Y).
- injection Q as<-;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;fail_case W E.
Qed.
Lemma YlFP {F}root(start:state 64 F):YlF6(reached root start).
Proof. intros p s q u _;exact(reached_child root start p s q u). Qed.
  Lemma YlFQ {F}root(start:state 64 F)p n:YbY root start p n ->pair_budget(reached root start)p(Some n,n).
Proof. intros B s At M r t k E Nt W;pose proof(B s r t k At M E Nt W);unfold within;destruct(ends r);exact H. Qed.
End QdZa.
Module QdZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QbB QfR Qbt Qap Qaz QbQ QcM.
Import panProps.
Import QbZ QdIm QdKb QdZ0.
Import QcV Qbt QdZ9.
Import extra.
Import list.
Import Qs1 Qk3 QQ QaM QbTP QdZA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YlFR:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. Local Transparent Yi. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition clear_cost:N:=Eval vm_compute in YE YlEQ+scan_steps 36 65 32.
Lemma YlFS g n k:YiK g(Some n)=Some k ->k=g+n.
Proof. intros[= <-];reflexivity. Qed.
Lemma YlFT {F}(s:state 64 F):mapped s ->upto s YlEQ clear_cost.
Proof.
intros M r t k E Nt W;change clear_cost with(YE YlEQ+scan_steps 36 65 32).
rewrite YaR in W;unfold YlEQ in W,E;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of W with YiK ?g _=_=>change g with(YE YlEQ)in W end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|apply YlFS in W;subst k;lia].
rewrite(proj1 M)in W,E;unfold lookup_code in W,E;rewrite YlFR in W,E.
destruct(andb _ _)eqn:OK;[|apply YlFS in W;subst k;lia].
destruct(clock s=?0);[apply YlFS in W;subst k;lia|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?b,?entry)]=>destruct(evaluate(b,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE b entry)as[j J];rewrite J in W;assert(N0:Ya entry(strlit "n")(n2w 32))end.
{ apply andb_true_iff in OK as(_&OK);unfold YlEQ in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Op _ _))as[a|]in Args;[|discriminate Args].
change(Some[a;ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "dst",a) |+ (strlit "n",ValWord(n2w 32)))(strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of N0 with Ya ?entry _ _=>pose proof(YhwC entry(n2w 32)(M:mapped entry)N0 ltac:(vm_compute;reflexivity)_ _ _ R ok J)as X end;change(w2n(n2w 32:word 64))with 32 in X.
destruct res as[[]|];cbn beta iota in W;first[apply(YlFS _(j+0))in W|apply YlFS in W];subst k;lia.
Qed.
Definition YlFU:N:=Eval vm_compute in 1+(plain(YlEL "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlER "f1" YkeA 32+plain balance_rest))))))).
Definition YlFV:N:=Eval vm_compute in worth(QmF.region_quote(YlEO None(Some YlFU))no_loops(YaN capped_prices)nonce_rest).
Definition YlFW:N:=Eval vm_compute in 1+(plain(YlEL "f0" 8[panLang.Const(n2w 21)])+(YE(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YE(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlER "f0" nonce_step 8+YlFV))))).
Lemma YlFX:YlFU=1+(plain(YlEL "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlER "f1" YkeA 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl YlFU). Qed.
Lemma YlFY:YlFW=1+(plain(YlEL "f0" 8[panLang.Const(n2w 21)])+(YE(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YE(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlER "f0" nonce_step 8+YlFV))))).
Proof. vm_cast_no_check(eq_refl YlFW). Qed.
Local Opaque quote plain.
Theorem YlFZ {F}:@Yb7 F YE(part "f1")YlFU.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite YlFX;fold(upto s(Seq(YlEL "f1" 32[panLang.Const(n2w 22)])(Seq YlEQ(Seq restart(Seq(length_loop "f1" YkeA)balance_rest))))(1+(plain(YlEL "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(YlER "f1" YkeA 32+plain balance_rest))))))))).
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact M]|intros u E;destruct(YkXd "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlEJ;[exact(YlFT s M)|intros u Z].
pose proof(YI _ _ _ _ Z M)as Mu.
pose proof(YlEM "f1" 32 s u(YeN(strlit "f1")(YlEQ,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcZ _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply YlEJ.
- refine(YlEN "f1" YkeA 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlEM "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact(YI _ _ _ _ L Mu)].
Qed.
Lemma YlFa {F}:@Yb7 F YE nonce_rest YlFV.
Proof.
refine(YlEY None(Some YlFU)nonce_rest YlFV _ _ _).
- assert(R:QmF.marked_regions(YlEO None(Some YlFU))nonce_rest=[(part "f1",YlFU)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact YlFZ.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem YlFb {F}:@Yb7 F YE(part "f0")YlFW.
Proof.
intros s r t k M;revert r t k;rewrite Y8v.
rewrite YlFY;refine(_:upto s _ _).
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact M]|intros u E;destruct(YkXd "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlEI;intros v V;cbn[eval]in V;injection V as<-.
apply YlEI;intros v V;cbn[eval]in V;injection V as<-.
apply YlEJ.
- refine(YlEN "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlEM "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlEH;[exact YlFa|exact(YI _ _ _ _ L M)].
Qed.
  Definition YlFc:prog 64:=match YgG2 with Seq g _=>g|_=>panLang.Skip end.
Example rest_shape:YgG2=Seq YlFc(part "f0").
Proof. vm_compute;reflexivity. Qed.
Definition YlFd:N:=Eval vm_compute in 1+(worth(quote YlFc)+YlFW).
Print YlFd.
Theorem rest_price {F}(s:state 64 F):mapped s ->upto s YgG2 YlFd.
Proof.
intro M;rewrite rest_shape;assert(P:YlFd=1+(plain YlFc+YlFW))by(vm_compute;reflexivity).
rewrite P.
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact M]|intros u E].
apply YlEH;[exact YlFb|exact(YI _ _ _ _ E M)].
Qed.
End QdZb.
Module QdZc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QaO QdL QaZ Q9h Qa0K Qa6.
Import option.
Import Qx4 Qaj Qa0M Q0E QUz Qa0e QfR.
Local Opaque Yi evaluate YaAd.
Open Scope N_scope.
  Inductive laid {F}(original t:state 64 F)arr(p:word 64)(size:N):N ->N ->nat ->Prop:= |laid_end i:laid original t arr p size i size O|laid_item i off len enc n:descriptor t arr(n2w i)(p+n2w off)%w len ->YaBI original(p+n2w off)%w enc len ->off+YaBK enc<=size ->0<w2n len ->off+w2n len<=size ->laid original t arr p size(i+1)(off+w2n len)n ->laid original t arr p size i off(Datatypes.S n).
Lemma YlFe(arr:word 64)i:w2n arr+(i+1)*16<=dimword 64 ->w2n(Ym7 arr(n2w i))=w2n arr+i*16/\w2n(Ym7 arr(n2w i)+n2w 8)%w=w2n arr+i*16+8.
Proof.
intro Space;split.
- rewrite(proj1(Yzx arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity.
- rewrite(proj2(Yzx arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem YlFf {F} (s t:state 64 F)arr i p off len:code s=Yi ->YaAj s(p+off)%w len ->Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "p")p ->Ya s(strlit "off")off ->evaluate(YaAg,s)=(None,t) ->descriptor t arr(n2w i) (p+off)%w len/\ Ya t(strlit "off") (off+len)%w/\ Ya t(strlit "i") (n2w i+n2w 1)%w/\ globals t=globals s/\ (forall a,a<>Ym7 arr(n2w i) ->a<>(Ym7 arr(n2w i)+n2w 8)%w ->memory t a=memory s a).
Proof.
intros C Read A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked") [Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YaAd,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ya7s _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(YaAi _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(YaAd,?u)]=>set(entry:=u)in*end.
destruct(evaluate(YaAd,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yx in MG;injection MG as Mem Glob.
assert(M:memory entry=memory s)by exact Mem.
assert(G:globals entry=globals s)by exact Glob.
assert(AE:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(IE:Ya entry(strlit "i") (n2w i))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(PE:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(OE:Ya entry(strlit "off")off)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(TE:Ya entry(strlit "total")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaAe _ _ _ _ _ _ _ AE IE PE OE TE W)as(Next&Off&Index&Globals&Other).
split;[exact Next|];unfold Ya;cbn[set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change(memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all:destruct(FLOOKUP(locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
Theorem YlFg {F} (original:state 64 F)p size off n:item_layout original p size off n ->forall(s:state 64 F)arr i count hi,code s=Yi ->YRi original s hi ->w2n p+size<=hi ->hi<dimword 64 ->hi<=w2n arr ->w2n arr+count*16<=dimword 64 ->i+N.of_nat n=count ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w count) ->checks s YaBd(fun t=>laid original t arr p size i off n/\ YRi original t hi/\ globals t=globals s/\ forall j a l,j<i ->descriptor s arr(n2w j)a l ->descriptor t arr(n2w j)a l) (fun _=>False).
Proof.
intro Trace;induction Trace as[|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count hi C Mem End Cap Sep Space Count A P I O N r t E;unfold YaBd in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))=Some(ValWord(if i<? count then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(cbn in Count;lia);reflexivity);rewrite G in E.
- cbn in Count;assert(Eq:i=count)by lia;rewrite<-Eq in E;rewrite N.ltb_irrefl in E;injection E as<- <-;split;[constructor|split;[exact Mem|split;[reflexivity|intros;assumption]]].
- rewrite Nat2N.inj_succ in Count;assert(D:(i<? count)=true)by(apply N.ltb_lt;lia).
rewrite D in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAg,dec_clock s))as[out u]eqn:Step.
pose proof(YaBc YaAg eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as<- <-;exact Logic.I|].
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Addr:w2n(p+n2w off)%w=w2n p+off)by(unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert(Ready:YaAj(dec_clock s) (p+n2w off)%w len)by(apply(YaBe(dec_clock s)_ enc _ C);apply(YaBN original(dec_clock s)hi(p+n2w off)%w enc len Mem Cap ltac:(lia)Seen)).
destruct(YlFf(dec_clock s)u arr i p(n2w off)len C Ready A I P O Step)as(Next&O' &I' &Globals&Other).
assert(Keep:YRi original u hi)by(apply(YaBf original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key YaAg=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Fm;exact(Ybf key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Rows&Final&Gl&Held);split;[|split;[exact Final|split;[exact(eq_trans Gl Globals)|]]].
+exact(laid_item original t arr p size i off len enc n(Held i _ _ ltac:(lia)Next)Seen Head Pos Fit Rows).
+intros j a l Lt Row;apply(Held j a l ltac:(lia));destruct Row as(R1&R2).
destruct(YlFe arr i ltac:(lia))as(V1&V2),(YlFe arr j ltac:(lia))as(V3&V4).
split;(rewrite Other;[first[exact R1|exact R2]|intro Eq;apply(f_equal w2n)in Eq;rewrite ?V1,?V2,?V3,?V4 in Eq;lia..]).
Qed.
End QdZc.
Module QdZd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWK QhT Q6b QfR Qx4 Q0E QtJ QaA QGO QUz Qar Qad QQ QU Qax Qa1 QaO QN QT Qet QF4 QdZc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").
Lemma YlFh {F}(original t u:state 64 F)arr p size i off n:laid original t arr p size i off n ->memory u=memory t ->laid original u arr p size i off n.
Proof.
induction 1 as[|i off len enc n D O H P B L IH];intro E;[constructor|].
refine(laid_item original u arr p size i off len enc n _ O H P B(IH E)).
unfold descriptor in*;rewrite E;exact D.
Qed.
Theorem YlFi {F}(s t:state 64 F)hp fp sp p rem out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count n,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count=N.of_nat n/\ laid(dec_clock s)t hp p(w2n rem)0 0 n/\YRi(dec_clock s)t(w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YbBj s t hp fp sp out Map Arena Ord Run)as(count&Result&CountBound&_).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yh in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&number&counted&u&Args&Look&Check&Allocate& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as<-.
rewrite(proj1 Map)in Look.
destruct(YcmE(dec_clock s)counted hp fp sp p rem pc ls sh number Map Arena Ord Bound Look Check)as(n& -> &Layout&Small).
set(size:=n2w(N.of_nat n):word 64)in*.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QtJ.framed s e hp fp sp)by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YaFD _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)as(Mapped&_&Pointer&Below&_).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ybc _ _ _ _ _ _ _ _ Allocate)as(ws&b&l&rt&val&allocated&y&Bytes&Lookup&Alloc&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as<-.
assert(C:code start=Yi)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YAC _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)as(-> &Room&_&_&Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&finish& [= <-] &End& ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq YaBd(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)= (Some(panSem.Return out),finish))in End.
destruct(YdA _ _ _ _ _(YaCo _ YaAg eq_refl)End)as(last&Loop&Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybf array_key YaBd eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybf count_key YaBd eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(YuE _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YRi(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
destruct Below as(D&B&Low).
pose proof Ord as(_&Up&Floor&_).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yab hp(n2w(w2n size*16))));lia. }
pose proof(YlFg(dec_clock s)p(w2n rem)0 n Layout entry hp 0(N.of_nat n) (w2n p+w2n rem)Code Mem(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own&Kept&_).
exists size,n;split;[exact Result|split;[exact Size|]].
pose proof(YbVy _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
pose proof(f_equal(@memaddrs _ _)Same:memaddrs finish=memaddrs last)as LastDomain.
pose proof(f_equal(@be _ _)Same:be finish=be last)as LastBe.
split;[refine(YlFh _ last _ hp p _ _ _ _ Own _);exact LastMemory|].
destruct Kept as(K1&K2&K3);split;[exact(eq_trans LastDomain K1)|split;[exact(eq_trans LastBe K2)|]].
intros a In;change(memory finish a=memory(dec_clock s)a);rewrite LastMemory;exact(K3 a In).
Qed.
End QdZd.
Module QdZe.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ QdX QhP Qmg Qs1 QdIj QdXr QdYx QdYz.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Lemma YlFj p b:Ykw p 0 b<=b.
Proof. unfold Ykw,YkO4,YOr,Yg9,Ycp,wrap in*;lia. Qed.
Lemma YlFk(p n:word 64)k:k<=count_steps(Ykw(w2n p)0(w2n n)) ->k<=count_steps(w2n n).
Proof. pose proof(YlFj(w2n p)(w2n n));unfold count_steps,count_rate;lia. Qed.
Definition YlFl(f n:word 64):N:=if decide(f=n2w 0)then 0 else count_steps(w2n n).
Definition item_paid:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall f a n t w' k,k<=1000+YlFl f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition YlFm:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall f a n t w' k,k<=1100+YlFl f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition YlFn:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced,item_paid].
Lemma YlFo n:YlFl(n2w 0)n=0.
Proof. unfold YlFl;destruct(decide _);congruence. Qed.
Lemma YlFp n:YlFl(n2w 1)n=count_steps(w2n n).
Proof. unfold YlFl;destruct(decide _)as[E|];[apply(f_equal w2n)in E;vm_compute in E;discriminate E|reflexivity]. Qed.
Section Spans.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YlFq:spec_ok(strlit "rlp_item")item_paid.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_known eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try solve[apply Hx].
all:try solve[tests;numbers;lia].
all:try solve[apply Hr;first[rewrite YlFo|rewrite YlFp];try match goal with K:_<=count_steps _|-_=>apply YlFk in K end;lia].
Qed.
Lemma YlFr:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YeO6:specs:=[(strlit "rlp_item",item_paid);(strlit "rlp_fail",fails 10)].
Lemma YlFs:@specs_ok F YeO6.
Proof. apply specs_cons;[exact YlFq|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Theorem YlFt:spec_ok(strlit "rlp_decode_fully")YlFm.
Proof.
apply(body_ok F YeO6 60 _ _ _ _ _ YlFs YlFr eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_decode_fully;open_step;unfold YeO6;look;unfold after in*;try solve[apply Hx].
all:match goal with|-context[EL ?i ?l]=>match l with context[_::_::_::?x::_]=>replace(EL i l)with x by reflexivity end end;cbn beta iota.
all:repeat split;intros;try solve[apply Hx].
all:apply Hr;lia.
Qed.
Lemma YlFu:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition going(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem YlFv:spec_ok(strlit "rlp_list_to_slices")YlFn.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)YlFu eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=Ykw _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>apply YlFk in K;apply(YeY(going n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|lia]. }
intros l u c(o&i&arr&q& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;lia].
all:match goal with|-context[going ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
  Lemma run_paid f Sp ps body sh(s t:state 64 F)vs v k(Q:panSem.v 64 ->N ->Prop):spec_ok f Sp ->FLOOKUP Yi f=Some(ps,(body,sh)) ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->(forall w,Sp vs w(fun _=>True)(fun v _ k=>Q v k)) ->evaluate(body,s)=(Some(panSem.Return v),t) ->source_work YE body s=Some k ->Q v k.
Proof.
intros Ok D M L Sh H E W.
destruct(Ok _ _ _ D s{|wm:=memory s;wg:=FLOOKUP(globals s)|}vs _ _ M(YEl _ s)L Sh(H _)_ _ _ E ltac:(discriminate)W)as(w' &_&R);exact R.
Qed.
End Spans.
End QdZe.
Module QdZf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa0M QsC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa0M QsC Qa0a.
Import Qa0a Qa0e Qa0c.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Ltac descend:=cbv beta;lazymatch goal with| |- checks _(panLang.Seq _ _)_ _=>apply Ya81;descend| |- checks _(panLang.If _ _ _)_ _=>apply Ya82;[intros ? ? ?|intro];descend| |- checks _(panLang.Dec _ _ _ _)_ _=>apply Ya86;intros ? ?;descend| |- checks _(panLang.DecCall _ _ _ _ _)_ _=>apply Ya87;intros ? ? ?;descend| |- checks _(panLang.Call _ _ _)_ _=>first[apply Ya84;cbn[set_var set_locals code]in*;congruence|apply YaAl;intros ? ?;descend] | |- checks _ panLang.Skip _ _=>apply Ya83;descend| |- checks _(panLang.Return _)_ _=>apply Ya85;intros result Val end.
Lemma YlFw {F}(s:state 64 F)c es f r:eval s(panLang.RStruct(panLang.Const c::es))=Some(panSem.RStruct(ValWord f::r)) ->c=f.
Proof. cbn[eval extra.OPT_MMAP];destruct(extra.OPT_MMAP _ _);[|discriminate];intros[= ->_];reflexivity. Qed.
Lemma YlFx {F}(s:state 64 F)e0 e1 e2 e3 f a n t:eval s(panLang.RStruct[e0;e1;e2;e3])=Some(panSem.RStruct[f;a;n;t]) ->eval s e2=Some n.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e0),(eval s e1),(eval s e2),(eval s e3);cbn;try discriminate;intros[= -> -> -> ->];reflexivity.
Qed.
Lemma one_nonzero:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.
Lemma YlFy {F}(s:state 64 F)e n:eval s e=Some(ValWord n) ->eval s(panLang.Cmp asm.NotLower(panLang.Const(n2w 55))e)=Some(ValWord(n2w 0)) ->w2n n<=55 ->False.
Proof.
intros V G Le;cbn[eval]in G;rewrite V in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 55:word 64))with 55 in G.
destruct(55<?w2n n)eqn:Q;[apply N.ltb_lt in Q;lia|change(Some(ValWord(n2w 1:word 64))=Some(ValWord(n2w 0)))in G;exact(one_nonzero(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 1 end)G))].
Qed.
Definition YlFz b(v:panSem.v 64):Prop:=forall f a n t,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->exists len,YaAu b=Some len/\w2n len<=1+w2n n.
Lemma YlG0 {F}(s:state 64 F)p b:code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->checks s(Yh guestFn_rlp_item)(fun _=>False)(YlFz b).
Proof.
intros C P Pre;pose proof(YaAy _ _ _ P Pre)as B.
unfold Yh;cbn[guestFn_rlp_item body];descend.
all:intros f a n t ->Tag Small.
all:pose proof(YlFw _ _ _ _ _ Val)as Hf;rewrite Tag in Hf;try(destruct(one_nonzero Hf)).
all:clear Hf;pose proof(YlFx _ _ _ _ _ _ _ _ _ Val)as Vn;clear Val.
all:short_guards B;unfold YaAu.
all:cbn[word_cmp]in*;repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y)|-_=>injection G as G end;repeat match goal with G:(if _ then n2w 1 else n2w 0) = ?w|- _=>is_var w;subst w end.
all:destruct(b<+n2w 128)%w eqn:C1;try congruence;try destruct(n2w 183<+b)%w eqn:C2;cbn[negb]in*;try congruence.
all:try solve[cbn in Vn;injection Vn as<-;exists(n2w 1);split;[reflexivity|vm_compute;discriminate]].
all:try solve[exfalso;match goal with G:eval ?u(panLang.Cmp _(panLang.Const(n2w 55))_)=_|-_=>exact(YlFy u _ _ Vn G Small)end].
all:eexists;split;[reflexivity|].
all:match goal with G:eval _(Op Sub _)=Some ?v|-_=>cbn[eval extra.OPT_MMAP set_var set_locals locals]in G,Vn;rewrite !FLOOKUP_UPDATE in G,Vn;change(Some(ValWord(b-n2w 128)%w)=Some v)in G;injection G as<-;change(Some(ValWord(b-n2w 128)%w)=Some(ValWord n))in Vn;injection Vn as<- end.
all:unfold word_add;rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|];change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Local Transparent Yi.
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem YlG1 {F}(s u:state 64 F)p enc len f a n t v:code s=Yi ->Ya s(strlit "p")p ->YaBI s p enc len ->evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),u) ->v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n.
Proof.
intros C P Obs E V Tag Small.
destruct enc as[b|b width bs];cbn[YaBI]in Obs.
- destruct Obs as(Pre&Sh);destruct(YlG0 s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&Le);rewrite Sh in S1;injection S1 as<-;exact Le.
- destruct Obs as(Pre&Wd&_);exfalso;destruct(YlG0 s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&_).
unfold YaAu,YaBB in*;repeat match type of S1 with context[if ?c then _ else _]=>destruct c end;congruence.
Qed.
End QdZf.
Module QdZg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ QtJ Qa13.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QaZ QfR Qaz QcM.
Import panProps.
Import QbZ QdIm.
Import extra.
Import list.
Import Qs1 QQ QaM QaD QbTQ QbTP QbTR QdZA QdZb QHP Qq6 QcG QaO QdWN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition Y1x {F}(s:state 64 F)f g a n t:=FLOOKUP(locals s)(strlit f)=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord t]).
Lemma YlG2(g:word 64):(if negb(bool_decide(g=n2w 0))then n2w 1 else n2w 0)=(n2w 0:word 64) ->g=n2w 0.
Proof. destruct(bool_decide(g=n2w 0))eqn:D;[intros _;apply bool_decide_spec in D;exact D|cbn[negb];intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E]. Qed.
Lemma YlG3 {F}(s u:state 64 F)g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:code s=Yi ->Y1x s "f0" g0 a0 n0 t0 ->Y1x s "f1" g1 a1 n1 t1 ->Y1x s "f2" g2 a2 n2 t2 ->Y1x s "f3" g3 a3 n3 t3 ->evaluate(YlFc,s)=(None,u) ->u=s/\g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0.
Proof.
intros C F0 F1 F2 F3 E.
change YlFc with(panLang.If(Cmp asm.NotEqual(Op asm.Or[RField 0(Var Local(strlit "f0"));RField 0(Var Local(strlit "f1"));RField 0(Var Local(strlit "f2"));RField 0(Var Local(strlit "f3"))])(panLang.Const(n2w 0))) (panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip:prog 64)in E.
destruct(YeTP _ _ _ _ C E)as(-> &G);split;[reflexivity|].
unfold Y1x in*;cbn[eval extra.OPT_MMAP]in G;rewrite F0,F1,F2,F3 in G.
change(Some(ValWord(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
assert(Z:(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0)by exact(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 0 end)G).
apply YlG2 in Z.
apply YaSg in Z as(Z0&Z);apply YaSg in Z as(Z1&Z);apply YaSg in Z as(Z2&Z);apply YaSg in Z as(Z3&_);auto.
Qed.
Lemma YlG4 {F}(s t:state 64 F)off f absent c g a n x:code s=Yi ->Y1x s f g a n x ->evaluate(YgG6 off(strlit f)absent c,s)=(None,t) ->w2n n<=32.
Proof.
intros C Fd E;unfold YgG6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Vn:eval s(RField 2(Var Local(strlit f)))=Some(ValWord n))by(cbn[eval];rewrite Fd;reflexivity).
assert(G1:w=if bool_decide(n=n2w 0)then n2w 1 else n2w 0).
{ cbn[eval]in G,Vn;rewrite Vn in G;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
exact(eq_sym(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>w end)G)). }
destruct(bool_decide(n=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst n;vm_compute;discriminate|subst w].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with(negb(bool_decide((n2w 0:word 64)=n2w 0)))in E;rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(?q,s)]=>destruct(evaluate(q,s))as[[r|]u]eqn:Q end;[discriminate E|].
destruct(YeTP _ _ _ _ C Q)as(_&G2).
cbn[eval]in G2,Vn;rewrite Vn in G2;change(Some(ValWord(if negb(bool_decide(n=n2w 32))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(n=n2w 32))eqn:Y;[apply bool_decide_spec in Y;subst n;vm_compute;discriminate|].
pose proof(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w2n w|_=>0 end)G2)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Definition YlG5:=map strlit["f1";"f2";"f3"].
Example to_f1:prefix_target(starts "f1")YlG5(part "f0")=Some(part "f1").
Proof. vm_compute;reflexivity. Qed.
Example to_f2:prefix_target YgG9(map strlit["f2";"f3"])(part "f1")=Some YgG8.
Proof. vm_compute;reflexivity. Qed.
Example guard_ends:falls_through YlFc=true/\falls_through(YlEL "f0" 8[panLang.Const(n2w 21)])=true/\falls_through(YlEL "f1" 32[panLang.Const(n2w 22)])=true.
Proof. vm_compute;repeat split. Qed.
Lemma YlG6 {F}(s:state 64 F)f cap g a n x:Y1x s f g a n x ->length_ok f cap s ->w2n n<=cap.
Proof. intros Fd Ok;apply Ok;unfold YlEK;cbn[eval];rewrite Fd;reflexivity. Qed.
Theorem YlG7 {F}(s t:state 64 F)out g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:mapped s ->Y1x s "f0" g0 a0 n0 t0 ->Y1x s "f1" g1 a1 n1 t1 ->Y1x s "f2" g2 a2 n2 t2 ->Y1x s "f3" g3 a3 n3 t3 ->evaluate(YgG2,s)=(Some(panSem.Return out),t) -> (g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0) /\w2n n0<=8/\w2n n1<=32/\w2n n2<=32/\w2n n3<=32.
Proof.
intros M F0 F1 F2 F3 E;destruct guard_ends as(E0&E1&E2);rewrite rest_shape in E.
destruct(YaE _ _ _ _ _ E0 E)as(u&Gd&Part0).
destruct(YlG3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 M)F0 F1 F2 F3 Gd)as(-> &Tags);split;[exact Tags|].
pose proof Part0 as Sites;rewrite Y8v in Sites.
destruct(YaE _ _ _ _ _ E1 Sites)as(u&L0&_).
destruct(YkXd "f0" 8 _ s u ltac:(reflexivity)M L0)as(-> &Ok0).
split;[exact(YlG6 _ _ _ _ _ _ _ F0 Ok0)|].
destruct(Yhd _ _ _ _ to_f1 _ _ _ _ _(reached_root _ s)Part0)as(v&last&_&Rv&Kv&Part1).
pose proof(QdWN.path_mapped _ _ _ _ M Rv)as Mv.
assert(V1:Y1x v "f1" g1 a1 n1 t1)by(unfold Y1x;rewrite Kv;[exact F1|cbn;auto]).
assert(V2:Y1x v "f2" g2 a2 n2 t2)by(unfold Y1x;rewrite Kv;[exact F2|cbn;auto]).
assert(V3:Y1x v "f3" g3 a3 n3 t3)by(unfold Y1x;rewrite Kv;[exact F3|cbn;auto]).
pose proof Part1 as Sites1;rewrite balance_shape in Sites1.
destruct(YaE _ _ _ _ _ E2 Sites1)as(u&L1&_).
destruct(YkXd "f1" 32 _ v u ltac:(reflexivity)Mv L1)as(-> &Ok1).
split;[exact(YlG6 _ _ _ _ _ _ _ V1 Ok1)|].
destruct(Yhd _ _ _ _ to_f2 _ _ _ _ _(reached_root _ v)Part1)as(z&lz&_&Rz&Kz&Tail).
pose proof(QdWN.path_mapped _ _ _ _ Mv Rz)as Mz.
assert(Z2:Y1x z "f2" g2 a2 n2 t2)by(unfold Y1x;rewrite Kz;[exact V2|cbn;auto]).
assert(Z3:Y1x z "f3" g3 a3 n3 t3)by(unfold Y1x;rewrite Kz;[exact V3|cbn;auto]).
unfold YgG8 in Tail.
destruct(YaE(YgG6 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&D2&Rest).
destruct(YaE(YgG6 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&D3&_).
split;[exact(YlG4 _ _ _ _ _ _ _ _ _ _(proj1 Mz)Z2 D2)|].
pose proof(YI _ _ _ _ D2 Mz)as Mx.
refine(YlG4 x _ _ _ _ _ g3 a3 n3 t3(proj1 Mx)_ D3).
unfold Y1x;rewrite(QaO.Ybf(strlit "f3")(YgG6 40(strlit "f2")(strlit "empty_trie_root")23)eq_refl _ _ _ D2 Logic.I);exact Z3.
Qed.
End QdZg.
Module QdZh.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0a QaWH Qx4 QtJ QBr QrZ Qar QQ QN QT QU QUz QaO.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfR Qx4 QtJ QUz Qar QQ QU QaO QN QT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa0a Qx4 QQ QZ Qdb QU QaWH QbTP QfR Qa0e Qaz QbZ Qap QAZ Qek QcG QHP QdYx QdZc QdZe QdZf QdZA QdZb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YlG8 {F}g args tail(s t:state 64 F)out k:code s=Yi ->evaluate(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->source_work YE(Seq(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail)s=Some k ->exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t) /\source_work YE tail s=Some h/\k=3+operand_steps g+h.
Proof.
intros C E W.
destruct(YaaY _ _ _ _ _ _(fun a b v=>YiD _(eq_refl:falls_through(panLang.If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)=true)_ _ _)E W)as(u&j&h&G&J&Tail&H& ->).
destruct(YeTP _ _ _ _ C G)as(-> &Z);exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
rewrite YaR in J;cbn[work_layer]in J;rewrite Z in J;cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J;cbn[negb]in J.
first[apply(YlFS _(1+0))in J|apply(YlFS _ 1)in J];rewrite J;unfold YE;lia.
Qed.
Lemma YlG9 {F}cost dst f args tail(s t:state 64 F)out k:code s=Yi ->evaluate(Seq(YagO cost dst f args)tail,s)=(Some(panSem.Return out),t) ->source_work YE(Seq(YagO cost dst f args)tail)s=Some k ->exists vs pc ls rt v z j h,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code Yi f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\source_work YE pc(set_locals ls(dec_clock s))=Some j/\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t) /\ source_work YE tail(set_var dst v(set_locals(locals s)z))=Some h/\k=1+(YE(YagO cost dst f args)+j+h).
Proof.
intros C E W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YagO cost dst f args,s))as[r u]eqn:Q;rewrite<-!YaR in W.
destruct(YaB YE(YagO cost dst f args)s)as[a A];rewrite A in W.
unfold YagO in Q,A;rewrite evaluate_eqn in Q;cbn[evaluate_body]in Q.
rewrite YaR in A;cbn[work_layer]in A;unfold YgT in A.
match type of A with YiK ?g _=_=>change g with(YE(YagO cost dst f args))in A end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Q as<- <-;discriminate E].
rewrite C in Q,A;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection Q as<- <-;discriminate E].
destruct(clock s=?0);[injection Q as<- <-;discriminate E|];rewrite ?fix_clock_evaluate in Q.
destruct(evaluate(pc,_))as[res z]eqn:R;rewrite<-?YaR in A.
destruct(YaB YE pc(set_locals ls(dec_clock s)))as[j J];rewrite J in A.
destruct res as[[ | | | |v|tg v|ff]|];try solve[injection Q as<- <-;discriminate E].
- destruct(negb _);[injection Q as<- <-;discriminate E|];destruct(is_valid_value _ _ _ _);[|injection Q as<- <-;discriminate E].
injection Q as<- <-;match type of W with context[source_work YE tail ?x]=>destruct(YaB YE tail x)as[h H];rewrite H in W end.
exists vs,pc,ls,rt,v,z,j,h;split;[reflexivity|split;[exact L|split;[exact R|split;[exact J|split;[exact E|split;[exact H|]]]]]].
apply(YlFS _(j+0))in A;apply(YlFS 1(a+h))in W;rewrite W,A;lia.
- exfalso;destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try solve[injection Q as<- <-;discriminate E].
destruct(_&&_)%bool;[|injection Q as<- <-;discriminate E].
destruct r as[r|];[injection E as ->_|];match type of Q with evaluate(_,?x)=_=>exact(Y8r x _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Q I)end.
Qed.
Lemma YlGA {F}(s t:state 64 F)hi hi':hi'<=hi ->YRi s t hi ->YRi s t hi'.
Proof. intros Le(A&B&Mm);split;[exact A|split;[exact B|intros a In;apply Mm;lia]]. Qed.
Lemma below_trans {F}(s t u:state 64 F)hi:YRi s t hi ->YRi t u hi ->YRi s u hi.
Proof. intros(A&B&Mm)(A1&B1&M1);split;[congruence|split;[congruence|intros a In;rewrite M1,Mm by exact In;reflexivity]]. Qed.
Lemma YlGB {F}(orig s t:state 64 F)name i tail hp fp sp arr src len enc hi out k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->name<>strlit "arr" ->i<4 ->w2n arr+64<=w2n hp ->hi<=w2n arr ->YRi orig s hi ->descriptor s arr(n2w i)src len ->YaBI orig src enc len ->w2n src+YaBK enc<=hi ->evaluate(YgG0 name i tail,s)=(Some(panSem.Return out),t) ->source_work YE(YgG0 name i tail)s=Some k ->exists(entry last:state 64 F)g a n x h,mapped entry/\YaI entry hp fp sp/\Ya entry(strlit "arr")arr/\YRi s entry(w2n hp) /\ FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord x]) /\ (forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\ (g=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n) /\ evaluate(tail,entry)=(Some(panSem.Return out),last) /\source_work YE tail entry=Some h/\k<=1040+YlFl g n+h.
Proof.
intros Map Arena Ord A AN Index Span Low Old Desc Obs Fits Run W.
destruct(YaZF _ _ _ _ _ _ _ _ _ Run W)as(vs&b&ls&sh&v&mid&last&j&h&Args&Look&Exec&J&Next&H& ->).
destruct Desc as(Ptr&Len);destruct(Ycm4 s(strlit "arr")arr i A)as(P&L).
unfold Ycm3 in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Ycm2(strlit "arr")i 0)))as[p0|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Ycm2(strlit "arr")i 8)))as[q0|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg4 _ _ _ R)as(p& ->);destruct(Yg4 _ _ _ S)as(n& ->).
pose proof(YmF _ _ _ _ P R)as Wp;rewrite Ptr in Wp;injection Wp as<-.
pose proof(YmF _ _ _ _ L S)as Wn;rewrite Len in Wn;injection Wn as<-.
rewrite(proj1 Map)in Look;pose proof Look as Known.
unfold lookup_code in Known;rewrite QdZf.item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
match type of Exec with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(run_paid F _ _ _ _ _ en mid[ValWord src;ValWord len]v j(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+YlFl f n) (YlFq F)QdZf.item_known Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Exec J)as(g&a&n&x&Result&Jb).
assert(Pre:QtJ.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YYv _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M&_&Pm&Below&_).
match type of Next with evaluate(_,?x)=_=>set(entry:=x)in*end.
exists entry,last,g,a,n,x,h;split;[exact M|split;[exact Pm|split;[|split;[|split;[|split;[|split;[|split;[exact Next|split;[exact H|]]]]]]]]].
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=strlit "arr"));[contradiction|exact A].
- apply(YlGA _ _(w2n fp));[destruct Ord as(_&Up&Lw&_);lia|exact Below].
- unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction].
- intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
- intros Tag Small;refine(YlG1 en mid src enc len g a n x v(proj1 Map)_ _ Exec Result Tag Small).
+unfold en,Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord src) |+ (strlit "len",ValWord len))(strlit "p")=Some(ValWord src));rewrite !FLOOKUP_UPDATE;reflexivity.
+refine(YaBN orig en hi src enc len Old _ Fits Obs);pose proof(w2n_lt arr);lia.
- assert(Steps:YE(YgG0 name i tail)<=40)by(unfold YgG0,Ycm3,Ycm2;cbn;lia).
unfold YgG0 in Steps;lia.
Qed.
Lemma YlGC {F}(orig t:state 64 F)arr p size:laid orig t arr p size 0 0 4 ->exists l0 l1 l2 l3 e0 e1 e2 e3,let o1:=0+w2n l0 in let o2:=o1+w2n l1 in let o3:=o2+w2n l2 in o3+w2n l3=size/\ (descriptor t arr(n2w 0)(p+n2w 0)%w l0/\YaBI orig(p+n2w 0)%w e0 l0/\0+YaBK e0<=size) /\ (descriptor t arr(n2w 1)(p+n2w o1)%w l1/\YaBI orig(p+n2w o1)%w e1 l1/\o1+YaBK e1<=size) /\ (descriptor t arr(n2w 2)(p+n2w o2)%w l2/\YaBI orig(p+n2w o2)%w e2 l2/\o2+YaBK e2<=size) /\ (descriptor t arr(n2w 3)(p+n2w o3)%w l3/\YaBI orig(p+n2w o3)%w e3 l3/\o3+YaBK e3<=size).
Proof.
intro H.
inversion H as[|i0 f0 l0 e0 m0 D0 O0 H0 P0 B0 T0];subst.
inversion T0 as[|i1 f1 l1 e1 m1 D1 O1 H1 P1 B1 T1];subst.
inversion T1 as[|i2 f2 l2 e2 m2 D2 O2 H2 P2 B2 T2];subst.
inversion T2 as[|i3 f3 l3 e3 m3 D3 O3 H3 P3 B3 T3];subst.
inversion T3;subst.
exists l0,l1,l2,l3,e0,e1,e2,e3;cbv zeta;split;[congruence|].
repeat split;try eassumption;first[exact(proj1 D0)|exact(proj2 D0)|exact(proj1 D1)|exact(proj2 D1)|exact(proj1 D2)|exact(proj2 D2)|exact(proj1 D3)|exact(proj2 D3)].
Qed.
End QdZh.
Module QdZi.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0b Qa0a Qx4 Q6b QtJ QBr Qa1C Qar Qad QQ QN QT QU QUz QaO.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q6b QfR Qx4 QtJ QUz Qar Qad QQ QU QaO QN QT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa0a Qx4 QQ QU QbTO QbTP QfR Qa0e Qaz QbZ Qap QxY QAZ QHP QdYx QdZc QdZd QdZe QdZf QdZ9 QdZA QdZb QdZg QdZh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition YlGD:prog 64:=Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))YgFy.
Definition YlGE(e:exp 64)n q:prog 64:=Seq(panLang.If(Cmp asm.NotEqual e(panLang.Const(n2w n)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip)q.
Definition YlGF:list(exp 64):=[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))].
Definition quad:=Comb[One;One;One;One].
Definition zeros:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Example leaf_shape:leaf_body=Dec(strlit "it")quad zeros(Dec(strlit "e")One(panLang.Const(n2w 0)) (Seq(YagO 20(strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")]) (YlGE(RField 0(Var Local(strlit "it")))1(DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")YlGF(YlGE(RField 1(Var Local(strlit "sl")))4 YlGD))))).
Proof. vm_compute;reflexivity. Qed.
Example fields_shape:YgFy=YgG0(strlit "f0")0(YgG0(strlit "f1")1(YgG0(strlit "f2")2(YgG0(strlit "f3")3 YgG2))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlGG f n:YlFl f n<=count_steps(w2n n).
Proof. unfold YlFl;destruct(decide _);lia. Qed.
Lemma YlGH {F}(s u:state 64 F)arr i src len fence:i<4 ->w2n arr+64<=fence ->fence<=dimword 64 ->YRi s u fence ->descriptor s arr(n2w i)src len ->descriptor u arr(n2w i)src len.
Proof.
intros I Room Cap(_&_&Keep)(A&B);destruct(YlFe arr i ltac:(lia))as(V1&V2).
split;rewrite Keep;try assumption;lia.
Qed.
Lemma YlGI n0 n1 n2 n3 l0 l1 l2 l3 size:n0<=8 ->n1<=32 ->n2<=32 ->n3<=32 ->l0<=1+n0 ->l1<=1+n1 ->l2<=1+n2 ->l3<=1+n3 ->0+l0+l1+l2+l3=size ->size<=108.
Proof. lia. Qed.
Definition YlGJ:N:=4*1040+YlFd.
  Theorem YlGK {F}(orig s t:state 64 F)hp fp sp arr(p size:word 64)hi out k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+64<=w2n hp ->w2n p+w2n size<=hi ->hi<=w2n arr ->YRi orig s hi ->laid orig s arr p(w2n size)0 0 4 ->evaluate(YgFy,s)=(Some(panSem.Return out),t) ->source_work YE YgFy s=Some k ->w2n size<=108/\k<=YlGJ.
Proof.
intros M0 A0 Ord R0 Room Hi Low U0 Laid E0 W0.
destruct(YlGC _ _ _ _ _ Laid)as(l0&l1&l2&l3&e0&e1&e2&e3&Sum& (D0&O0&H0) & (D1&O1&H1) & (D2&O2&H2) & (D3&O3&H3));cbv zeta in*.
pose proof(w2n_lt arr)as Ar;pose proof(w2n_lt hp)as Hr.
assert(At:forall o,o<=w2n size ->w2n(p+n2w o)%w=w2n p+o)by(intros o Le;unfold word_add;rewrite !w2n_n2w,(N.mod_small o),N.mod_small by lia;reflexivity).
assert(Hh:hi<=w2n hp)by lia;assert(Hc:w2n hp<=dimword 64)by lia.
rewrite fields_shape in E0,W0.
destruct(YlGB orig s t(strlit "f0")0 _ hp fp sp arr _ l0 e0 hi out k M0 A0 Ord R0 ltac:(discriminate)ltac:(lia)Room Low U0 D0 O0 ltac:(rewrite At by lia;lia)E0 W0)as(s1&r1&g0&a0&n0&x0&h1&M1&A1&R1&K1&F0&L1&B0&E1&W1&C0).
pose proof(below_trans _ _ _ _ U0(YlGA _ _ _ hi Hh K1))as U1.
destruct(YlGB orig s1 r1(strlit "f1")1 _ hp fp sp arr _ l1 e1 hi out h1 M1 A1 Ord R1 ltac:(discriminate)ltac:(lia)Room Low U1(YlGH _ _ _ 1 _ _ _ ltac:(lia)Room Hc K1 D1)O1 ltac:(rewrite At by lia;lia)E1 W1)as(s2&r2&g1&a1&n1&x1&h2&M2&A2&R2&K2&F1&L2&B1&E2&W2&C1).
pose proof(below_trans _ _ _ _ K1 K2)as J2;pose proof(below_trans _ _ _ _ U1(YlGA _ _ _ hi Hh K2))as U2.
destruct(YlGB orig s2 r2(strlit "f2")2 _ hp fp sp arr _ l2 e2 hi out h2 M2 A2 Ord R2 ltac:(discriminate)ltac:(lia)Room Low U2(YlGH _ _ _ 2 _ _ _ ltac:(lia)Room Hc J2 D2)O2 ltac:(rewrite At by lia;lia)E2 W2)as(s3&r3&g2&a2&n2&x2&h3&M3&A3&R3&K3&F2&L3&B2&E3&W3&C2).
pose proof(below_trans _ _ _ _ J2 K3)as J3;pose proof(below_trans _ _ _ _ U2(YlGA _ _ _ hi Hh K3))as U3.
destruct(YlGB orig s3 r3(strlit "f3")3 _ hp fp sp arr _ l3 e3 hi out h3 M3 A3 Ord R3 ltac:(discriminate)ltac:(lia)Room Low U3(YlGH _ _ _ 3 _ _ _ ltac:(lia)Room Hc J3 D3)O3 ltac:(rewrite At by lia;lia)E3 W3)as(s4&r4&g3&a3&n3&x3&h4&M4&A4&R4&K4&F3&L4&B3&E4&W4&C3).
assert(V0:Y1x s4 "f0" g0 a0 n0 x0)by(unfold Y1x;rewrite L4,L3,L2 by discriminate;exact F0).
assert(V1:Y1x s4 "f1" g1 a1 n1 x1)by(unfold Y1x;rewrite L4,L3 by discriminate;exact F1).
assert(V2:Y1x s4 "f2" g2 a2 n2 x2)by(unfold Y1x;rewrite L4 by discriminate;exact F2).
destruct(YlG7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M4 V0 V1 V2 F3 E4)as((G0&G1&G2&G3) &S0&S1&S2&S3).
pose proof(rest_price s4 M4 _ _ _ E4 ltac:(discriminate)W4)as Last.
rewrite G0,YlFo in C0;rewrite G1,YlFo in C1;rewrite G2,YlFo in C2;rewrite G3,YlFo in C3.
split;[refine(YlGI _ _ _ _ _ _ _ _ _ S0 S1 S2 S3(B0 G0 _)(B1 G1 _)(B2 G2 _)(B3 G3 _)Sum);lia|unfold YlGJ;lia].
Qed.
Lemma YlGL(a b c d a' b' c' d':word 64):panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d]=panSem.RStruct[ValWord a';ValWord b';ValWord c';ValWord d'] ->a=a' /\c=c'.
Proof. intros[= -> -> -> ->];auto. Qed.
Lemma YlGM(a b a' b':word 64):panSem.RStruct[ValWord a;ValWord b]=panSem.RStruct[ValWord a';ValWord b'] ->b=b'.
Proof. intros[= -> ->];auto. Qed.
Definition YlGN:N:=Eval vm_compute in 200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+YlGJ.
Print YlGN.
Lemma YlGO j1 j2 j3 size c:j1<=1100+count_steps size ->j2<=1000+count_steps size+540*4 ->j3<=YlGJ ->size<=108 ->c<=200 ->c+j1+j2+j3<=YlGN.
Proof.
intros A B D E G;change YlGN with(200+(1100+count_steps 108)+(1000+count_steps 108+540*4)+YlGJ).
unfold count_steps,count_base,count_rate in*;lia.
Qed.
Theorem YlGP {F}(s t:state 64 F)hp fp sp ptr rem out k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->w2n ptr+w2n rem<=w2n hp ->evaluate(leaf_body,s)=(Some(panSem.Return out),t) ->source_work YE leaf_body s=Some k ->k<=YlGN.
Proof.
intros Map Arena Ord P N Bound Run W;rewrite leaf_shape in Run,W.
destruct(Y2w _ _ _ _ _ _ _ _ Run W)as(it&z1&w1&_&Run1&W1& ->).
destruct(Y2w _ _ _ _ _ _ _ _ Run1 W1)as(er&z2&w2&_&Run2&W2& ->).
lazymatch type of Run2 with evaluate(_,?x)=_=>set(start:=x)in*end.
destruct(YlG9 _ _ _ _ _ _ _ _ _(proj1 Map:code start=Yi)Run2 W2)as(vs&pc&ls&sh&value&parsed&j1&w3&Args&Look&Parse&J1&Run3&W3& ->).
assert(Vs:vs=[ValWord ptr;ValWord rem]).
{ unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,N;change(extra.OPT_MMAP(fun x=>x)[FLOOKUP(locals s)(strlit "p");FLOOKUP(locals s)(strlit "n")]=Some vs)in Args.
rewrite P,N in Args;injection Args as<-;reflexivity. }
subst vs;set(entry0:=set_locals ls(dec_clock start))in Parse,J1.
assert(Was:QtJ.framed s entry0 hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaHV _ _ _ _ Look s entry0 parsed hp fp sp value Was Parse)as(Mp&_&Hp&_).
destruct(YaAt ptr rem value(YaAs ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&size&Shape&Lower&End).
pose proof Look as Known;unfold lookup_code in Known;rewrite YlFr in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
pose proof(run_paid F _ _ _ _ _ entry0 parsed[ValWord ptr;ValWord rem]value j1(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1100+YlFl f n) (YlFt F)YlFr Map eq_refl eq_refl(fun w=>conj(fun _=>I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Parse J1)as(f0&a0&n0&x0&Result&Jb).
rewrite Shape in Result;destruct(YlGL _ _ _ _ _ _ _ _ Result)as(<- & <-).
pose proof(YlGG tag size)as Lp;subst value.
set(before:=set_var(strlit "it")_(set_locals(locals start)parsed))in Run3,W3.
destruct(YlG8 _ _ _ before _ _ _(proj1 Mp)Run3 W3)as(w4&_&Run4&W4& ->).
destruct(YaZF _ _ _ _ _ _ _ _ _ Run4 W4)as(vs&b&l&rt&rv&sliced&q&j2&w5&A&Lookup&Slice&J2&Run5&W5& ->).
unfold YlGF in A;cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as<-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
pose proof Lookup as Known;unfold lookup_code in Known;rewrite YlFu in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in*end.
pose proof(run_paid F _ _ _ _ _ entry sliced[ValWord data;ValWord size]rv j2(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n) (YlFv F)YlFu Mp eq_refl eq_refl(fun w=>conj(fun _=>I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Slice J2)as(a1&n1&Result1&Jc).
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:w2n data+w2n size<=w2n hp)by lia.
destruct(YlFi entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len Fits Slice)as(count&m&Rv&Cm&Laid&Kept).
destruct(YbBj entry sliced hp fp sp _ Mp Hp Ord Slice)as(other&Eq&_&Frame).
rewrite Rv in Eq,Result1;pose proof(YlGM _ _ _ _ Eq);subst other;pose proof(YlGM _ _ _ _ Result1);subst n1 rv.
set(after:=set_var(strlit "sl")_(set_locals(locals before)sliced))in Run5,W5.
pose proof(YI _ _ _ _ Slice Mp)as Mc.
destruct(YlG8 _ _ _ after _ _ _(proj1 Mc)Run5 W5)as(w6&Four&Run6&W6& ->).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span&Ptr' &Ord' &_&_).
destruct(Y2w _ _ _ _ _ _ _ _ Run6 W6)as(arr&finish&w7&V&Fields&W7& ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as<-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ar:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(m=4%nat)by(change(w2n(n2w 4:word 64))with 4 in Cm;lia);subst m.
destruct(YlGK(dec_clock entry)en finish(Yab hp(n2w(4*16)))fp sp hp data size(w2n data+w2n size)out w7 Mc Ptr' Ord' Ar Span(N.le_refl _)Fits Kept(YlFh _ sliced en _ _ _ _ _ _ Laid eq_refl)Fields W7)as(Small&Cost).
change(w2n(n2w 4:word 64))with 4 in Jc.
refine(N.le_trans _ _ _ _(YlGO j1 j2 w7(w2n size)200 ltac:(lia)Jc Cost Small(N.le_refl _))).
clear;unfold YE,YagO,YlGF,zeros;cbn[operand_steps List.fold_right];lia.
Qed.
End QdZi.
Module QdZj.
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
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4 Qar.
Import Qgf QzV QaR Qpg QbZ.
Import QJ QdZA QdZ9 Qx0.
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
Import QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX Qs1.
Import QdJG Qs1 QdIj Qar QdZa QdZA QdZB QdZi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Fixpoint calm(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>false|Seq a b|If _ a b=>calm a&&calm b|Dec _ _ _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>calm q|_=>true end.
Definition jumps(r:option(panSem.result 64)):bool:=match r with Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Lemma YlGQ {F} e q:forall(s t:state 64 F)r,evaluate(While e q,s)=(r,t) ->jumps r=false.
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t r E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try(injection E as<- <-;reflexivity);destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;reflexivity|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try(injection E as<- <-;reflexivity);pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Lemma YlGR {F}:forall p,calm p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->jumps r=false.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[calm]in C;try solve[exact(YlGQ _ _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try apply andb_true_iff in C as[C1 C2].
all:repeat match type of E with|evaluate _=_=>eapply IH;[|exact E];assumption|(let(_,_):=evaluate _ in _)=_=>let R:=fresh "R" in match type of E with context[evaluate ?x]=>destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R end;cbv beta iota zeta in E|context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R end.
all:try solve[injection E as<- <-;first[reflexivity|eapply IH;[|eassumption];assumption]]. all:unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;reflexivity.
Qed.
Fixpoint surely(p:prog 64):bool:=match p with panLang.Return _=>true|Seq a b=>surely a||surely b|Dec _ _ _ q|DecCall _ _ _ _ q=>surely q|_=>false end.
Lemma YlGS {F}:forall p,surely p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->r<>None.
Proof.
fix IH 1;intros p C s t r E;destruct p;try discriminate C;cbn[surely]in C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match type of E with|evaluate _=_=>eapply IH;[|exact E];first[assumption|apply orb_true_iff in C as[C|C];[exfalso;eapply(IH _ C);[eassumption|reflexivity]|exact C]] |context[match evaluate ?x with _=>_ end]=>let R:=fresh "R" in destruct(evaluate x)as[[[ | | | |v|tg v|ff]|]u]eqn:R|context[match ?x with _=>_ end]=>let R:=fresh "D" in destruct x eqn:R end.
all:try solve[injection E as<- <-;first[discriminate|eapply IH;[|eassumption];assumption]].
Qed.
Example leaf_exits:calm leaf_body=true/\surely leaf_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YlGT {F}(s t:state 64 F)r:evaluate(leaf_body,s)=(r,t) ->ends r=true ->exists out,r=Some(panSem.Return out).
Proof.
intros E Ok;pose proof(YlGR _(proj1 leaf_exits)_ _ _ E)as J;pose proof(YlGS _(proj2 leaf_exits)_ _ _ E)as N0.
destruct r as[[]|];try discriminate Ok;try discriminate J;[eexists;reflexivity|contradiction].
Qed.
  Definition YlGU {F}(u:state 64 F):Prop:=exists hp fp sp ptr rem,YaI u hp fp sp/\YbA hp fp sp/\ Ya u(strlit "p")ptr/\Ya u(strlit "n")rem/\w2n ptr+w2n rem<=w2n hp.
Definition YlGV:pair_price:=(Some YlGN,YlEU).
Lemma leaf_paid {F}(valid:prog 64 ->state 64 F ->Prop):(forall u,valid leaf_body u ->mapped u ->YlGU u) ->pair_budget valid leaf_body YlGV.
Proof.
intros Ready s V M r t k E Nt W;unfold within;destruct(ends r)eqn:Ok.
- destruct(YlGT s t r E Ok)as(out& ->);destruct(Ready s V M)as(hp&fp&sp&ptr&rem&A&O&P&N0&B).
exact(YlGP s t hp fp sp ptr rem out k M A O P N0 B E W).
- exact(YlEa s r t k M E Nt W).
Qed.
Definition two_of(l:list(mlstring*pair_price))(f:mlstring):option pair_price:=match List.find(fun x=>bool_decide(fst x=f))l with Some x=>Some(snd x)|None=>option_map(fun n=>(Some n,n))(over cached f)end.
Definition YlGW l p:pair_price:=match pair_quote(fun _=>None)(two_of l)(Yh p)with Some v=>v|None=>(None,0)end.
Definition YlGX:=[(strlit "decode_account_from_leaf",YlGV)].
Definition YlGY:pair_price:=Eval vm_compute in YlGW YlGX guestFn_ws_get_account_optional.
Definition YlGZ:=(strlit "ws_get_account_optional",YlGY)::YlGX.
Definition YlGa:pair_price:=Eval vm_compute in YlGW YlGZ guestFn_ws_storage_root_of.
Definition YlGb:=(strlit "ws_storage_root_of",YlGa)::YlGZ.
Definition YlGc:pair_price:=Eval vm_compute in YlGW YlGb guestFn_cache_get_root.
Definition YlGd:=(strlit "cache_get_root",YlGc)::YlGb.
Print YlGY.
Print YlGa.
Print YlGc.
Print optional_cost.
Print root_cost.
Print cache_cost.
  Lemma YlGe {F}(valid:prog 64 ->state 64 F ->Prop)l f args p sh v:pair_env valid(two_of l) ->FLOOKUP Yi f=Some(args,(p,sh)) ->pair_budget valid p v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros E D B g args' q sh' w D' Q;unfold two_of in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;cbn[snd]in Q;injection Q as<-;exact B.
- exact(E _ _ _ _ _ D' Q).
Qed.
Lemma YlGf {F}(valid:prog 64 ->state 64 F ->Prop)l f d v:YlF6 valid ->pair_env valid(two_of l) ->FLOOKUP Yi f=Some(match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end,(Yh d,One)) ->pair_quote(fun _=>None)(two_of l)(Yh d)=Some v ->pair_env valid(two_of((f,v)::l)).
Proof.
intros Dn E D Q;refine(YlGe valid l f _ _ _ v E D(YlFO valid _ _ Dn E _ v _ Q)).
generalize(Yh d);fix IH 1;intros p;destruct p;cbn;auto.
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;auto.
Qed.
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Rows:YhX root start(over cached).
Hypothesis Ready:forall u,reached root start leaf_body u ->mapped u ->YlGU u.
Theorem YlGg:pair_env(reached root start)(two_of YlGd).
Proof.
assert(E0:pair_env(reached root start)(two_of[])).
{ intros f args p sh v D Q;cbn in Q;destruct(over cached f)as[n|]eqn:L;[|discriminate Q];injection Q as<-;exact(YlFQ root start p n(Rows _ _ _ _ _ D L)). }
assert(E1:pair_env(reached root start)(two_of YlGX))by exact(YlGe _ _ _ _ _ _ _ E0 account_decl(leaf_paid _ Ready)).
assert(E2:pair_env(reached root start)(two_of YlGZ))by(refine(YlGf _ _ _ guestFn_ws_get_account_optional _(YlFP root start)E1 _ _);vm_compute;reflexivity).
assert(E3:pair_env(reached root start)(two_of YlGb))by(refine(YlGf _ _ _ guestFn_ws_storage_root_of _(YlFP root start)E2 _ _);vm_compute;reflexivity).
refine(YlGf _ _ _ guestFn_cache_get_root _(YlFP root start)E3 _ _);vm_compute;reflexivity.
Qed.
  Definition failing(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0|_=>extra end.
Lemma YlGh p n m extra:pair_budget(reached root start)p(Some n,m) ->m<=n+extra ->calm p=true ->surely p=true ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=n+failing r extra.
Proof.
intros B Le C1 C2 s r t k At M E Nt W;pose proof(B s At M r t k E Nt W)as H;unfold within in H.
pose proof(YlGR _ C1 _ _ _ E)as J;pose proof(YlGS _ C2 _ _ _ E)as N0.
destruct r as[[]|];cbn in*;try discriminate J;try contradiction;lia.
Qed.
Definition normal(v:pair_price):N:=match fst v with Some n=>n|None=>0 end.
Theorem YlGi name d v extra:List.In(name,d,v)[(strlit "ws_get_account_optional",guestFn_ws_get_account_optional,YlGY);(strlit "ws_storage_root_of",guestFn_ws_storage_root_of,YlGa);(strlit "cache_get_root",guestFn_cache_get_root,YlGc)] ->snd v<=normal v+extra ->forall s r t k,reached root start(Yh d)s ->mapped s ->evaluate(Yh d,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh d)s=Some k ->k<=normal v+failing r extra.
Proof.
intros In Le.
assert(B:pair_budget(reached root start)(Yh d)v).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]].
- refine(YlGg(strlit "ws_get_account_optional")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlGg(strlit "ws_storage_root_of")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlGg(strlit "cache_get_root")_ _ One _ _ _);vm_compute;reflexivity. }
assert(S:v=(Some(normal v),snd v) /\calm(Yh d)=true/\surely(Yh d)=true).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]];vm_compute;repeat split. }
destruct S as(S&C1&C2);rewrite S in B;exact(YlGh _ _ _ extra B Le C1 C2).
Qed.
End Readers.
End QdZj.
Module QdZk.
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
Import list.
Import QJ QuK Qqo Qi2 Qe4 QCo Qpu.
Local Opaque root_lookup.
Import QJ Qe7 Qap Qhz QaR Qpu.
Local Opaque root_lookup.
Import QdYI.
Import QdYt QdZZ Qx0.
Definition reserve:N:=160000000000000.
Definition readers a b c:=fast_price(strlit "cache_get_root")c(fast_price(strlit "ws_storage_root_of")b(fast_price(strlit "ws_get_account_optional")a(over sharper))).
Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:YhX root start(over sharper).
Definition on_return p a:=forall(s:state 64 F)v t k,reached root start p s ->mapped s ->evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YE p s=Some k ->k<=a.
Lemma YlGj price name ps p sh n high:YlED root start reserve price ->FLOOKUP Yi name=Some(ps,(p,sh)) ->over sharper name=Some high ->high<=reserve ->on_return p n ->YlED root start reserve(fast_price name n price).
Proof.
intros Base D A Fits Cost f args body rt a L Q;unfold fast_price in Q.
destruct(bool_decide(f=name))eqn:H;[|exact(Base _ _ _ _ _ L Q)].
apply bool_decide_spec in H;subst f;rewrite D in L;injection L as<- <- <-;injection Q as<-.
intros s r t k R M E Nt W.
pose proof(Env _ _ _ _ _ D A s _ _ _ R M E Nt W)as B.
destruct r as[[]|];cbn[YlEC];try lia.
exact(N.le_trans _ _ _(Cost _ _ _ _ R M E W)(N.le_add_r _ _)).
Qed.
Lemma YlGk a b c:on_return(Yh guestFn_ws_get_account_optional)a ->on_return(Yh guestFn_ws_storage_root_of)b ->on_return(Yh guestFn_cache_get_root)c ->YlED root start reserve(readers a b c).
Proof.
intros A B C;unfold readers.
refine(YlGj _ _[(strlit "cache",One);(strlit "addr",One)]_ One _ QdZB.cache_cost _ _ _ _ C).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(YlGj _ _[(strlit "addr",One)]_ One _ QdZB.root_cost _ _ _ _ B).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
refine(YlGj _ _[(strlit "addr",One)]_ One _ QdZB.optional_cost _ _ _ _ A).
2,3:vm_compute;reflexivity.
2:vm_compute;discriminate.
exact(YlEE _ _ reserve _ Env).
Qed.
Hypothesis Rows:YhX root start(over QdZB.cached).
Hypothesis Ready:forall u,reached root start(Yh guestFn_decode_account_from_leaf)u ->mapped u ->QdZj.YlGU u.
Definition shade:=readers 10446082076238 10446082076252 11701944753454.
Lemma readers_ready:YlED root start reserve shade.
Proof.
apply YlGk.
- intros s v t k R M E W.
refine(QdZj.YlGi root start Rows Ready(strlit "ws_get_account_optional")guestFn_ws_get_account_optional QdZj.YlGY reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdZj.YlGi root start Rows Ready(strlit "ws_storage_root_of")guestFn_ws_storage_root_of QdZj.YlGa reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdZj.YlGi root start Rows Ready(strlit "cache_get_root")guestFn_cache_get_root QdZj.YlGc reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;right;left;reflexivity.
+vm_compute;discriminate.
Qed.
End Readers.
End QdZk.
Module QdZl.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QhP Qmv Qs1 QdIj.
Import IRBackCapDecoderItems QO8 Qxa Qab Qmg QdIm.
Import QdYN QdYO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTl.
Import Qad QaP Q78 Qzz QqW QbTJ QAn QdYP.
  Definition YlGl(m:Yxn) (kinds:word 64->trie_block_kind) (live:word 64->Prop):Prop:=forall x,live x ->kinds x=extension_block ->theWord(m(x+n2w 48)%w)=n2w 0 \/live(theWord(m(x+n2w 48)%w)) /\theWord(m(theWord(m(x+n2w 48)%w)))<>n2w 2.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(Q78.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(Q78.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(Ylb kinds live)(memory s).
Hypothesis Key:YyO s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+YcY(kinds x)<=w2n Yy.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+YcY(kinds a)<=w2n b \/w2n b+YcY(kinds b)<=w2n a.
Hypothesis Edge:YlGl(memory s)kinds live.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YXN YAz).
Lemma graph_step pos node f r t k:w2n pos<=L ->YfI live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YE loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\YfI live node' /\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YE loop(set_clock f' (placed s pos' node'))=Some h/\h+4<=k/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YO6+4+h/\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YE loop)with 4 in*.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YE loop)with 4 in W.
destruct(eval st YXN)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YAz,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaB YE YAz(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(Q78.placed_env F s pos node nibs n E).
destruct(YlCl F _ _ W0 pos node nibs n res j M' (YEl F s)E' Le B nt J)as[Cap Next].
rewrite<-YaR,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIS YaIF YAz eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Ykp]in W;destruct(YaB YE loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIM YPe YAz eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,Q78.placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YPe(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yan YXN u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaR in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YSn)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIQ;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YSn(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold Q78.placed;rewrite<-YaIO;apply YaIP;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIJ x(dec_clock st)u N0 P0 B).
unfold st,Q78.placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:YfI live node').
{ assert(Cu:YgFN(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,Q78.placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split; [exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgFZ(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x&y&Nx&Lx&_).
unfold Ya in Nx;change(strlit "node")with YSn in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|split;[lia|]]]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Local Abbreviation C:=(YO6+4).
Definition flag(x:word 64):N:=if bool_decide(theWord(memory s x)=n2w 2/\x<>n2w 0)then 0 else C.
Lemma YlGm x:flag x<=C.
Proof. unfold flag;destruct(bool_decide _);[apply N.le_0_l|apply N.le_refl]. Qed.
Lemma YlGn node node':YfI live node ->ordinaryDomain node ->three_cells W0 node node' ->flag node=0/\flag node'=C.
Proof.
intros Lv D(_&_&_&Tag&_&Next);destruct Lv as[->|Lv];[exfalso;exact(YlCx D)|].
destruct(Graph node Lv)as(Tg&_);unfold Ygw,Q78.W0 in Tag,Next;cbn[wm]in Tag,Next.
change(theWord(memory s node)=n2w 2)in Tag;change(theWord(memory s(node+n2w 48)%w)=node')in Next.
assert(K:kinds node=extension_block).
{ assert(Same:YmN(kinds node)=n2w 2)by(rewrite<-Tg;exact Tag);destruct(kinds node);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)]. }
pose proof(Edge node Lv K)as Rule;rewrite Next in Rule;unfold flag;split.
- destruct(bool_decide _)eqn:B;[reflexivity|exfalso].
assert(Q:theWord(memory s node)=n2w 2/\node<>n2w 0)by(split;[exact Tag|intros ->;exact(YlCx D)]).
apply(proj2(bool_decide_spec _))in Q;rewrite Q in B;discriminate B.
- destruct(bool_decide _)eqn:B;[exfalso|reflexivity];apply bool_decide_spec in B as(T&Z);destruct Rule as[R|(_&R)];[exact(Z R)|exact(R T)].
Qed.
Definition graph_total:N:=8+P+(1000+C)*L+C.
Definition onward(x:word 64*word 64):N:=(1000+C)*w2n(snd x)+flag(fst x).
Theorem graph_loop_work pos node f r t k:w2n pos<=L ->YfI live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YE loop(set_clock f(placed s pos node))=Some k ->k<=graph_total.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YE loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L/\YfI live(fst x)) (fun _=>False)graph_total 0 onward)with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&_&St&Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed Edge;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold ProofBatch0163.QdYO.YlCm in*;cbn[fst snd]in*.
pose proof(YlGm nd)as Fn.
destruct(graph_step ps nd g o v h Fits Lv Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lv' &Lt&Run' &W' &More&Pay)].
{ left;unfold onward,graph_total;cbn[fst snd].
assert((1000+C)*w2n ps<=(1000+C)*L)by(apply N.mul_le_mono_l;exact Fits);lia. }
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
left;unfold onward;cbn[fst snd];destruct Pay as[Pay|(-> &Pay&T)].
+assert(Q:w2n ps+1<=w2n pos')by lia.
assert((1000+C)*(w2n pos')=(1000+C)*(w2n ps)+(1000+C)*(w2n pos'-w2n ps))by(rewrite<-N.mul_add_distr_l;f_equal;lia).
assert(C<=C*(w2n pos'-w2n ps))by(rewrite<-(N.mul_1_r C)at 1;apply N.mul_le_mono_l;lia).
rewrite(N.mul_add_distr_r 1000 C(w2n pos'-w2n ps))in*;lia.
+destruct(YlGn nd node' Lv D0 T)as(F0&F1);rewrite F0,F1;lia.
- destruct path as[|x path];[cbn[List.length]in Cost;lia|exfalso;exact(St x(or_introl eq_refl))].
Qed.
End Loop.
Definition graph_price(L:N):N:=20+(8+walk_round L+(1000+(YO6+4))*L+(YO6+4)).
Theorem graph_walk_work(s:state 64 F)nb n L kinds live root:YlCw(memory s)kinds live ->YlGl(memory s)kinds live ->YfI live root ->Ya s(strlit "node")root ->YyO s nb(w2n n) ->mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->Qb4.Ybr s(Yh guestFn_trie_walk) (graph_price L).
Proof.
intros(Graph&Below&Apart)Edge Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YPe One(panLang.Const(n2w 0)) (Seq(While YXN YAz) (panLang.Return YaIV)))in E,W.
set(total:=8+walk_round(w2n n)+(1000+(YO6+4))*w2n n+(YO6+4)).
assert(Mono:total<=8+walk_round L+(1000+(YO6+4))*L+(YO6+4)).
{ unfold total;clear -Le.
assert(A:walk_round(w2n n)<=walk_round L)by(unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le).
assert(B:(1000+(YO6+4))*w2n n<=(1000+(YO6+4))*L)by(apply N.mul_le_mono_l;exact Le).
revert A B;generalize(walk_round(w2n n)) (walk_round L) ((1000+(YO6+4))*w2n n) ((1000+(YO6+4))*L)YO6;intros;lia. }
enough(H:k<=2+(1+total+5)).
{ unfold graph_price;revert Mono;generalize(8+walk_round L+(1000+(YO6+4))*L+(YO6+4));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIV))).
eapply Ypt;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIW;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YPe(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Ydr x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(Ydr x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YSn=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold Q78.placed;rewrite<-YaIO;apply YaIP;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(graph_loop_work st nb n kinds live M Env Fx Graph Key Edge(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition graph_64:N:=Eval vm_compute in graph_price 64.
Print graph_64.
End QdZl.
Module QdZm.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Qad QaP Q78 Qzz QqW QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qcr QcY Qbb.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qan Qaa QaSk QOB QdZl.
Open Scope N_scope.
  Definition slab_forest {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaG=Some(ValWord nib) /\ Yb6 s Yc1 Yc0 YG/\ memory s(ws+n2w 24)%w=Word child/\holds(Ylb kinds live)(memory s) /\ ((YfI live child/\YlGl(memory s)kinds live) /\(forall n,live n ->w2n ws+40<=w2n n/\w2n n+YcY(kinds n)<=w2n top) /\ (forall a b,live a ->live b ->a<>b ->w2n a+YcY(kinds a)<=w2n b \/w2n b+YcY(kinds b)<=w2n a) /\ w2n ws+40<=w2n top/\w2n top<=w2n Yy/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws).
Lemma slab_move {F}(s t:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live -> (forall key,List.In key YlW ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->slab_forest t ws top child nib kinds live.
Proof.
intros(W&N& (K1&K2&K) &C&G&R)Gl Me.
pose proof R as((Lc&Edge) &Fit&_&Room&_);pose proof(w2n_lt top)as T.
assert(In:forall n(a:word 64),live n ->w2n n<=w2n a ->w2n a+8<=w2n n+YcY(kinds n) ->memory t a=memory s a).
{ intros n a Lv A B;destruct(Fit n Lv)as(F1&F2);apply Me;lia. }
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yo by lia;lia|rewrite Yo by lia;lia]|split;[|split;[split;[exact Lc|]|exact(proj2 R)]]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(Lo&Hi);destruct(YlD9 kinds live top a n Lv Hi At)as(X&Y);apply Me;lia.
intros x Lx Kx;pose proof(proj2(Fit x Lx))as Fx;rewrite Kx in Fx;cbn[YcY]in Fx.
assert(Ex:memory t(x+n2w 48)%w=memory s(x+n2w 48)%w).
{ apply(In x _ Lx);rewrite Yo by lia;[lia|rewrite Kx;cbn[YcY];lia]. }
rewrite Ex;destruct(Edge x Lx Kx)as[Z|(Lv&Tag)];[left;exact Z|right;split;[exact Lv|]].
set(c:=theWord(memory s(x+n2w 48)%w))in*;pose proof(YkK(kinds c))as Mc.
rewrite(In c c Lv ltac:(lia)ltac:(lia));exact Tag.
Qed.
Lemma slab_graph {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlCw(memory s)kinds live.
Proof.
intros(_&_&_&_&G&_&Fit&Apart&_&Lim&_);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
Lemma YlGo {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlGl(memory s)kinds live.
Proof. intros(_&_&_&_&_& (_&E) &_);exact E. Qed.
End QdZm.
Module QdZn.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QdX Qfb Qik Qga Qoe Qlx QhP Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QhP QaY QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QKD QdIm.
Import Qaj Qam Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qae QcY QaKM Qbb QXo.
Import Qad QbIV QCS QXo QaY Qbb QaKM QAn Q78 QdYP QdYQ QOB QdZl QdZm Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Local Abbreviation kept:=(@QaY.discard).
Lemma work_most(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma flat_return(s:state 64 F)e:work s(panLang.Return e) (YE(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite YaR in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl. Qed.
Lemma look_known:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookb,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma nibs_known:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma steps_known:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  Lemma entered(s:state 64 F)f args body ls rt ps b sh vs:panSem.code s=Yi ->FLOOKUP Yi f=Some(ps,(b,sh)) ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->body=b/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof.
intros C D Ev(vs0&Args&L&_);rewrite Ev in Args;injection Args as<-;rewrite C in L;unfold lookup_code in L;rewrite D in L.
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma loaded_field(u:state 64 F)ws v:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) ->eval u(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]))=Some v ->v=panSem.Val(memory u(ws+n2w 24)%w).
Proof.
intros W E.
assert(A:eval u(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)])=Some(ValWord(ws+n2w 24)%w)).
{ exact(YdJ u(strlit "ws")ws 24 W). }
cbn[eval]in E;cbn[eval]in A;rewrite A in E;cbn in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition look_price:N:=Eval vm_compute in YlCt+graph_64+100.
Theorem look_forest_work(e:state 64 F)ws top child nib kinds live key:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb look_price.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lim&Fr&Nw).
pose proof(w2n_lt ws)as Tw.
refine(work_most e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(YlD7(strlit "key_to_nibbles")_ e _ body ls rt YlCt(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaG)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as<-;cbn[YlCu].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaG);rewrite N0;reflexivity. }
destruct(Qi7.call_none _ _ _ _ Eu)as(b&ls&rt&v&z&En&Run&Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)nibs_known Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YaGO e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz&Mz).
pose proof(YcDx e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:YyO u nib 64).
{ rewrite Back;exact Pz. }
pose proof(slab_move e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaG);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)steps_known Args2 En2)as(-> & ->).
match goal with|- Qb4.Ybr ?x _ _=>set(e2:=x)end.
exact(graph_walk_work F e2 nib(n2w 64)64 kinds live child(slab_graph u ws top child nib kinds live Fu) (YlGo u ws top child nib kinds live Fu) (proj1 Lc)eq_refl Pu Mu eq_refl eq_refl ltac:(vm_compute;discriminate)).
- vm_compute;discriminate.
Qed.
Lemma alloc_known:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Definition leaf_price:N:=Eval vm_compute in look_price+hash_steps+1000.
Lemma globals_step(s z:state 64 F):Yx z=Yx s ->memory z=memory s/\globals z=globals s.
Proof. intro E;split;[exact(f_equal fst E)|exact(f_equal snd E)]. Qed.
Theorem leaf_forest_work(e:state 64 F)ws top child nib kinds live hp addr:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "addr")addr ->Yn e hp ->w2n top<=w2n hp ->w2n hp<=w2n Yy ->work e leafb leaf_price.
Proof.
intros M Fo Ad Hp Top Lim.
pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lt&Fr&Nw).
refine(work_most e _ _ _(flat_bind e _ _ _ _ _ _ _ _ _)_).
{ intros body ls rt En;exact(YlD8(strlit "heap_mark")e _ body ls rt 100(Yhx0 F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_&Mg);destruct(globals_step e z Mg)as(Mz&Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YI _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YlD8(strlit "alloc")s1 _ b1 l1 r1 100(YQi F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)alloc_known eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdX e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p&Hp1&Grow&Q1& -> &Mz1&Gz1).
assert(p=hp)as ->.
{ change(FLOOKUP(globals s1)(strlit "heap_ptr")=Some(ValWord p))in Hp1;rewrite G1 in Hp1;unfold Yn in Hp;rewrite Hp in Hp1;now injection Hp1. }
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
set(s2:=set_var _(ValWord hp) (set_locals(locals s1)z1)).
assert(M2:mapped s2)by exact(YI _ _ _ _ Run1 M1).
assert(E2:memory s2=memory e)by(transitivity(memory z1);[reflexivity|rewrite Mz1;exact E1]).
assert(G2:forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals s2)key=FLOOKUP(globals e)key).
{ intros key Ne;change(globals s2)with(globals z1);rewrite Gz1,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;apply Ne;congruence|].
change(FLOOKUP(globals s1)key=FLOOKUP(globals e)key);now rewrite G1. }
assert(F2:slab_forest s2 ws top child nib kinds live).
{ refine(slab_move e s2 ws top child nib kinds live Fo _(fun a _ _=>f_equal(fun m=>m a)E2)).
intros key I;apply G2;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(A2:FLOOKUP(locals s2)(strlit "addr")=Some(ValWord addr)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "addr")=Some(ValWord addr)).
rewrite !FLOOKUP_UPDATE;repeat destruct(decide _)as[Bad|_];try discriminate Bad;exact Ad. }
assert(H2:FLOOKUP(locals s2)(strlit "h")=Some(ValWord hp)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "h")=Some(ValWord hp)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction]. }
refine(flat_seq s2 _ _ _ _(flat_call s2 _ _ _ _(or_intror eq_refl)_)_).
{ intros b3 l3 r3 En3.
refine(YlD7(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as<-;unfold priced;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ YlD6)). }
intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M2).
pose proof(YfOZ s2 u _ _(proj1 M2)Eu)as Gu.
destruct(Qi7.call_none _ _ _ _ Eu)as(_&_&_&_&zu&_&_&Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2&_& (Ks&Kp&Als&Alp&Sp1&Sp2) &_).
assert(Fu:slab_forest u ws top child nib kinds live).
{ refine(slab_move s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(YbnI s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);pose proof(w2n_lt Yy);lia. }
pose proof Fu as(Wu&_&_&Cu&_).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4&Av&_);cbn[extra.OPT_MMAP]in Av|- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(loaded_field u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)look_known Args4 En4)as(-> & ->).
match goal with|- Qb4.Ybr ?x _ _=>set(e4:=x)end.
refine(look_forest_work e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YI _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YlD8(strlit "heap_release")s5 _ b5 l5 r5 100(Yhx1 F)M5 En5). }
intros u5 _;apply flat_return. }
vm_compute;discriminate.
Qed.
End Leaf.
Print look_price. Print leaf_price.
End QdZn.
Module QdZo.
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
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QzV QaR Qb4 QbZ.
Import QJ QdZA QdZ9 Qx0.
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
Import Qb4 QaR Qe7 Qaz QbZ Qap QT QN QQ QdX Qs1.
Import QdJG Qs1 QdIj QdZa QdZA QdZB QdZj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition YlGp:pair_price:=(Some QdZn.leaf_price,QdZn.leaf_price).
Definition YlGq:=[(strlit "ws_account_leaf",YlGp);(strlit "decode_account_from_leaf",YlGV)].
Definition YlGr:pair_price:=Eval vm_compute in YlGW YlGq guestFn_ws_get_account_optional.
Definition YlGs:=(strlit "ws_get_account_optional",YlGr)::YlGq.
Definition YlGt:pair_price:=Eval vm_compute in YlGW YlGs guestFn_ws_storage_root_of.
Definition YlGu:=(strlit "ws_storage_root_of",YlGt)::YlGs.
Definition YlGv:pair_price:=Eval vm_compute in YlGW YlGu guestFn_cache_get_root.
Definition YlGw:=(strlit "cache_get_root",YlGv)::YlGu.
Print YlGr.
Print YlGt.
Print YlGv.
  Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Rows:YhX root start(over cached).
Hypothesis Ready:forall u,reached root start leaf_body u ->mapped u ->YlGU u.
Hypothesis Looks:forall u,reached root start(Yh guestFn_ws_account_leaf)u ->mapped u ->Qb4.Ybr u(Yh guestFn_ws_account_leaf)QdZn.leaf_price.
Theorem YlGx:pair_env(reached root start)(two_of YlGw).
Proof.
assert(E0:pair_env(reached root start)(two_of[])).
{ intros f args p sh v D Q;cbn in Q;destruct(over cached f)as[n|]eqn:L;[|discriminate Q];injection Q as<-;exact(YlFQ root start p n(Rows _ _ _ _ _ D L)). }
assert(D1:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
assert(E1:pair_env(reached root start)(two_of YlGq)).
{ refine(YlGe _ _ _ _ _ _ _(YlGe _ _ _ _ _ _ _ E0 account_decl(leaf_paid _ Ready))D1 _).
exact(YlFQ root start(Yh guestFn_ws_account_leaf)QdZn.leaf_price(fun s r t k At M=>Looks s At M r t k)). }
assert(E2:pair_env(reached root start)(two_of YlGs))by(refine(YlGf _ _ _ guestFn_ws_get_account_optional _(YlFP root start)E1 _ _);vm_compute;reflexivity).
assert(E3:pair_env(reached root start)(two_of YlGu))by(refine(YlGf _ _ _ guestFn_ws_storage_root_of _(YlFP root start)E2 _ _);vm_compute;reflexivity).
refine(YlGf _ _ _ guestFn_cache_get_root _(YlFP root start)E3 _ _);vm_compute;reflexivity.
Qed.
  Theorem YlGy name d v extra:List.In(name,d,v)[(strlit "ws_get_account_optional",guestFn_ws_get_account_optional,YlGr);(strlit "ws_storage_root_of",guestFn_ws_storage_root_of,YlGt);(strlit "cache_get_root",guestFn_cache_get_root,YlGv)] ->snd v<=normal v+extra ->forall s r t k,reached root start(Yh d)s ->mapped s ->evaluate(Yh d,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh d)s=Some k ->k<=normal v+failing r extra.
Proof.
intros In Le.
assert(B:pair_budget(reached root start)(Yh d)v).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]].
- refine(YlGx(strlit "ws_get_account_optional")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlGx(strlit "ws_storage_root_of")_ _ One _ _ _);vm_compute;reflexivity.
- refine(YlGx(strlit "cache_get_root")_ _ One _ _ _);vm_compute;reflexivity. }
assert(S:v=(Some(normal v),snd v) /\calm(Yh d)=true/\surely(Yh d)=true).
{ destruct In as[[= <- <- <-]|[[= <- <- <-]|[[= <- <- <-]|[]]]];vm_compute;repeat split. }
destruct S as(S&C1&C2);rewrite S in B;exact(YlGh root start _ _ _ extra B Le C1 C2).
Qed.
End Readers.
End QdZo.
Module QdZp.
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
Import QT Qb4 QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo Qb4 QJ Qe7 Qhz QaR Qpu QdYI QdYt QdZZ Qx0.
Import QdZk QdZo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
  Section Readers.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Hypothesis Env:YhX root start(over sharper).
Hypothesis Rows:YhX root start(over QdZB.cached).
Hypothesis Ready:forall u,reached root start(Yh guestFn_decode_account_from_leaf)u ->mapped u ->QdZj.YlGU u.
Hypothesis Looks:forall u,reached root start(Yh guestFn_ws_account_leaf)u ->mapped u ->Qb4.Ybr u(Yh guestFn_ws_account_leaf)QdZn.leaf_price.
Definition YlGz:=readers 331898 331912 1255863009114.
Lemma YlH0:YlED root start reserve YlGz.
Proof.
apply(YlGk root start Env).
- intros s v t k R M E W.
refine(QdZo.YlGy root start Rows Ready Looks(strlit "ws_get_account_optional")guestFn_ws_get_account_optional QdZo.YlGr reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdZo.YlGy root start Rows Ready Looks(strlit "ws_storage_root_of")guestFn_ws_storage_root_of QdZo.YlGt reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;left;reflexivity.
+vm_compute;discriminate.
- intros s v t k R M E W.
refine(QdZo.YlGy root start Rows Ready Looks(strlit "cache_get_root")guestFn_cache_get_root QdZo.YlGv reserve _ _ s(Some(panSem.Return v))t k R M E ltac:(discriminate)W).
+right;right;left;reflexivity.
+vm_compute;discriminate.
Qed.
End Readers.
End QdZp.
Module QdZq.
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
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import QG QaA Qak QQ QY Qdm QaX Qac Qah QaT QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qab Qcc Qau Qfw QaE Qa8 QbL QpL Qfv QfG Qao.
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
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas Qcc QaE Qau Qbs Qai QN QT QJ QU QG QQ QY QaX Qac Qah QaT Qab QbL QpL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qc4 QpL QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau QU Qbs QhS QcYL QcYM QT Qah QQ QaH Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln Qk7 QdG.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qcc Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QaE.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import Qs3 QjT QgV Qg6.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QdW Qb8 QaH QT QU QaA Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI.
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
Import Qai Qoz QTO Qhl Qhx Qj7 Qdm QBa Qah Qfv QTP Qgb QbL QpL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT Qko Qdu QpN QRU Qzt QaE Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab QaA Qak QU.
Import Qao FrameIterationWork.
Import QY Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import Q8m.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qc4 Qfw QKF QEU QdB QDH QLw QaM Qdm QeV Qhf QiM Qiq QbY QiI Qb8 QeB Qid Qjg Qjj Qi9 Qgd QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QaE QCO.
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
Import Q7S QbRZ Qac Qah QU.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW QaA Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG QcZH Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QaA QpO QgU QaE QT.
Import QU Qas QG QN QaH QJ.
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
Import Qs3 QgV QsT Qg6 QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q8f.
Import QcHv Qk7 Qiz.
Import Qcpi QsN.
Import QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah.
Import QYL QZl.
Import QZB.
Import QZP QZ5 QUG Qvs Qak Qac QeV QeB QdB Qab Qdm QdG QaP QT QU Qcc QQ QJ QN QaA QEL Qau Qit QaE Qas QG QY Qai QaT Qum Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH.
Import QrT Q9k Qic QSO QeW QdW Qc4 QbY Qrg Qmf QTs QwX QXe QPX Qcq4 Qtu.
Import QQG Qcq9 QaE QG QJ QN QT QU QQ Qac QY Qah Qai Qak QdG QbY Qrg Qmf Qc4 Qcc Qvs QCt QeV QwX Qiz Qcq5 Qcq6.
Import QCt Qvs Q0S Qcq2 QaX QeV QdW QdG Qc4 QaYi Qmf.
Import QaYk.
Import Qc3Q.
Import Qc3S QaZQ Qid QaY3 Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3E Qc3G Qc3U Qc3T QQG.
Import Qa8.
Import QcF QaP QU Qdm QaA Qah QEL QUG QY Qak Qc7 QkC Qao5 Qs3 QdB Qq7 QJ Qab QQ QG QN QT Qac QeB QaT QcvB QcvD QctM Qcc Qau QdDs QqP QaE Qcq4 QPX Qcq3 QcO QdDy Qcv5 QdDc QdDd QdDe.
Import Qiz Qcq7 QwX Qcq5 Qb8 QeW Qfy ProtectedGlobal.
Import Qc3b Qc3O.
Import SiteTracker QrT QXe Qrg.
Import QzX Qtu Qic QTs Qk7 QdDt QdDY QdDz Qai QaM Qg6 QdDr QdDv QdDw QdE0 QdE1 QdE9 QdEO QdEk QdFg.
Import QdFk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yaf:=(Yh guestFn_process_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation rootbody:=(Yh guestFn_compute_state_root).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example list_after_requests:let f:=strlit "build_block_access_list_rlp" in QdDY.mentions f YvV||QdDY.mentions f Yu7=true/\QdDY.mentions f YjV=false/\QdDY.mentions f YCq=false/\QdDY.mentions f YgI=false/\ QdDY.mentions f Qc4.fresh_tx_call=false/\QdDY.mentions f YrC=false/\QdDY.mentions f Yet=false/\QdDY.mentions f YHO=false/\ QdDY.mentions f YiM=false/\QdDY.mentions f YvV=false.
Proof. repeat split;vm_compute;reflexivity. Qed.
  Theorem YlH1 input ctxt s0 k high b caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=QG.entry_call in YB root start high ->YA root start high ->YbR start high ->Yfx start(high+1) ->transaction_low_words start(high+1) ->reached root start YaO b ->lreach YaO b list_site caller ->high+1<=clock caller ->exists bo arr pl rows n bs cell log,beacon_entered b(high+1) /\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\Ya b(strlit "pl")pl/\w2n cell+8<=w2n bs/\ YbT caller bo arr pl rows n bs cell/\FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\w2n log+YP<=w2n bo/\ low_kept start cell b caller/\Yjf start caller/\YnA start caller bo arr pl rows n bs cell.
Proof.
intros D start root U0 P0 Seeds Txs TxLow Rb L Tc;pose proof YkBB as Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YB root start(high+1)).
{ intros p st f args0 bd ls sh Full R Call Entry Time A0;exact(U0 p st f args0 bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YA root start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as BeaconLow.
pose proof(Yk4I input ctxt s0 k high D U0 P0 Seeds)as Inputs.
destruct list_after_requests as(N0&N1&N2&N3&N4&N5&N6&N7&N8&N9).
destruct(request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b list_site caller _[]Rb L Here Tc N0 N1 N2 N3 N4 N5 N6 N7 N8)as(Entered&w&bo&arr&pl&rows&n&bs&cell& (Plb&Places&_) &Rw& (Cw&LowW) &Lw).
pose proof Places as(_&_&_&_&_&_&CellBs&_&KeyLo&BlockLow).
change request_site with(Seq YvV Yu7)in Lw,Rw.
destruct(YD3 _ _ _ _ _ _ _ Lw Here N9)as(y&Req&Ly).
assert(Rroot:reached YaO b YvV w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Rb Rroot)as Rq.
pose proof(path_mapped _ _ _ _ M Rq)as Mw.
destruct(YbM _ _ _ _ _ Req Logic.I)as(vs1&pc1&ls1&rt1&rv1&mid&Vals1&Look1&Body1&_&Ey).
assert(Fr:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yha,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mw)Fr Look1)as ->.
assert(Entry1:QJ.entry_call w(strlit "process_general_purpose_requests")[]Yha ls1 rt1)by(exists vs1;exact(conj Vals1(conj Look1(YkA _ _ _ _ Req)))).
pose proof(YbD _ _ _ _ _ _ _ _ _ Rroot(conj eq_refl eq_refl)Entry1)as Act1.
pose proof(Qtu.count_frame start bo arr pl rows n bs cell BlockLow KeyLo w(set_locals ls1(dec_clock w))Mw eq_refl Cw)as(Se&Ze).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_&_&_&LogBo&_) &_).
pose proof(list_site_state y caller list_site[]Ly Here)as ->.
assert(Tm:high+1<=clock mid)by(rewrite Ey in Tc;exact Tc).
pose proof Places as(b1&Rb1&_&Ws0&Bsb&_).
pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
destruct(witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws0 Bsb Entered)as(Room&Top).
destruct(Yk4W input ctxt s0 k high b _ mid rv1 bo arr pl rows n bs cell log(w2n cell+24)D U0 P0 Seeds Inputs Places Rb Act1 Body1 Tm ltac:(lia)Top Ze Se Log)as(Sm&Keep).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Act1))as Me.
pose proof(YI _ _ _ _ Body1 Me)as Mm.
pose proof(Yj9J start mid y bo arr pl rows n bs cell KeyLo Mm ltac:(rewrite Ey;reflexivity)Sm)as Sy.
assert(LowM:low_kept start cell b mid).
{ refine(low_kept_trans start b _ mid cell LowW _);intros a Spot Le;exact(Keep a(proj1 Spot)ltac:(lia)). }
assert(Journal:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(journal_run Yha _ mid _(proj1 Me)ltac:(vm_compute;reflexivity)Body1);exact Log. }
assert(Whole:Yjf start mid).
{ destruct(ProofBatch0152.QdDz.YfBu Yha ltac:(right;right;now left))as(_&_&_&C4&C5).
pose proof Sm as((CatM&_&LinkM&_) &_).
refine(Yk4b input ctxt s0 k b high _ mid Yha rv1 bo arr pl rows n bs cell cell D U P Rb Entered Act1 Body1 C4 C5 Ws0 LowM _ CatM LinkM).
exact(Yk4a input ctxt s0 k(high+1)YvV w _[]Yha ls1 rv1 mid D U P Rq(conj eq_refl eq_refl)ltac:(right;right;now left)(reached_trans _ _ _ _ _ _ Rb Act1)ltac:(right;right;now left)Body1 Tm). }
exists bo,arr,pl,rows,n,bs,cell,log;split;[exact Entered|split;[exact Ws0|split;[exact Bsb|split;[exact Plb|split;[exact CellBs|split;[|split;[|split;[exact LogBo|split]]]]]]]].
- exact(proj1(proj1 Sy)).
- rewrite Ey;exact Journal.
- rewrite Ey;exact LowM.
- rewrite Ey;split;[exact(Yui start mid(set_locals(locals w)mid)eq_refl Whole)|rewrite<-Ey;exact Sy].
Qed.
End QdZq.
Module QAW.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ Qch.
Import alist.
Import QiX.
Import Qrk Qkz Qnf.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list YbP.
Variable R:list YbP.
Fixpoint lwalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match(if lethal p then Some 0 else if special(Yka9::R)p then match p with|Seq a b=>if YKW a then plus(Some 1) (plus(Yyb T X l a) (option_map(fun n=>n-C) (lwalk fuel(stay a l)b)))else plus(Some 1) (plus(lwalk fuel l a) (if gone l a then Some 0 else lwalk fuel(behind a l)b)) |If e a b=>let g:=flat(range l e)in plus(Some(YE p)) (if snd g=?0 then lwalk fuel(refine e false l)b else if 1<=?fst g then lwalk fuel(refine e true l)a else match lwalk fuel(refine e true l)a,lwalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end) |Dec x _ e q=>plus(Some(YE p)) (lwalk fuel(setr x(range l e)l)q) |DecCall x sh f args q=>plus(Some(YE p)) (match Ybp R f(List.map(range l)args)with Some n=>plus(Some n) (lwalk fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (lwalk fuel(rdrop x l)q))else None end) |panLang.Call kind f args=>if negb(YkaA kind)then walk C T X P fuel l p else if Yg5 p then plus(Some(YE p)) (plus(Ybp R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>lwalk fuel[]h|_=>Some 0 end))else None|_=>Yyb T X l p end else Yyb T X l p)with Some n=>Some n|None=>Yyb T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YvU root start f args out.
Hypothesis Xs:YBe root start X.
Local Abbreviation Yby:=(Qnf.Yby C root start).
Hypothesis Ps:List.Forall(Ycf C root start)P.
Hypothesis Rs:List.Forall Yby R.
Lemma row_live f es n vs body ls sh(s:state 64 F)l:Ybp R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->YcD C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ybp]in Q;[discriminate Q|].
destruct(Ydr f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(Qfb.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_live l p n(s:state 64 F):Yyb T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YcD C s p n.
Proof. intros Q Re M H K;destruct(YNH T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(Ysv C s p n Fl M H B). Qed.
Theorem lwalk_ok fuel:forall p l n(s:state 64 F),lwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YcD C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[lwalk]in Q].
lazymatch type of Q with(match ?w with Some _=>_|None=>_ end)=_=>destruct w as[m0|]eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(leaf_live l p n s Q Re M H K)]end.
destruct(lethal p)eqn:Le.
{ injection Q as<-;destruct p;try discriminate Le;apply YkZe;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special(Yka9::R)p)eqn:Sp;[|exact(leaf_live l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_live l _ n s Q Re M H K).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YXV;intros v V Shp.
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YKW p1)eqn:Cp;apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
+destruct(lwalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YNH T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply YkZd;[exact M|exact H|exact Fl|exact B|intros u E;exact(YkVV s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkVb p1 l s u K E)).
+apply YjP;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkVc p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YkZc;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(lwalk fuel _ p1)as[a|];[|discriminate Q];destruct(lwalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(Yjx C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(lwalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(lwalk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
exact(Yjx C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(YkaA kind)eqn:Hk;cbn[negb]in Q;[|exact(YkZa C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
apply alive_call;[exact M| |exact Pure| |].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd ->;cbn[YkaA]in Hk;destruct(Ydr tag evm_tag);[assumption|discriminate Hk].
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,lwalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YcD C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ybp R _ _)as[a0|]eqn:Rt.
+apply YgJ in Q as(a&b& [= <-] &Qb& ->);apply Yxp;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply YgJ in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(lwalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply YDi;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YGk root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
*intros body ls rt v z En E Fr;unfold gap_of.
destruct(Ydr f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
  Definition next_live fuel(a:mlstring*list rng):list YbP:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match lwalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma next_live_ok fuel a:List.Forall Yby(next_live fuel a).
Proof.
unfold next_live;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(lwalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(lwalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_live C T X P fuel l R:list YbP:=List.fold_left(fun R a=>next_live C T X P R fuel a)l R.
Lemma fold_live_ok {F:Type} root(start:state 64 F)C T X P fuel l:(forall f args out,T f args=Some out ->YvU root start f args out) ->YBe root start X ->List.Forall(Ycf C root start)P ->forall R,List.Forall(Yby C root start)R ->List.Forall(Yby C root start) (fold_live C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as[|a l IH];intros R E;[exact E|unfold fold_live in*;cbn[List.fold_left];apply IH;exact(next_live_ok C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End QAW.
Module QmS.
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
Import QeF QcX Qas QT QU QQ Qn9 QQf Qj9 QJ QgT Qab QnN QaK QN QaT.
Import words alignment.
Import list.
Import QaR Qe7 QU Qaz QbZ Qap QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk QaK Qau Qkz Qnf QpS QaL Qae QSF Q9a QVU QW0 Qbl QbC QAW QnJ QiX Qfb.
Import SourceSemantics.
Import Qad QdL Qak QwA.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Read.
Context {F:Type}.
Variable C:N.
Hypothesis Rate:12<=C.
Variables(root:prog 64)(start:state 64 F).
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first key:word 64.
Definition marks(stage:option bool)(x:state 64 F):Prop:=Yam x bs pl rows n bo arr tx log builder msg fence first/\ match stage with Some b=>account_key_phase b x tx key \/Yfr x tx 8 20 key|None=>True end/\Ya x(strlit "addr")key.
Lemma marks_frame i(s t:state 64 F):marks i s ->Yj t=Yj s ->Ya t(strlit "addr")key ->marks i t.
Proof.
intros(R&K&_)E A;split;[exact(Ycs s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[|exact A].
destruct i as[b|];[|exact I].
destruct K as[K|K];[left;exact(Q9a.account_key_phase_frame b s t tx key E K)|right;exact(YoN s t tx 8 20 key E K)].
Qed.
  Definition YlH2(s:state 64 F)base off:Prop:=exists hp row,Yn s hp/\w2n hp<=w2n Yy/\Yao s base off(Yq row) /\Ybi s hp row.
Lemma YlH3(s:state 64 F):Yam s bs pl rows n bo arr tx log builder msg fence first ->YlH2 s tx 8/\YlH2 s bs 72.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
split.
- destruct(Ybq _ _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybq _ _ _ _ YaJ Block ltac:(apply List.in_or_app;right;now left))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Definition mark_at(nm:string)off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[YcQ1(strlit nm)off;Var Local(strlit "addr");panLang.Const(n2w 1)].
Lemma mark_alive nm base off(s:state 64 F):FLOOKUP(globals s)(strlit nm)=Some(ValWord base) ->YlH2 s base off ->Ya s(strlit "addr")key ->mapped s ->has_heap s ->YcD C s(mark_at nm off) (YE(mark_at nm off)+(Ynk+0)).
Proof.
intros G(hp&row&Ptr&Lim&Slot&Ready)A M H.
apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt(vs&Args&L&Z).
pose proof(Y4B s(strlit nm)base off _ G Slot)as Loaded.
cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args.
change(eval s(panLang.Const(n2w 1)))with(Some(ValWord(n2w 1:word 64)))in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(YkcP C en hp row(Word(n2w 1))Rate _ H _);[|reflexivity].
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(YyS s en hp row E Ready).
Qed.
Variables(T:mlstring ->list rng ->option(N*rng))(X:renv ->exp 64 ->prog 64 ->option N)(P R:list YbP).
Hypothesis Ts:forall f args out,T f args=Some out ->YvU root start f args out.
Hypothesis Xs:YBe root start X.
Hypothesis Ps:List.Forall(Ycf C root start)P.
Hypothesis Rs:List.Forall(Yby C root start)R.
Lemma walk_alive p j(s:state 64 F):lwalk C T X P R 200[]p=Some j ->reached root start p s ->mapped s ->has_heap s ->YcD C s p j.
Proof. intros Q Re M H;exact(lwalk_ok C T X P R root start Ts Xs Ps Rs 200%nat p[]j s Q Re M H(knows_none F s)). Qed.
Lemma YlH4 i(s:state 64 F):marks i s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx).
Proof. intros((hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts0&_) &_);exact(conj Bs Ts0). Qed.
  Definition Y2O(d:bool):word 64:=if d then tx else bs.
Definition Y4O(d:bool):=if d then "ts" else "bs".
Definition YrM(d:bool):list(exp 64):=[YcQ1(strlit(Y4O d))16;Var Local(strlit "addr")].
Lemma YlH5(d:bool) (s:state 64 F):Yam s bs pl rows n bo arr tx log builder msg fence first ->YlH2 s(Y2O d)16.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
destruct d;cbn[Y2O].
- destruct(Ybq _ _ _ _(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybq _ _ _ _(Build_record_table 16 20 24 128)Block ltac:(apply List.in_or_app;left;unfold block_rows;cbn[List.In];auto 8))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Local Abbreviation get_fee:=QdUj.get_60.
Lemma YlH6 i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(YrM d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->reached root start q en ->mapped en ->has_heap en ->YcD C en q b) ->YcD C s(DecCall(strlit "w")sh(strlit "htab_get")(YrM d)q)(YE(DecCall(strlit "w")sh(strlit "htab_get")(YrM d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply Yxp;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlH5 d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(Y4O d))=Some(ValWord(Y2O d)))by(destruct(YlH4 i s K);destruct d;assumption).
pose proof(Y4B s(strlit(Y4O d)) (Y2O d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold YrM in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(QdUj.YXh C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(YyS s en hp row E Ready).
- intros en Cr Me He Keep;refine(Q en _(reached_child _ _ _ _ _ _ At Cr)Me He).
assert(A:Ya en(strlit "addr")key)by(unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K))).
refine(marks_frame i s en K _ A).
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(Ywu st u v(proj1 M)E)end.
Qed.
Lemma skip_none e r(s u:state 64 F):evaluate(If e(panLang.Return r)panLang.Skip,s)=(None,u) ->u=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|congruence].
destruct(eval s r);[destruct(_<=?_)in E|];discriminate E.
Qed.
Definition after(b:bool):option bool:=if b then Some false else None.
Lemma YlH7 b(s u:state 64 F):marks(Some b)s ->mapped s ->evaluate(mark_at "ts" 8,s)=(None,u) ->marks(after b)u.
Proof.
intros(Rm&K&A)M E;change(mark_at "ts" 8)with(Yec 8 "addr")in E.
pose proof(YEQ s u key A E)as Au.
destruct K as[K|K].
- destruct(Q9a.account_mark_step b s u bs pl rows n bo arr tx log builder msg fence first key Rm K M A E)as(Ru&Next).
exact(conj Ru(conj(match b as b0 return(b0=true ->account_key_phase false u tx key) ->match after b0 with Some b1=>account_key_phase b1 u tx key \/Yfr u tx 8 20 key|None=>True end with true=>fun N0=>or_introl(N0 eq_refl)|false=>fun _=>I end Next)Au)).
- destruct(Yg7d s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Rm K A E)as(Ru&Ku).
exact(conj Ru(conj(match b as b0 return match after b0 with Some b1=>account_key_phase b1 u tx key \/Yfr u tx 8 20 key|None=>True end with true=>or_intror Ku|false=>I end)Au)).
Qed.
Definition mark_fee:N:=YE(mark_at "ts" 8)+(Ynk+0).
Lemma YlH8 i(s:state 64 F):marks i s ->mapped s ->has_heap s ->YcD C s(mark_at "ts" 8)mark_fee.
Proof. intros K M H;exact(mark_alive "ts" tx 8 s(proj2(YlH4 i s K))(proj1(YlH3 s(proj1 K)))(proj2(proj2 K))M H). Qed.
  Definition YlH9:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition record_body:prog 64:=Seq(mark_at "bs" 72)YlH9.
Definition record_call:prog 64:=panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")].
Variable zero_fee:N.
Hypothesis Zero:lwalk C T X P R 200[]YlH9=Some zero_fee.
Definition record_fee:N:=YE record_call+(1+(YE(mark_at "bs" 72)+(Ynk+0)+zero_fee)+0).
Lemma one_argument f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros D M A(vs&Args&L&_);cbn[OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite D in L;destruct body0 as[b0 sh0];destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma YlHA i(s:state 64 F):marks i s ->reached root start record_call s ->mapped s ->has_heap s ->YcD C s record_call record_fee.
Proof.
intros K At M H;apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt En.
destruct(one_argument(strlit "record_pre_state_read") (record_body,One)s body ls rt ltac:(vm_compute;reflexivity)M(proj2(proj2 K))En)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ En))as Rb;cbn[fst]in Eb;subst body.
set(en:=set_locals ls(dec_clock s))in*.
assert(Kn:marks i en)by exact(marks_frame i s en K eq_refl A).
apply YjP;[exact(mark_alive "bs" bs 72 en(proj1(YlH4 i en Kn))(proj2(YlH3 en(proj1 Kn)))A M H)|].
intros u E Hu;exact(walk_alive _ _ u Zero(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)Hu).
Qed.
  Definition YzA:prog 64:=match Yh guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition block_index:list(exp 64):=match Yh guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition YlHB:list(exp 64):=match Yh guestFn_get_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition pair_shape:shape:=Comb[One;One].
Definition Yhk:prog 64:=DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition YlHC:prog 64:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition pre_program:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index(Seq YzA(Seq record_call Yhk))).
Definition YlHD:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")YlHB(Seq YzA YlHC)).
Example read_shapes:pre_program=Yh guestFn_get_pre_state_account_optional/\YlHD=Yh guestFn_get_account_optional/\ block_index=YrM false/\YlHB=YrM true/\exists e r,YzA=If e(panLang.Return r)panLang.Skip.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|do 2 eexists;reflexivity]]]]. Qed.
Variables test_fee witness_fee back_fee:N.
Hypothesis Test:lwalk C T X P R 200[]YzA=Some test_fee.
Hypothesis Witness:lwalk C T X P R 200[]Yhk=Some witness_fee.
Hypothesis Back:lwalk C T X P R 200[] (panLang.Return(Var Local(strlit "a")))=Some back_fee.
Definition pre_fee:N:=1+(mark_fee+(YE(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index panLang.Skip)+(get_fee+(1+(test_fee+(1+(record_fee+witness_fee))))))).
Definition Yo4:N:=1+(mark_fee+(YE(DecCall(strlit "w")pair_shape(strlit "htab_get")YlHB panLang.Skip)+(get_fee+(1+(test_fee+(YE YlHC+(pre_fee+back_fee))))))).
Lemma YlHE i d q b(s:state 64 F):marks(Some i)s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrM d) (Seq YzA q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->reached root start q en ->mapped en ->has_heap en ->YcD C en q b) ->YcD C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrM d) (Seq YzA q))) (1+(mark_fee+(YE(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrM d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K At M H Q;apply YjP;[exact(YlH8 _ s K M H)|].
intros u E Hu;pose proof(YlH7 i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
refine(YlH6(after i)pair_shape d(Seq YzA q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Ae Me He;apply YjP;[exact(walk_alive _ _ en Test(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Theorem YlHF(s:state 64 F):marks(Some false)s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->YcD C s(Yh guestFn_get_pre_state_account_optional)pre_fee.
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K At M H;unfold pre_program in*;rewrite Rg in*.
refine(YlHE false false(Seq record_call Yhk)_ s K At M H _).
intros en Ke Ae Me He;apply YjP;[exact(YlHA None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros u E Hu;exact(walk_alive _ _ u Witness(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu).
Qed.
Theorem YlHG(s:state 64 F):marks(Some true)s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->YcD C s(Yh guestFn_get_account_optional)Yo4.
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K At M H;unfold YlHD in*;rewrite Rg in*.
refine(YlHE true true YlHC _ s K At M H _).
intros en Ke Ae Me He;apply Yxp;[exact Me| |].
- intros body ls rt Enter.
destruct(one_argument(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(YlHF _(marks_frame(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive _ _ z Back(reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
End QmS.
Module QhI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Quh QQ Qac Qab Qaj Qaf QJ QN Qdf Qae Qbs Qak Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagb QT QEd QU QbMX Q6Z QaE QaM QQ Qa9 Qac QdK Qaj Q4k Qaf Qaq QJ QbD QY QN Qdf Qay Qby Qak.
Import Qbl1 QbMV QajC Qbs Qae Qad QcF QfP.
Import alignment.
Import Qab QRG QcVJ QWi QLj Qc0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QjI Qbkz Qbl0 QAS Qbfg QTy Qyu QbZI QFl Qb3 QXr Qbl2 QEj QE4 Qas QT QEd QU Qan Qah Quh Qm2 QaE Qgo QQ QbM Qa9 QfP QtS Qn9 Qac Qai Qaf QJ QbX QlN QRZ QcVK QnN QY QN Qdf QG QlS QcIf Qay Qby Qae Qak QE7 QbMW Q2Q QIS QJk QdK QcF QV7 QFH QgO QGf QBp Q1B QFB Qh6 QGc Q9a Q4k QbMb QbD Qav QmS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition YlHH {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e.
Definition Ysq {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->YlHH e.
Definition read_mark(p:prog 64):bool:=Yle p optional.
Theorem YlHI {F} names allow root(s:state 64 F):forallb(Yth names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ysq b(set_locals ls(dec_clock x))) ->Ysq root s.
Proof.
intros Closed Ok C All e At.
destruct(YnS names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YN p getting args ->YcR move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->YY8 site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(Ydb1 en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YdbW en pre R M Init Same Read At)as Before.
destruct(YdbX en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0156.QBp.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0156.QBp.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(YftB u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTx u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0156.QBp.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0156.QBp.move_writer_decls))L)as ->.
exact(Commit _ y v(YbD _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeZ get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlHJ input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@YwO HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya6 start ws ->YrO log L item ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcG bs sender \/YhQ en bs tx msg fence first sender) -> (YcG bs recipient \/YhQ en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ysq move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycb en x bs tx msg fence first).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->YY8 site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yjh en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ycg en x y bs tx Snap(YY4 x y bs tx(f_equal fst Same)Domain Byte))].
apply(Y1m bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(YtW x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ycg en x y bs tx Snap(Y70 x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxh x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcG bs key \/YhQ z bs tx msg fence first key)).
{ destruct(YO7 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yoh en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yoh en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YWd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(Y7X input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(Yhrp input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YHj bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfn z bs key \/Yfr z tx 8 20 key/\Yfr z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yem z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QXr.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygr z bs tx key Ix Look).
- right;exact(Ygsd z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ycg en z y bs tx(Yd5 en x z bs tx eq_refl Snap) (Y1G input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiRV input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiUm input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(YnC en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcG bs key \/YhQ u bs tx msg fence first key)).
{ destruct(YLr en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yoh en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yoh en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Yos tx key \/YhQ u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(Ygxp u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUl bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ycg en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(Yftj en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yjh en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(_&Tables&Word).
pose proof(Yef caller e bs pl rows n bo arr tx log builder msg fence first ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)Tables)as Te.
assert(Oe:Ycb en e bs tx msg fence first).
{ intros X V;exact(Ya4 caller e _ _ _ _ _ ltac:(subst e;reflexivity)X(Word X V)). }
assert(Case:exists key,Ya e(strlit "addr")key/\ (YcG bs key \/YhQ e bs tx msg fence first key)).
{ destruct(Yftp en e sender recipient(proj1 M)At Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yoh en e _ _ _ _ _ _ Oe K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yoh en e _ _ _ _ _ _ Oe K)]. }
destruct Case as(key&A&Safe);pose proof Te as(Rm&Ix&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;split;[exact Rm|split;[|exact A]].
destruct Safe as[Sep|NewKey].
- assert(Look:Yem e bs tx key).
{ destruct Sep as[Small|Hi];[exact(QXr.transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Ygr e bs tx key Ix Look)).
- right;exact(proj1(Ygsd e bs tx msg fence first key NewKey Ix)).
Qed.
End Move.
End QhI.
Module Q9s.
Import lemmas.
Import asm.
Import HostMemory.
Import QdA QlN QD5.
Import SiteTracker Qab Qqd QpN Qdu Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ Qdw QgL QAS QHM Qb3 QEj Qf7 Qez Qas QZ QT Qag Qaw QcF Qao Qbj QaW QaG Qah Qa7 Qm2 QaE QwL Qcg Qbg QQ QbM Qa9 Qac Qai Qbm Qdh QdC Qyt Qaf QsE QJ QbX QFB QY QN Qat Qdf QG Qay Qby Qlf QjE Qau Qss QlS Qjr QG7 Qqf QGf QgO QBp QGc Qh6 QKO Qav QmS QhI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qav.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(Yth[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qav.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiQ en msg ->Ysq prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(YlHI[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(YhrT en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yda cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya6 start ws ->Step en ->late_run lower prologue en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (YcG bs sender \/YhQ en bs tx anchor fence first sender) -> (YcG bs recipient \/YhQ en bs tx anchor fence first recipient) ->Ysq prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Qdw.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFw input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlI;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(YlHI[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YJ _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QHM.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2n en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(YtW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcG block key \/YhQ en block tx anchor fence first key ->YcG block key \/YhQ m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yoh en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:Yda cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YuB cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YrO j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(YlHJ input ctxt s0 k ws item inner m lower buf address(Yq1 tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End Q9s.
Module Qth.
Import byte.
Import QFW Qaj QlN QD5 Qqd Qq5 QpN Qdu Qav QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qaa Qao Qbj QaG Qah QQ Qac QxL Qai QJ Qab QzS QY QN Qdf QG Qae Qba Qqf QFH QGf QKz QJM Qag Qcf QcF Qxj Qb3 QDr Qaf Qhh QzQ Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT Qar Qjr QbM.
Import QvP QKI QKO QgO Qh6 QBw Qav QmS QhI Q9s.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaF read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ysq b(set_locals ls(dec_clock x))) ->Ysq root s.
Proof.
intros C O All e At.
destruct(YjR read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready(entry:S):code entry=Yi -> (forall p,reached Yh3 entry prologue p ->Yj p=Yj entry ->Ysq prologue p) ->Ysq Yh3 entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]Yh3 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcf.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfj z prologue p ->open_facts z p m child ->Ysq prologue p) ->Ysq Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]Yfj z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yh3)by(rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiQ z m ->Ysq Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yfzh p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yl in*;rewrite Upper;[exact Flag|rewrite Yo by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yfj z ->late_run lower Yfj z ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Yct bs tx msg fence first z sender ->Yct bs tx msg fence first z recipient ->Ysq Yfj z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yef z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfc z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yda cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YIX cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YFH _ _ _ _ _ _ _(YgL z p _ _ _ _ _ sender Pass Sender)) (YFH _ _ _ _ _ _ _(YgL z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qth.
Module QuT.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qlf QjE Qau QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import SiteTracker Qpf Qs5 QzY QCT.
Import Qar QvP QKO QgO Qh6 QJI.
Import QtG QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QIV QD4 QIQ QKZ Qbj Qah QbM Qac QxL Qai QJ Qab QzS QY Qdf QG Qba.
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
Import Qao QQ Qaa QKI Qk5 Qkm QjN Quc QCA QzQ QJL Qqp QBw.
Import Quc QCA QzQ QJL Qqp QBw QTT Qyb QmS QhI Q9s Qth.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=QtG.child_msg_site.
Lemma read_start_one(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfj(YiP e) ->Ysq Yfj(YiP e)) ->Ysq child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yu8 _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yapb e K))in Run;injection Run as<-.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybl g Yfj z ->generic_open g z m ev rec ->Ysq Yfj z) ->Ysq Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybl g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbD _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YiP e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YiP e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YiP e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJ6;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDc g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLn;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymv g ->Ysq Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl g ->late_run lower Ybl g ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yda cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ysq Ybl g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgL g z _ _ _ _ _ sender Pass Sender)(YgL g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End QuT.
Module QvF.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qav Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QT QU QKZ Qao Qm2 QJ Qab QN QG QGf QJM QcF Qxj QjN Qkm.
Import SiteTracker Qpf QbM.
Import QKO QBw Qav QmS Q9s QKH QjI Qqf Qh6 Qth QhI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Lemma YlHK {F} bs pl rows n bo arr tx log builder msg fence first key(e:state 64 F):marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e ->YlHH e.
Proof. intro M;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact M. Qed.
Lemma YlHL(e:state 64 HostMemory.HostMemory):Yi3i e ->YlHH e.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&Rm&Ix&A&Look).
refine(YlHK bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj(or_introl _)A))).
exact(proj1(Ygr e bs tx key Ix Look)).
Qed.
Lemma YlHM {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->YlHH s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\YlHH(set_locals ls(dec_clock s)).
Proof.
intros C D(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K) (vs&Args&L&_).
pose proof(proj2(proj2 K))as A;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
apply(YlHK bs pl rows n bo arr tx log builder msg fence first key).
refine(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some true)s(set_locals _(dec_clock s))K _ _);reflexivity.
Qed.
Lemma YlHN {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->YlHH z ->Ysq body0 z) ->YlHH e ->Ysq(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(YlHM e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaU _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem YlHO {F}(e:state 64 F):code e=Yi ->YlHH e ->Ysq optional e.
Proof.
intros C R u At;rewrite(proj2(YoI(Yn3 optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlHP {F}(e:state 64 F):code e=Yi ->YlHH e ->Ysq(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(YlHN _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>YlHO z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlHQ {F}(e:state 64 F):code e=Yi ->YlHH e ->Ysq(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(YlHN _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>YlHO z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_ready {F}(e:state 64 F):code e=Yi ->YlHH e ->Ysq(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(YlHN _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>YlHP z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlHR {F}(e:state 64 F):code e=Yi ->YlHH e ->Ysq(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(YlHN _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_ready z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
End QvF.
Module QMI.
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
Import QjI QgL QaG Qgo QY5 QlN Q0L QnN Q0P Q1L.
Import QJo Qsr Qaf Q1j Q1i Q0O Qav QzK QUF QZn QYq Q0t QWC QIU Q1d Q2b QPb Qg7 Qaj QaT Q1I QSK QFa Qss QS9 QN5 QbW Qs5 Qa6 Qlf QjE Qau QI2 Qb3 Qb0 QT QU QaF Qfo QbE Qpx QbM Qbz Qac Qai Qeh Qab QY6 Qmq Q1Q Qfp QY QaK Qhv Qar Qas QVX Qaa Qao QQ Qaq QJ QyJ Qpf QN QG Qak Qad QDt QSS Q13 QX5 QUr QQt Q2e Q2d Q2c QyE.
Import QNi QvP Qbo QaM SiteTracker QKH QP4 Qth QhI QvF QY4 QYf QTM QdA QVy QKN QXr QlS QLK QFE QDc QyV QuQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlHS mark(p target:prog 64):prefix_target mark[]p=Some target ->forall(s:S)c x f args,lreach p s c x ->YN c f args -> (exists c',reached(before_mark mark p)s c' x/\YN c' f args/\ (c'=c \/exists k sh q,c=DecCall k sh f args q/\c'=DecCall k sh f args(before_mark mark q))) \/exists v,lreach target v c x.
Proof.
revert target;induction p;intros tg T st c x fn xs L Here;cbn[prefix_target]in T;cbn[before_mark];match type of T with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection T as<-;right;exists st;exact L];try discriminate T.
- destruct(YZJ _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
cbn[existsb]in T;inversion E;subst.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ytz _ _ _ _(l_dec _ _ _ _ _ _ Ev eq_refl)))R).
- destruct(_&&_)%bool in T;[|discriminate T].
destruct(YZJ _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
inversion E;subst.
+left;exists c;split;[|split;[exact Here|now left]].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ytz _ _ _ _(l_seql _ _ _))) (Yaa _ _ _ _ Later)).
+match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ytz _ _ _ _(l_seqr _ _ _ _ Ev)))R).
- destruct(YZJ _ _ _ _ L)as[(-> & ->)|(a&v&E&Later)].
+destruct Here as(<- & <-);left;eexists;split;[apply reached_root|split;[split;reflexivity|right;do 3 eexists;split;reflexivity]].
+cbn[existsb]in T;inversion E;subst.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ytz _ _ _ _ _))R).
eapply l_cont;eassumption||reflexivity.
Qed.
Definition YO3:list funname:=[strlit "get_account";strlit "is_account_alive";strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation small_call:=(Ylk YO3).
Local Abbreviation other_getter:=(fun q=>Ylk[strlit "get_account"]q&&negb(sender_site q)).
Example small_checked:prefix_target Yb5[](Yh(Yax 241))=Some YTU/\prefix_target Yb5[](Yh(Yax 242))=Some YTV/\ excludes_site small_call(fun _=>true)YTU=true/\excludes_site small_call(fun _=>true)YTV=true/\ excludes_site other_getter(fun _=>true)(Yh(Yax 241))=true/\excludes_site other_getter(fun _=>true)(Yh(Yax 242))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlHT(e:S)bs pl rows n bo arr tx log builder msg fence first key:Yam e bs pl rows n bo arr tx log builder msg fence first ->Yb2 e bs tx ->Yct bs tx msg fence first e key ->Ya e(strlit "addr")key ->YlHH e.
Proof.
intros Rm Ix[Sep|New]A;refine(YlHK bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj _ A))).
- assert(Look:Yem e bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Ygr e bs tx key Ix Look)).
- destruct New as(Al&_&Own).
right;exact(proj1(Ygsd e bs tx msg fence first key(conj Al Own)Ix)).
Qed.
Theorem YlHU {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->List.In f YO3 ->lreach(Yh(Yax op))h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ysq b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(Yklr input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yk3 h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Ypw s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
pose proof(Yaa _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct small_checked as(T1&T2&X1&X2&G1&G2).
assert(At:exists c',reached(YeI op)h c' x/\YN c' f args/\ (c'=c \/exists k0 sh q,c=DecCall k0 sh f args q/\c'=DecCall k0 sh f args(before_mark Yb5 q))).
{ assert(Tg:exists target,prefix_target Yb5[](Yh(Yax op))=Some target/\excludes_site small_call(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlHS _ _ _ T _ _ _ _ _ L Here)as[A|(v&Lv)];[exact A|exfalso].
pose proof(YZM small_call small_call _(YZN small_call small_call _ _ _ _ X Lv))as No.
rewrite(Yu8 YO3 _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs&Img).
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- assert(Yes:sender_site site=true).
{ assert(X:excludes_site other_getter(fun _=>true)(Yh(Yax op))=true)by(destruct Op as[->| ->];assumption).
pose proof(YZM other_getter other_getter _(YZN other_getter other_getter _ _ _ _ X L))as No;cbv beta in No.
rewrite(Yu8[strlit "get_account"]_ _ _ Here eq_refl)in No;apply Bool.negb_false_iff in No.
destruct Img as[->|(k0&sh&q& -> & ->)];exact No. }
destruct(Ykm2 input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Buf At Yes Hs)as(Ix&Keep&Reg).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(Yi5u op h x ev bs pl rows n bo arr tx log builder msg fence first site args b ls rt Op Mh Fr Ev At Yes Hs Enter Ix(YMb op s h x ev bs pl rows n bo arr tx log builder msg fence first Fr Eq RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first s x addr Reg Key)))as(key&Key&Arg).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlHP;[exact(proj1 Mx)|].
refine(YlHT en bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
destruct Key as[SeparateKey|New];[now left|right].
exact(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ eq_refl)New).
- assert(op=241)as ->.
{ destruct Op as[->| ->];[reflexivity|exfalso].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
destruct site;cbn[YN]in Hs;try contradiction;destruct Hs as[->_];discriminate No. }
assert(Mk:alive_call site=true)by(destruct site;cbn[YN]in Hs;try contradiction;destruct Hs as[->_];reflexivity).
destruct(Yi7Q input ctxt s0 k lower 241 h x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U P(or_introl eq_refl)Mh Fr Floor Order J Cbk Root At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7R _ paid_alive_path _ _ _(YJ _ _(proj1 Mh)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(Rm&_&Id).
pose proof(YYl 241 h ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mh Fr(proj1 J)site x args b ls rt At Hs Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlHQ;[exact(proj1 Mx)|].
exact(YlHT inner bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- assert(Sd:YlHH(set_locals ls(dec_clock x))).
{ apply YlHL;exact(Yi6x input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(code_ready(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlHH(set_locals ls(dec_clock x))).
{ apply YlHL;exact(Yi6x input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlHR(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QMI.
Module QE0.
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
Import QE5 Qb0 QFZ QFy Qnl Qba Qhv QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qbj Qfo QcVu QyJ Qs5 Qk5 QZO Quz Qkp QaM Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE Qbo QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM QgL Qyp QFa QI2 QU QcMT Qfs Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QnK QbW Qa4 Qao QaG QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QY QjB QT QvL Qsp QfJ.
Import QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QN QG QdS Qar.
Import QzU Qqh QcOF QzS Q2E Qay Qqf SiteTracker QcF QdMd QdMg QdMp Qlm Qh6.
Import QbK QdMa QdMx QdNH QdNI Qdf QUr Qlf QEE Qkm QjN QeL Qs6 QvP Qt3 QyE QNi QAY Qav QmS QhI Q9s Qth QuT QMI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlHV:=strlit "generic_call"::YO3.
Example read_paid_closed:forallb(YaF read_mark read_safe)(functions guestAst)=true/\ excludes_site read_mark(fun f=>in_list YlHV f||read_safe f)(Yh guestFn_op_call)=true/\ excludes_site read_mark(fun f=>in_list YlHV f||read_safe f)(Yh guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(Ylk[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Section TrackCache.
Context(cacheTag:Ygj).
Theorem YlHW {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yae s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YBS s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybl g ->(forall r t,evaluate(Ybl,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ysq Ybl g) ->Ysq(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YIJ cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlHV f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(YjR read_mark(in_list YlHV)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ exact(YlHU input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first c caller f args b ls rt D Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ Small L Here Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybl en)by exact(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb5(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaI;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeB s h1 ev rec MG1 Ex)Before After(Yee s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y0W s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YkmH input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yklp cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YkmI input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YUw h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Yct bs tx msg fence first pre addr ->Yct bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeB pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaI;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YuB cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QE0.
Module QC6.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import Qf2 QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QT Qcf QiS Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx.
Import QcF Qlm QcK QcL QeH QvD QwK QvM Qvm.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Quk Qt3 Qfo Qrt Qdf QyE QAY Qyb QQB QmS QhI QuT QE0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YlHX(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->Ysq(bodyof f)h).
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlHY op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->Ysq(Yh(Yax op))h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(YlHW(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnZ s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykln s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_ready(item,(0,address))ws kb(YnZ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaL _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma YlHZ op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->YlHX f k.
Proof.
intros Op B;unfold YlHX,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlHY op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlHa:YlHX(strlit "op_call")241.
Proof. apply(YlHZ 241);[now left|vm_compute;reflexivity]. Qed.
Theorem YlHb:YlHX(strlit "op_callcode")242.
Proof. apply(YlHZ 242);[now right|vm_compute;reflexivity]. Qed.
End QC6.
Module QOQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU QDd Qav Qao QzK Qgo QQ Qaq QJ QN QcLl Qbd5 Qac QY Qjy Qab Qaj QcL9 Qak Qp6 QCI QbFd Qbd4 Qad Qai QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QaK QKH QcLB QLK Qaa QcLC QAR Qly QbS6 QzK QkX QcLD QaF QIU QbW Qar Qb0 Qhv QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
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
Import Qgo QY5 QlN Q0L QnN Q0P Q1L.
Import Qp6 QJo QsF Q1j Q1i Q0O QkX QzK QUF QZn QYq Q0t QWC QIU Q1d Q2b QPb Qg7 Qaj QaT Q1I QSK QFa Qss QS9 QN5 QbW Qs5 Qa6 Qlf QjE Qau QI2 Qb0 QT QU QDd QaF QbE Qpx QbM Qbz Qac Qai Qab QY6 Qmq Q1Q Qfp QY QaK Qhv Qar Qas QVX Qaa Qao QQ Qaq QJ QyJ Qpf QN QG Qak Qad QDt QSS Q13 QX5 QUr QQt Q2e Q2d Q2c QyE.
Import QNi QvP QaM SiteTracker QKH QP4 Qth QhI QvF QY4 QYf QTM QdA QLK.
Import Qav Q2M QcM6 Qly QAR Qjy QMI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlHc {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(reached_trans _ _ _ _ _ _ Rz R)as At.
assert(J:Yk3 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypw a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3r]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgaZ op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgX YgC _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPu x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5O input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Yo0 en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (Yi1 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
Definition YD2:list funname:=[strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation YiZN:=(Ylk YD2).
Definition YlHd op:=match prefix_target YgC[](Yh(YfX op))with Some q=>q|None=>panLang.Skip end.
Example light_checked:prefix_target YgC[](Yh(YfX 244))=Some(YlHd 244) /\prefix_target YgC[](Yh(YfX 250))=Some(YlHd 250) /\ excludes_site YiZN(fun _=>true)(YlHd 244)=true/\excludes_site YiZN(fun _=>true)(YlHd 250)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlHe {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(YfX op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->List.In f YD2 ->lreach(Yh(YfX op))h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ysq b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YlHc input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yk3 h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Ypw s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
pose proof(Yaa _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct light_checked as(T1&T2&X1&X2).
assert(At:exists c',reached(Ydw(Yh(YfX op)))h c' x/\YN c' f args).
{ assert(Tg:exists target,prefix_target YgC[](Yh(YfX op))=Some target/\excludes_site YiZN(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlHS _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)];[exists c';split;assumption|exfalso].
pose proof(YZM YiZN YiZN _(YZN YiZN YiZN _ _ _ _ X Lv))as No.
rewrite(Yu8 YD2 _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs).
destruct In as[<-|[<-|[]]].
- assert(Sd:YlHH(set_locals ls(dec_clock x))).
{ apply YlHL;exact(Yi6n input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(code_ready(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlHH(set_locals ls(dec_clock x))).
{ apply YlHL;exact(Yi6n input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlHR(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QOQ.
Module QRB.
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
Import Qqd QdA Qb3 Qh2 QbW QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 QgO Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import Qf2 QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QT Qag Qcf Qck QiS Qjf QaG Qn3 QmG Qol QbJ QbM QaH Qac Qm3 Qjz Qnr QY Qnw Qaw QbW QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qtf Qfa Qmx.
Import QcF Qlm QcK QcL QeH QvD QwK QvM Qvm.
Import QwF IRBackCapBuilderShift QgO Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Quk Qt3 Qfo Qrt Qdf QyE QAY Qyb QQB Qav QmS QhI QuT QE0.
Import byte.
Import QFW QD5 QpN Qdu QlS QBp QwY Qbs QHh QHj QEk QH6 QzU Qmq QKr QKs QKj QKt QFH QGf QJM Qxj QDr Qaq Qpf Qs5 QzY.
Import QCT QKO MessageFields.
Import Qa6 QFV Qyp QKp QGM Qy3 QIV QD4 QIQ QKZ QxL QzS QKI QjN Qqp QTT QiP QLT QaM Qgn Qss QgL QE5 QEE Qfo Qpx QFZ QyJ QFy Qk5.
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
Import Qqd QmN QhM Qo9 Qq5 QlN Qsl Qsk Qr2 Qsm Qlq QvL Qsp QfJ Qeh Qdf QwV Qse QoM QlH QoJ Qrr QoV Qq8 QoQ Qaj QqQ Qok Qlr Qnt QhQ Qha QoF Qrb Qp1 QjB Qqn QpH Qq3 Qou QaK QnY QoI Qo1 Qrz Qjw Qao.
Import SiteTracker Qf2 QdL Qcu QaX.
Import Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn QT Qag Qcf QiS Qjf QaG Qn3 QmG Qol QbJ QbM QaH Qac Qm3 Qjz Qnr QY Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qtf Qfa Qmx QcF Qlm QcK QcL QeH.
Import QvD QwK Qvm QwF IRBackCapBuilderShift.
Import QgO Qh6 Qv6 Qrt QdA Qb3 Qas.
Import QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai.
Import QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla Qlf Qau Qvv QqA QdD QjE Qt3 QPc QEZ Qjy Qck Qkl QbW QvP Qkm QvM Quk.
Import QBw Qyb QSZ QmS QhI Qth QuT Qly QAR Qav QOQ QC6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Theorem YlHf op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=244 \/op=250) ->reached Yz s(Yh(YfX op))h ->Yj h=Yj s ->forall f c y args b ls rt,List.In f YD2 ->lreach(Yh(YfX op))h c y ->YN c f args ->QJ.entry_call y f args b ls rt ->Ysq b(set_locals ls(dec_clock y)).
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
exact(YlHe input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first c y f args bb ls rt D Site Hit U Prior Run Low Op Eq(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Buf Arena Runtime Layout Wl W1 W2 In L Here En).
Qed.
Example read_quiet_shape b:prefix_target YgC[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypv(quiet_op b))))(quiet_tail b)) /\ hasc(strlit "generic_call")(quiet_tail b)=false/\ excludes_site(Ylk[strlit "generic_call"])(fun _=>true)(Ydw(quiet_body b))=true/\ excludes_site read_mark(fun f=>named(strlit "generic_call"::YD2)f||read_safe f)(quiet_body b)=true/\ keeps_key(strlit "cur_cont")Ynj(Ydw(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem YlHg b(h x:S)c a:lreach(quiet_body b)h c x ->YN c(strlit "generic_call")a ->a=fst(Ylp(Ypv(quiet_op b))) /\exists pre,evaluate(Ydw(quiet_body b),h)=(None,pre) /\Yx pre=Yx x.
Proof.
intros L Here.
destruct(read_quiet_shape b)as(Cut&N1&Fr&_).
destruct(cut_state(Ylk[strlit "generic_call"])YgC ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr(Yu8[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(Ygc _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(YfU _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem YlHh b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s ->Ysq(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeB x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfq h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(ready_lexical(strlit "generic_call"::YD2)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yh(YfX(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(YlHf(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlHg b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybl)as ->.
{ rewrite(Qcf.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybl g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybl,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywc input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydw(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymv g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdE4(quiet_op b)y vs Ybl ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(YeV input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma YlHi b f k:bodyof f=quiet_body b ->YlHX f k.
Proof.
intros B;unfold YlHX,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(YlHh b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlHj:YlHX(strlit "op_delegatecall")244.
Proof. apply(YlHi true);vm_compute;reflexivity. Qed.
Theorem YlHk:YlHX(strlit "op_staticcall")250.
Proof. apply(YlHi false);vm_compute;reflexivity. Qed.
End QRB.
Module QTi.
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
Import Qqd QdA QdU Qao QbN QbE Qbz Qiv Qo9 Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qki.
Import QvL Qsp.
Import QfJ Qh6 QgO Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas QU QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qad Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qad Qao.
Import SiteTracker.
Import Qf2 QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import QU.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import QZ QT Qag Qcf Qck QiS Qaa Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx.
Import QcF Qlm QcL QvD Qu0 QwK QvM Qvm.
Import QwF IRBackCapBuilderShift QgO Qh6.
Import Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qf1 Qfp QpV QN QG.
Import Qlf Qau Qvv QjE Quk Qt3 QyE QAY Qyb QQB Qav QmS QhI QuT QE0.
Import byte.
Import QFW QD5 QpN Qdu QlS QBp QwY Qbs QHh QHj QEk QH6 QzU Qmq QKr QKs QKj QKt QFH QGf QJM Qxj QDr Qpf Qs5 QzY.
Import QCT QKO MessageFields.
Import Qa6 QFV Qyp QKp QGM Qy3 QIV QD4 QIQ QKZ QxL QzS QKI QjN QTT QiP QLT QaM Qgn Qss QgL QE5 QEE Qpx QFZ QyJ QFy.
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
Import Qqd Qo9 Qq5 QlN Qsl Qsk Qr2 Qsm Qlq QvL Qsp QfJ QwV Qse QoM QlH QoJ Qrr QoV Qq8 QoQ Qaj QqQ Qok Qlr Qnt QhQ Qha QoF Qrb Qp1 QjB Qqn QpH Qq3 Qou QaK QnY QoI Qo1 Qrz Qjw Qad Qao.
Import SiteTracker Qf2 QdL Qcu QaX.
Import Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG QU Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn QZ QT Qag Qcf QiS Qaa Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcL.
Import QvD Qu0 QwK Qvm QwF IRBackCapBuilderShift.
Import QgO Qh6 Qv6 QdA Qas.
Import QdU QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai.
Import QJ Qab Qwk Qsc QfY Qf1 Qfp QpV QN QG Qlf Qau Qvv QjE Qt3 Qck Qkm QvM Quk.
Import QBw Qyb QSZ QmS QhI Qth QuT QvF Qav QOQ QC6.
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
Import Qqd QdA QdU Qao QbN QbE Qbz Qiv Qo9 Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qki.
Import QvL Qsp.
Import QfJ Qh6 QgO Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas QU QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qad Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qad Qao.
Import SiteTracker.
Import Qf2 QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import QU.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import QZ QT Qag Qcf Qck QiS Qaa Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx.
Import QcF Qlm QcL QvD Qu0 QwK QvM Qvm.
Import QwF IRBackCapBuilderShift QgO Qh6.
Import Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qf1 Qfp QpV QN QG.
Import Qlf Qau Qvv QjE Quk Qt3 QyE QAY Qyb QQB Qav QmS QhI QuT QE0.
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
Import QaF Qao Qah Qfs QQ QbM Qac Qai QJ Qaj QRY QY QN QG Qad QzL QVg QZe QdA QxL QXn QSp QDt QEf QRB QC6 QvF Qth.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SiteTracker.
Definition YLi:prog 64:=Yh guestFn_op_selfbalance.
Definition YlHl:prog 64:=DecCall(strlit "a")One(strlit "get_account")[YGy]balance_tail.
Example self_checked:hasc(strlit "get_account")YsC=false/\hasc(strlit "get_account")balance_tail=false/\ excludes_site read_mark(fun f=>named[strlit "get_account"]f||read_safe f)YLi=true/\ keeps_key(strlit "ev")Ynj YsC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlHm {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->q=Seq a b \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfQD _ _ _ _ R)as[[->_]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YlHn:YLi=Seq YsC YlHl.
Proof. vm_compute;reflexivity. Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlHo input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s YLi h ->Yj h=Yj s ->Ysq YLi h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YF s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YfA bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(ready_lexical[strlit "get_account"]YLi h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlHn in L.
assert(Pick:exists mid,evaluate(YsC,h)=(None,mid) /\lreach YlHl mid c y).
{ destruct(YlHm _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]]; [contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(Ygc _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)]; [|exfalso;exact(YfU _ _ _ _ _ _ Tail Here N2)].
assert(args=[YGy])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YI _ _ _ _ Fee Mh)as Mm.
assert(b=Yh guestFn_get_account)as ->by(rewrite(Qcf.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(YiBC h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Y4b s h en ev(YOM s h ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YF en ev).
{ change(YF mid ev);unfold YF.
rewrite(Yap _ _(proj1 active_writer_table)(YsC,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
pose proof(YFM ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en(conj Active(conj Runtime(conj Cache Reads)))Keep(eq_trans Ae(eq_sym Active))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
destruct EnIx as(_&Live&_&Re).
pose proof(proj2(YC4 h en ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yzl s h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Runtime)Outer))as Pass.
pose proof(Yxg bs tx msg fence first en target(Ymo bs tx msg fence first h en target Pass Key)Re)as Query.
assert(Phase:YHx true en tx target).
{ destruct Query as[[Lo|Hi]|[R _]].
- left;right;exact(Yi45 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target Live Re Lo).
- left;left;exact(conj(proj1 Re)Hi).
- right;exact R. }
assert(Rng:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lm as[->|Q];[left|now right].
pose proof Runtime as(hp0&_&_&_&_&_&Cap&_&_&_&Fit1&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
assert(PtM:Yl mid ev 112=panSem.Word cm).
{ unfold Yl;rewrite(YfZG h mid ev None _ Mh Ah);[exact Pt| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(NaM:Yl mid cm 32=panSem.Word target).
{ unfold Yl;rewrite(YfZG h mid ev None _ Mh Ah);[exact Name| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Rng as[Rng|Rng];[|rewrite(Yo ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Rng;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YlHP en(proj1(YI _ _ _ _ Fee Mh))(YlHK bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target en(conj Live(conj Phase _)))).
pose proof En as(vs&Args&Look&_).
rewrite(YfZH mid ev cm target vs Mm Fr Ae PtM NaM Args)in Look.
rewrite(proj1 Mm)in Look;unfold lookup_code in Look.
assert(Dg:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite Dg in Look;destruct(andb _ _)in Look;[|discriminate Look];injection Look as<- _.
unfold Ya,en;cbn[set_locals locals];reflexivity.
Qed.
End Heads.
Theorem YlHp:YlHX(strlit "op_selfbalance")71.
Proof.
unfold YlHX,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=YLi)by(vm_compute;reflexivity);rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(YlHo input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End QTi.
Module QdZr.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition word_pair(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=512|_=>False end.
Definition count_state(p:word 64)w0 m(l:env) (w:world) (a:N):Prop:=exists i,i<=m/\w=w0/\ l=[(strlit "p",ValWord p);(strlit "n",ValWord(n2w i))] /\(forall j,i<=j ->j<m ->YjQ w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F(strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRN eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Ykd;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[counted]in Hr;rewrite Vm in Hr.
apply(YeY(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkRS by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply YsW in H1;cbn[word_cmp]in H1;exact(YkRV _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply Yyi in H1;exact(YkRW _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply Yyi in G;cbn[word_cmp]in G;rewrite Ypa in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
End QdZr.
Module QdZs.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdQB QdQE QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdTi.
Lemma YlHq w p i c:YjQ(stored w(cell p i)c)p i=c.
Proof. unfold cell,YjQ,Ygw,stored;cbn[wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YlHr p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=> (0<w2n n/\w2n n<=w2n m/\w2n m<=512) /\YjQ w v(w2n n-1)=t/\ (forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\ (forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
  Definition shifting(E:env)c top v vn t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=n-1/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\wg w=g/\YjQ w v(n-1)=t/\(i<n-1 ->large(YjQ w vn(n-1))).
Definition shifted(E:env)c top m vn n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=m/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\large(YjQ w vn(n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in*;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in*;lia|reduce;split;intro G].
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- QdM9.down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(Yl4k F t Tp Tl)QdM9.big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdM9.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdM9.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdM9.next_word _ _ S2)as(u&v3& -> &S3);destruct(QdM9.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdM9.next_word _ _ S4)as(v&v5& -> &S5);destruct(QdM9.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdM9.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdM9.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(QdM9.down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
- lwalk;fin Hx.
{ change([ValWord(YjQ w v(n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w/\exists s,_|- _=>destruct Y as(->&s&Eq&Lf);injection Eq as ->end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(shifting l 100 60000 v vn t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i&Le& -> &Pay&Gu&Tu&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z|- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YkRT in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[exact Gu|split]]]].
- match goal with|- YjQ(stored _ _ ?c)_ _=t=>change(YjQ(stored u1(cell vn i)c)v(n-1)=t)end;rewrite Ykxf by(apply ApartV;lia);exact Tu.
- intros _;match goal with|- large(YjQ(stored _ _ ?c)_ _)=>change(large(YjQ(stored u1(cell vn i)c)vn(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+rewrite YlHq;change(Ygw u1(v+n2w(n-1)*n2w 8)%w)with(YjQ u1 v(n-1));rewrite Tu;exact(Yl4i t _ s Tl Lf).
+rewrite Ykxf by(apply YlHr;lia);apply Big;lia. }
apply Ykyk in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(shifted l 100 120000 m vn n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(YjQ(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell vn 0)by apply Yl4j;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite Ykxf by(apply ApartU;lia). rewrite Ykxf by(apply YlHr;lia). exact Big. }
clear Le a Pay Big;intros l u2 a(i&Le& -> &Pay&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(YjQ(stored _ _ ?c)_ _)=>change(large(YjQ(stored u2(cell un i)c)vn(n-1)))end.
rewrite Ykxf by(apply ApartU;lia);exact Big. }
apply Ykyk in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with|-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with|- large(Ygw(stored _ ?X ?c)_)=>assert(EX:X=cell un 0)by apply Yl4j;rewrite EX at 1;change(large(YjQ(stored u2(cell un 0)c)vn(n-1)))end.
rewrite Ykxf by(apply ApartU;lia);exact Big. }
rewrite((QdM9.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(QdM9.down_with l(strlit "j") (strlit "i")quick_round(513*quick_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000)by(unfold quick_round in*;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in*;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(Yl4l l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh&rh&g&tc&Tc&Low& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try match goal with|L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- Yl4l _ _ _ _ _=>destruct(Yl4m r vtop tc Bv Tc Low L)as(T1&T2);do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in*;lia]]] | |- Yl4l _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in*;lia]]]end.
  all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(up_with l(strlit "i") (strlit "k")n 100(a+70000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_up i1).
  all:assert(Cost1':c<=a+70000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(up_with l(strlit "i") (strlit "k")n 100(a+140000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite((QdM9.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(up_state l(strlit "j")513 60(513*quick_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YeY(up_state l(strlit "i")n 100(513*quick_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
Qed.
End QdZs.
Module QdZt.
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
Import QaR Qe7 Qaz QbZ QT QN Qk3 QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZr QdZs.
Definition short(vs:list(panSem.v 64)) (_:world):Prop:=YkQj vs<=4096.
Definition YlHs:=tracked short 51000(fun _ _ _ _=>True).
Lemma YlHt F f b r P:r<=96 ->b<=38 -> @spec_ok F f(guarded fits(fun vs=>scan_steps b r(YkQj vs))P) -> @spec_ok F f YlHs.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S(A&X&Y).
unfold short in A.
assert(C:scan_steps b r(YkQj vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt(YkQj vs)8 ltac:(discriminate)).
refine(N.le_trans _(38+96*(YkQj vs/8+YkQj vs mod 8))_ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S(conj _(conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted); (strlit "memcpy",YlHs);(strlit "memzero",YlHs); (strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True))].
Lemma YlHu F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(YlHt F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQn F)).
- exact(YlHt F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQo F)).
Qed.
End QdZt.
Module QdZu.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdQB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZt.
Definition YlHv(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word un);panSem.Val(Word vn)]=> (0<w2n n/\ w2n n<=512/\ w2n m<=512) /\YjQ w v(w2n n-1)=t/\ (forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\ (forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
Definition fast_price:=quick_long+130000.
Theorem YlHw F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlHv vs w t)fast_price(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(fast_table t)40 _ _ _ _ _(YlHu F t Tp Tl)QdJa.YkXe eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdM9.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdM9.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdM9.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdM9.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdM9.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdM9.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdM9.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdM9.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
unfold guestFn_bn_mod,fast_table,YlHs;cbn[Yh body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|exact I]].
lwalk;try(settle Hx Hr).
- exact Mx.
- apply YsW in H1;cbn[word_cmp]in H1;rewrite Ypa in H1;apply N.ltb_lt in H1.
change(w2n(w0*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply YsW in H1;cbn[word_cmp]in H1;rewrite Ypa in H1;apply N.ltb_lt in H1.
change(w2n((n-w0)*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n(n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply Yyi in H1;cbn[word_cmp]in H1;rewrite Ypa in H1;apply N.ltb_ge in H1.
destruct H0 as(-> &j&E&Le&_);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QdZu.
Module QdZv.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Definition rooms(a:word 64)H(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word q);panSem.Val(Word r);_;panSem.Val(Word m);_;panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>QbGC.YlA a H q(8*w2n m) /\ QbGC.YlA a H r(8*w2n n) /\ QbGC.YlA a H un(8*w2n m+8) /\ QbGC.YlA a H vn(8*w2n n) |_=>False end.
Theorem YlHx F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 -> @spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh((Few&Space)&Hx&Hr)res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx(fun v _ j=>j<=quick_long)M W L Sh(conj Few(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QdM9.big_decl as B;unfold Yki in B;rewrite B in D;injection D as<- <- <-.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdM9.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdM9.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdM9.next_word _ _ S2)as(src&v3& -> &S3);destruct(QdM9.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdM9.next_word _ _ S4)as(divisor&v5& -> &S5);destruct(QdM9.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdM9.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdM9.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx)&_);destruct Space as(Q&R&U&V).
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbGo.Yfcf s u a _ H(proj1 M)Hd _ E).
refine(QbGp.Yfcg a s H(ValWord q) (ValWord r)m n(ValWord un) (ValWord vn) (proj1 M)Hd _ _ _ _ _ _ NM ltac:(lia)_ _ _ _ _).
all:try(rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as<-;assumption.
Qed.
End QdZv.
Module QdZw.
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
Import QaR Qe7 QU Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZt.
Definition YlHy a H:=tracked(fun vs w=>short vs w/\ match vs with panSem.Val(Word p)::_=>QbGC.YlA a H p(YkQj vs)|_=>False end)51000(fun _ w _ w'=>wm w' a=wm w a).
Lemma YlHz F a H:H<dimword 64 ->@spec_ok F(strlit "memcpy") (YlHy a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlHt F _ 38 96 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkQn F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(QbA.YaxN _ _ _ _ D)as Ch.
pose proof QdJa.copy_decl as B;unfold Yki in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbGC.YlA a H dst(w2n len))in Space;unfold QbGC.YlA in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbA.YhE _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Q6v.YdMo s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma YlI0 F a H:H<dimword 64 ->@spec_ok F(strlit "memzero") (YlHy a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlHt F _ 36 65 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkQo F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(QbA.YaxN _ _ _ _ D)as Ch.
pose proof QdJa.clear_decl as B;unfold Yki in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbGC.YlA a H dst(w2n len))in Space;unfold QbGC.YlA in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbA.YhE _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Qacx.YdAT s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
End QdZw.
Module QdZx.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZr QdZs.
Import QdZu QdZv QdZw.
Definition YlI1 t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted); (strlit "memcpy",YlHy a H);(strlit "memzero",YlHy a H); (strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a))].
Lemma YlI2 F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->@specs_ok F(YlI1 t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(YlHz F a H Hd)|apply specs_cons;[exact(YlI0 F a H Hd)|apply specs_cons;[exact(YlHx F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition YlI3 a H(vs:list(panSem.v 64)):=match vs with[u;m;v;n;r;q;un;vn]=>rooms a H[q;r;u;m;v;n;un;vn]|_=>False end.
Theorem YlI4 F t a cap:0<w2n t ->w2n t<2^32 ->cap<dimword 64 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlHv vs w t/\ YlI3 a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F(YlI1 t a cap)40 _ _ _ _ _(YlI2 F t a cap Tp Tl Hd)QdJa.YkXe eq_refl).
intros vs w kx kr Sh((Few&Space)&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdM9.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdM9.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdM9.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdM9.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdM9.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdM9.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdM9.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdM9.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
destruct Space as(Q&R&U&V).
unfold guestFn_bn_mod,YlI1,YlHy;cbn[Yh body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|congruence]].
lwalk;try(settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as(-> &j&E&Le&_);injection E as ->.
all:try(settle_frame Hx Hr).
1-4:apply YsW in H1;cbn[word_cmp]in H1;rewrite Ypa in H1;apply N.ltb_lt in H1;rewrite small_word in H1 by(unfold wrap;lia);assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8)by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8)by(rewrite<-(n2w_w2n(n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in*;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QbGC.YlA a cap r(w2n(n2w j*n2w 8:word 64)%w));unfold QbGC.YlA in*;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QbGC.YlA a cap(r+n2w j*n2w 8)%w(w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QbGC.YlA in*;rewrite sum_value;unfold wrap in*;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply Yyi in H1;cbn[word_cmp]in H1;rewrite Ypa in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QbGC.YlA in*;intuition lia.
Qed.
End QdZx.
Module QdZy.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdQB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Local Transparent Yi guestAst.
Lemma YlI5:Yki(strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (Yh guestFn_bn_mul)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mul_inputs x(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256/\w2n nb<=256/\ (forall i,i<w2n na+w2n nb ->cell dst i<>x) |_=>False end.
Definition YlI6 x w E n step cap(l:env) (u:world)k:Prop:=up_state E(strlit "i")n step cap l u k/\wm u x=wm w x.
Definition YlI7 x w E n step cap(l:env) (u:world)k:Prop:=up_with E(strlit "j") (strlit "carry")n step cap l u k/\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p(i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma YlI8 x w p c:p<>x ->wm(stored w p c)x=wm w x.
Proof. unfold stored;cbn[wm];destruct(decide _);congruence. Qed.
Definition YlI9:N:=5300000.
Theorem YlIA F x:@spec_ok F(strlit "bn_mul") (tracked(mul_inputs x)YlI9(fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlI5 eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A&B&Away).
rewrite<-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na)in*;set(n:=w2n nb)in*;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[Yh body];unfold YlI9 in*.
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(YlI6 x w l(m+n)70 40000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k((i&Le& -> &Pay) &Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
+rewrite YlI8;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(YlI6 x w l m 20000 5200000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k((i&Le& -> &Pay)&Same);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(YlI7 x w l n 70(k+19000)))end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h((j&cr&Lj& -> &P)&S);rename G into Less;iterate X.
*apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlI8;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
*lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlI8;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
+lwalk;spend X;apply R;[unfold after in*;lia|exact Same].
Qed.
End QdZy.
Module QdZz.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT Qje QDJ QEB QdQB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZu QdZx QdZy.
Definition YlIB:spec:=fun vs w kx kr=>exists a,tracked(mul_inputs a)YlI9(fun _ w _ u=>wm u a=wm w a)vs w kx kr.
Definition YlIC cap:spec:=fun vs w kx kr=>exists t a,0<w2n t/\ w2n t<2^32/\ tracked(fun vs w=>YlHv vs w t/\ YlI3 a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)vs w kx kr.
Definition YlID H:specs:=[(strlit "bn_mul",YlIB);(strlit "bn_mod",YlIC H)].
Lemma YlIE F H:H<dimword 64 ->@specs_ok F(YlID H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlIA F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh(t&a&Lo&Hi&Spec);exact(YlI4 F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of(p:prog 64):list(prog 64):=match p with|While _ _=>[p]|Seq a b|If _ a b=>List.app(loops_of a) (loops_of b) |Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[]end.
Definition bit_loop:=List.hd panLang.Skip(loops_of(Yh guestFn_modexp)).
Section Bits.
Variables(vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition YlIF i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md(w2n n-1).
Definition args:=[ValWord prod;ValWord(n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition YlIG bound(l:env) (w:world)k:Prop:=exists i,i<=8192/\l=YlIF i/\Ygw w x=t/\k+186000000*i<=bound.
Lemma YlIH w j k d tail(kx:N->Prop)kb kn kr:0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->YlHv args w t ->YlI3 x cap args ->j<=8192 -> (forall a,a<=k+186000000*j+100 ->kx a) -> (forall u a,Ygw u x=t ->a<=k+186000000*j+100 ->kn(YlIF 0)u a) ->goes(List.app(YlID cap)tail) (Datatypes.S d)bit_loop(YlIF j)w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes&Top&A&B).
change(Ygw w x=t)in Top.
unfold bit_loop;cbn[Yh guestFn_modexp body loops_of List.app List.hd YlID].
apply(YeY(YlIG(k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a(i&Li& -> &U&Pay).
unfold YlIF;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite QdKP.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first[progress lwalk|match goal with| |- YlIB _ _ _ _=>exists x| |- YlIC _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]end];try solve[apply X;unfold after,fast_price,quick_long,quick_round,YlI9 in*;lia].
all:try exact Rooms.
all:try solve[exact(conj Np(conj Np Dis))].
Ltac reload x U:=unfold Ygw;repeat match goal with H:wm ?a x=wm ?b x|- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes(conj _(conj A B)));match goal with|- YjQ ?u _ _=_=>change(Ygw u x=t)end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,fast_price,quick_long,quick_round,YlI9 in*;lia]]].
- rewrite QdKP.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
End QdZz.
Module Qda0.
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
Import QaR Qe7 QU Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qad Qpi.
Local Transparent Yi guestAst.
Lemma reserve_decl:Yki(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition heap_at w p:=wg w(strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition YlII(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p q,v=ValWord p/\heap_at w p/\heap_at u q/\w2n p+w2n n<=w2n q/\wm u=wm w|_=>False end.
Definition YlIJ:=tracked(fun _ w=>exists p,heap_at w p)100 YlII.
Lemma YlIK F:@spec_ok F(strlit "alloc")YlIJ.
Proof.
intros ps body sh D s w vs kx kr M W L Sh((ptr&Ptr&Bound)&Hx&Hr)r t k E Nt K.
pose proof(YQi F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold Yki in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdX s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|apply Hr;[exact Le|]].
exists p,(Yab p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent Yi guestAst.
Lemma mark_decl:Yki(strlit "heap_mark") [] (Yh guestFn_heap_mark)One.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIL:Yki(strlit "max") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_max)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mark_result:=tracked(fun _ _=>True)5(fun _ w _ u=>u=w).
Lemma Yl9c F:@spec_ok F(strlit "heap_mark")mark_result.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh(_&X&R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn[Yh body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64)u:Prop:=match vs with[panSem.Val(Word a);panSem.Val(Word b)]=>u=w/\exists z,v=ValWord z/\w2n z=N.max(w2n a)(w2n b) |_=>False end.
Definition YlIM:=tracked(fun _ _=>True)20 maximum.
Lemma max_ok F:@spec_ok F(strlit "max")YlIM.
Proof.
apply(body_ok F[]10 _ _ _ _ _ specs_nil YlIL eq_refl).
intros vs w kx kr Sh(_&X&R).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn[Yh body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply YsW in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_lt in H;lia|H:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply Yyi in H;cbn[word_cmp]in H;rewrite Ypa in H;apply N.ltb_ge in H;lia end.
Qed.
End Qda0.
Module Qda1.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1.
Import QdJG Qs1 QdIj Qfb.
Open Scope N_scope.
Import Qa5U QdJH Qik.
Local Opaque evaluate source_work.
  Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left(take trial_text)planbit(YK1,[]).
Import Qbc QDJ.
Local Transparent Yi guestAst.
Lemma Yc0l:arithmetic_read_only(arithmetic_reader 2) (Yh guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIN:Yki(strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (Yh guestFn_be_top_bit)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlIO:rng:=(18446744073709551615,8191).
Lemma YlIP:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,YlIO)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F(strlit "be_top_bit") [top;(0,1024)] (112651,YlIO).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Yas2 F)|constructor]. }
destruct G as(_&Rows);rewrite YlIP in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked(fun vs _=>List.Forall2 ranged[top;(0,1024)]vs)112651(fun _ w v u=>ranged YlIO v/\u=w).
Lemma YlIQ F:@spec_ok F(strlit "be_top_bit")exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh(A&X&R)r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le&Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof YlIN as T;unfold Yki in T;rewrite T in D;injection D as<- <- <-.
pose proof(YdD _(@Yb3 F 2)_ Yc0l s u _(proj1 M)E)as P.
unfold Qaj.Yx in P;injection P as U G;unfold YOa;rewrite U,G;exact W.
Qed.
End Qda1.
Module Qda2.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT Qje QDJ QEB QdQB QdQE QdQS QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs QdZy.
Lemma shr2 a(z:word 64):wordLang.word_sh ast.Lsr a(w2n(n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z)in E;injection E as<-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset(k:word 64):w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite<-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join(a k y:word 64) (b:word 8):w2n a<2^32 ->wordLang.word_sh ast.Lsl(w2w b:word 64) (w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->w2n(word_or a(word_or y(n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply YkRT in S;[subst y|lia].
pose proof(QdIj.YkO8 b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl(w2w b:word 64)j)<2^32).
{ intros j J;rewrite YkyN by(unfold radix32;change(2^32)with 4294967296 in*;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate)J)as P.
change(2^24)with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4q;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4q;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition YlIR w d n:=forall j,j<n ->w2n(YjQ w d j)<2^32.
Lemma YlIS w d n i y:i<n ->n<=256 ->YlIR w d n ->w2n y<2^32 ->YlIR(stored w(cell d i)y)d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlHq;exact Y|].
rewrite Ykxf by(apply YlHr;lia);apply S;exact J.
Qed.
End Qda2.
Module Qda3.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdQB QdQE QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs QdZy.
Import Qda2.
Local Transparent Yi guestAst.
Lemma from_decl:Yki(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in YlIR u d m/\same_away d m w u/\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\ YlIR u d(if first then i else n) /\same_away d n w u/\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlI8 by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlIR w d i ->YlIR(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlHq;reflexivity|].
rewrite Ykxf by(apply YlHr;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply Yyi in G;cbn[word_cmp]in G;rewrite Ypa,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlIS;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End Qda3.
Module Qda4.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZr QdZs.
Import QdZt.
Import QdZu QdZw QdZx QdZy.
Import QdZz Qda0 Qda1 Qda3 Qpi.
Local Transparent Yi guestAst.
Lemma YlIT:Yki(strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (Yh guestFn_bn_to_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition encode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma YlIU F:@spec_ok F(strlit "bn_to_be") (tracked encode_args 160000(fun _ _ _ _=>True)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlIT eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(up_state l(strlit "i")n 120 150000))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlHy a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlIM); (strlit "alloc",YlIJ);(strlit "bn_from_be",tracked decode_args 160000 decoded); (strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent); (strlit "memcpy",copy_choice);(strlit "memzero",YlHs); (strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Yfg 100)].
Definition mod_specs:=List.app(YlID 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlID List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlIE F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlIB eq_refl). }
{ exact(YlIE F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlIC 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl9c.
- apply max_ok.
- apply YlIK.
- apply from_spec.
- apply QdZr.count_spec.
- apply YlIQ.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlHz F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlHt F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQo F)).
- apply YlIU.
- apply Yhx1.
- apply specs_nil.
Qed.
End Qda4.
Module Qda5.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QDJ QEB QdQB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZu QdZv QdZx QdZy.
Import QdZz Qda3 Qpi.
Import Qda4.
Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlIV p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables(vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=0<w2n n/\ w2n n<=w2n nmd/\ w2n nmd<=256/\w2n nbd<=256/\ w2n big=N.max(w2n nbd) (2*w2n n) /\ w2n md+8*w2n nmd+8<=w2n bd/\ w2n bd+8*w2n big+8<=w2n base/\ w2n base+8*w2n n<=w2n r/\ w2n r+8*w2n n<=w2n prod/\ w2n prod+16*w2n n<=w2n q/\ w2n q+8*w2n big+8<=w2n un/\ w2n un+8*w2n big+16<=w2n vn/\ w2n vn+8*w2n n<=2952790016.
Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as(N1&N2&N3&N4&N5&D1&D2&D3&D4&D5&D6&D7&D8).
Lemma YlIW:w2n(cell md(w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma YlIX i:i<w2n n+w2n n ->cell prod i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlIV;lia. Qed.
Lemma YlIY i:i<w2n nbd ->cell bd i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlIV;lia. Qed.
Lemma YlIZ:QbGC.YlA(cell md(w2n n-1))2952790016 r(8*w2n n).
Proof. pose proof YlIW;layout;unfold QbGC.YlA;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma YlIa p m dst w t:w2n m<=w2n big ->Ygw w(cell md(w2n n-1))=t ->YlHv(reduce_args p m dst)w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply YlIV;lia.
- intros i I;intro E;symmetry in E;refine(YlIV un vn i(w2n n-1)_ _ E);lia.
Qed.
Lemma YlIb p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->YlI3(cell md(w2n n-1))2952790016(reduce_args p m dst).
Proof.
pose proof YlIW;layout;intros;cbn[YlI3 reduce_args rooms];unfold QbGC.YlA;repeat split;try right;lia.
Qed.
End Layout.
End Qda5.
Module Qda6.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZu QdZx QdZy.
Import QdZz Qda3 Qpi.
Import Qda4.
Import Qda5 Qda2.
Definition cursor w:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>w2n p|_=>0 end.
Lemma YlIc b(v:word 64):w2n b<=1024 ->wordLang.word_sh ast.Lsr(b+n2w 3)%w(w2n(n2w 2:word 64))=Some v ->w2n v=(w2n b+3)/4/\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma YlId(n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma YlIe(n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma plus_eight(n:word 64)i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,YlIe,?small_word;unfold wrap;try lia;rewrite ?YlIe,?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlIf d n w m:YlIR w d m ->0<n ->n<=m ->YjQ w d(n-1)<>n2w 0 ->0<w2n(YjQ w d(n-1)) /\w2n(YjQ w d(n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec(w2n(YjQ w d(n-1)))0)as[E|];[exfalso;apply C;rewrite<-E,n2w_w2n;reflexivity|lia].
Qed.
End Qda6.
Module Qda7.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdQB QdQE QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs QdZy.
Import Qda2 QdTi.
Local Transparent Yi guestAst.
Lemma from_decl:Yki(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in YlIR u d m/\same_away d m w u/\wg u=wg w/\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\ YlIR u d(if first then i else n) /\same_away d n w u/\wg u=wg w/\ (0<(if first then i else n) ->ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlI8 by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlIR w d i ->YlIR(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlHq;reflexivity|].
rewrite Ykxf by(apply YlHr;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals&First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0)as[->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply Yyi in G;cbn[word_cmp]in G;rewrite Ypa,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YeY(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg&Ok);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlIS;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End Qda7.
Module Qda8.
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
Import QaR Qe7 QU Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qad Qpi.
Local Transparent Yi guestAst.
Lemma reserve_decl:Yki(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Import Qda0 Qda6.
Lemma YlIg p b:ordinaryDomain p ->w2n b<=4096 ->w2n p+w2n b<=w2n(Yab p b).
Proof.
intros O B;destruct(Yhvt p O)as[_ A];unfold Ycp in A.
unfold Yab;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n b+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n b+7))8 ltac:(discriminate));lia.
Qed.
Definition YlIh(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p,v=ValWord p/\cursor w=w2n p/\cursor u<=2952790016/\wm u=wm w/\ (cursor w<=2952790016 \/ordinaryDomain p/\ w2n n<=4096 ->w2n p+w2n n<=cursor u) |_=>False end.
Definition YlIi:=tracked(fun _ _=>True)100 YlIh.
Lemma YlIj F:@spec_ok F(strlit "alloc")YlIi.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&Hx&Hr)r t k E Nt K.
pose proof(YQi F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold Yki in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdX s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn[wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn[fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(YlIg p n O Bn)].
Qed.
Lemma YlIk p u v bytes:YlIh[ValWord bytes]u(ValWord p)v ->cursor u=w2n p/\ (cursor u<=2952790016 \/ordinaryDomain p/\ w2n bytes<=4096 ->w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016/\wm v=wm u.
Proof. intros(q&E&U&C&M&B);injection E as<-;auto. Qed.
End Qda8.
Module Qda9.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZr QdZs.
Import QdZt.
Import QdZu QdZw QdZx QdZy.
Import QdZz Qda0 Qda1 Qda3 Qpi Qda4 Qda7 Qda8.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlHy a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlIM); (strlit "alloc",YlIi);(strlit "bn_from_be",tracked decode_args 160000 decoded); (strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent); (strlit "memcpy",copy_choice);(strlit "memzero",YlHs); (strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Yfg 100)].
Definition mod_specs:=List.app(YlID 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlID List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlIE F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlIB eq_refl). }
{ exact(YlIE F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlIC 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl9c.
- apply max_ok.
- apply YlIj.
- apply from_spec.
- apply QdZr.count_spec.
- apply YlIQ.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlHz F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlHt F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQo F)).
- apply YlIU.
- apply Yhx1.
- apply specs_nil.
Qed.
End Qda9.
Module QdaA.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QBz QBT QDJ QEB QdQB QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZt.
Import QdZu QdZw QdZx QdZy.
Import QdZz Qda0 Qda1 Qda3 Qpi.
Import Qda4 Qda5 Qda6 Qda9 Qda7 Qda8.
Local Transparent Yi guestAst.
Lemma mod_decl:Yki(strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (Yh guestFn_modexp)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlIl(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>w2n blen<=1024/\ w2n elen<=1024/\w2n mlen<=1024|_=>False end.
Definition YlIm:N:=1530000000000.
Theorem YlIn F:@spec_ok F(strlit "modexp") (tracked YlIl YlIm(fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _(helpers_ok F)mod_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdM9.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdM9.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdM9.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdM9.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdM9.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdM9.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdM9.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl&El&Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,YlIM,YlIi,YlHs,exponent,YlIm in*;cbn[Yh body List.app YlID].
Ltac pay X R:=solve[apply X;unfold after in*;lia|apply R;[unfold after in*;lia|exact I]].
lwalk;try(pay X R).
- exact Ml.
- change(w2n w1<=512);pose proof(YlIc _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(YlIc _ _ Ml Sh)as(Me&Mlim);destruct(YlIc _ _ Bl Sh0)as(Be&Blim).
destruct H9 as(E9&maxw&Eq9&Max);injection Eq9 as<-;subst w'3.
destruct H6 as(E6&j&Eq6&J&_&Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite YlId in Max by lia.
destruct H4 as(Sm&_&G&Ordinary);rewrite<-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_&Frame&_);rewrite<-Be in Frame.
apply YlIk in H2;destruct H2 as(P2&L2&B2&W2).
apply YlIk in H11;destruct H11 as(P11&L11&B11&W11).
apply YlIk in H13;destruct H13 as(P13&L13&B13&W13).
apply YlIk in H15;destruct H15 as(P15&L15&B15&W15).
apply YlIk in H17;destruct H17 as(P17&L17&B17&W17).
apply YlIk in H19;destruct H19 as(P19&L19&B19&W19).
apply YlIk in H21;destruct H21 as(P21&L21&B21&W21).
apply YlIk in H23;destruct H23 as(P23&L23&B23&W23).
rewrite !plus_eight in L2,L11,L19,L21 by lia.
rewrite YlIe in L13,L15,L23 by lia.
rewrite YlIe,YlId in L17 by(rewrite ?YlId by lia;lia).
match type of L2 with ?P ->_=>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init)end.
match type of L11 with ?P ->_=>assert(Next:P)by(left;lia);specialize(L11 Next)end.
specialize(L13(or_introl B11)).
specialize(L15(or_introl B13)).
specialize(L17(or_introl B15)).
specialize(L19(or_introl B17)).
specialize(L21(or_introl B19)).
specialize(L23(or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=YjQ w'1 w2(w2n w3-1)).
assert(Good:0<w2n dig/\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(YlIf _ _ _ _ Sm N1 J(Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:Ygw w'11 addr=dig).
{ unfold Ygw;rewrite Frame by(exact(YlIY _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+exact(YlIa _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia)Top).
+exact(YlIb _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia)ltac:(lia)ltac:(lia)).
+split;intros;[apply X;unfold after,fast_price,quick_long,quick_round in*;lia|].
assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QbGC.YlA addr 2952790016 w8(8*w2n w3))by exact(YlIZ _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold fast_price,quick_long,quick_round in H2.
lwalk;try(pay X R).
*constructor;[apply Qfb.top_all|constructor;[apply Qfb.inside_of;cbn[fst snd];lia|constructor]].
*change(w2n(w3*n2w 8)%w<=4096);rewrite YlIe by lia;lia.
*exact Ml.
*exact Ml.
*exists addr;unfold YlHy;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite YlIe by lia;lia|].
change(QbGC.YlA addr 2952790016 w8(w2n(w3*n2w 8)%w));rewrite YlIe by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try(pay X R).
destruct H9 as(Bits&Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(Ykd w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite<-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:Ygw w'12 addr=dig)by(unfold Ygw;rewrite H15,H4;exact Top).
rewrite<-(n2w_w2n w13).
refine(YlIH w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12(w2n w13)_ 46 mod_helpers _ _ _ _(proj1 Good) (proj2 Good)Ns(YlIX _ _ _ _ _ _ _ _ _ _ _ _ A)_ _ Steps _ _).
++exact(YlIa _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 _ _ ltac:(rewrite YlId by lia;lia)T12).
++exact(YlIb _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 ltac:(rewrite YlId by lia;lia)ltac:(unfold arranged in A;lia)ltac:(unfold arranged in A;lia)).
++intros;pay X R.
++intros;unfold YlIF;lwalk;try(pay X R);exact Ml.
Qed.
End QdaA.
Module QdaB.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QDJ QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 YaN length_state.
Import QdJb QdMA QdaA.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition YlIo:row:=(strlit "modexp",(sizes,(YlIm,top))).
Lemma YlIp F:row_fine F YlIo.
Proof.
refine(YkXa F(strlit "modexp")sizes YlIm top _).
intros ps p sh D s w vs kx kr M W L Sh(A&X&R).
refine(YlIn F ps p sh D s w vs kx kr M W L Sh(conj _(conj X(fun v u k B _=>R v u k B(top_all v))))).
pose proof mod_decl as B;unfold Yki in B;cbn[fst snd]in D;rewrite B in D;injection D as<- <- <-.
unfold sizes in A.
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdMA.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdMA.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdMA.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdMA.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdMA.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdMA.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdMA.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply YkXf in B1,E1,M1;cbn[YlIl];lia.
Qed.
Definition YYi:state2:=List.fold_left(take trial_text) (List.firstn 11 sharp_plan) (YK1,[YlIo]).
Lemma YlIq F:good F YYi.
Proof.
unfold YYi;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.Yas2 F)|constructor;[apply YlIp|constructor]].
Qed.
End QdaB.
Module QdaC.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qkw Qmi Qfb FrameIterationWork.
Import QBS.
Import QiX Qlx QdX QC2 Qga QcM.
Import words.
Import QDf Qrk QdM8 QdJS Qik QdJH Qa6g Qa6p QdaB QdMC.
  Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YvU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YBe root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbW Ye6)sharp_rows.
Definition curves:rows_fun:=known YDl YEs.
Definition digits:rows_fun:=least base_rows(known(fst YYi) (snd YYi)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(Y4X lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n) ->Ycf lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycf lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbP:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbP:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YdY(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YdY(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YdY(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YdY(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YdY(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YdY(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YdY(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YdY(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:YdY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Hypothesis Given:List.Forall(Ya0 root start)Ye6.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yh9 root start Ye6 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YDl YEs YNo YOl)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YYi).
{ exact(YlIq F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Ycf lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Yel _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Yel _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Yel _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Yel _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Yel _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Yel _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Yel _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Yel _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycf lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ybv lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start Yl1 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ybv lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Yel _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yz9 lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdaC.
Module QdaD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaM.
Import extra.
Import Qa3W Qa2Y Qj4 Qa6.
Import lemmas.
Import Qa6 QaA.
Import alignment.
Import Qrl Qbb Qa5B Qa2j.
Import QaM QJ Qa6f Qa6g Qam QN.
Import Qa6m Qa6j Qrv QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbZ QT QN QQ QJ Qrv Qa6g QaM Qa2j Qa5o Qa5B QU Qa5n Qn8.
Import Qc2 Qao Qmk QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaA QaM QJ Qn8 Qc2 Qac Qa6f Qa6g Qrv Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlIr:=881.
Theorem YlIs {F} (s t:state 64 F)ev balance q r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybb(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb4P,s)=(None,t) ->exists left,memory t(ev+n2w 64)%w=panSem.Word left/\w2n left+pair_fee(w2n q)=w2n balance/\w2n q<=YlIr.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Run&_& ->).
change(match eval s Yb4O with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb4R s q r QR)in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YX2 entry mid ev balance(n2w(pair_fee(w2n q)))ret Ev eq_refl Gas Run)as(left&Cell&Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold YlIr;lia]].
Qed.
Lemma YlIt {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->eval charge(Ybb(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb4P,charge)=(None,paid) ->evaluate(length_guard,paid)=(None,at_call) ->entry_call at_call(strlit "bn254_pairing_check")Yb4T pc ls rt ->pc=Yh guestFn_bn254_pairing_check/\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q/\w2n q<=YlIr.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(Yb4U _ _ Guard);subst at_call.
destruct(YlIs _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left&_&_&Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(QaZ.YyI _ _ _ _ E))).
destruct Entry as(vs&Args&Look&_).
change(Yb4T)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition YlIu {F} (s:state 64 F):=exists ev balance q rem,code s=Yi/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord balance) /\ FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\ pair_fee(w2n q)<dimword 64/\w2n balance<=30002500.
Definition YlIv {F} (s:state 64 F):=forall caller,caller_path Y7u Yv4 caller Yl1 s ->exists charge paid,YlIu charge/\evaluate(Yb4P,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition YlIw {F} (s:state 64 F):=exists ev bal,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma YlIx {F} (s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->YlIw s ->YlIw t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ybb in Read|-*;cbn[eval]in Read|-*.
rewrite(YdJ s _ _ _ Ev)in Read;rewrite(YdJ t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YlIy {F} (s caller:state 64 F)n:mapped s ->Yb5X s n ->w2n n<=2^32 ->YlIw s ->caller_path Y7u Yv4 caller Yl1 s ->exists charge paid,YlIu charge/\evaluate(Yb4P,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb5Z _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YlIx s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply Yb5F;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition YlIz {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ memaddrs s(ev+n2w 112)%w/\Yl s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 96)%w/\Yl s msg 96=panSem.Word n/\ memaddrs s(ev+n2w 64)%w/\Yl s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma YlJ0 {F} (s:state 64 F):mapped s ->YlIz s ->YlIv s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(YlIy s caller n M).
- exists msg;split;[exact(Ye4 _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybg st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(Ye4 _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yl s ev 112=panSem.Word msg/\ Yl s msg 96=panSem.Word n/\Yl s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma frame_values_preserved {F} (s t:state 64 F):Yx t=Yx s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yx in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yl in*;rewrite Mem,Gl;auto 8.
Qed.
Theorem YlJ1 {F} (s:state 64 F):mapped s ->frame_values s ->YlIv s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Yb5k _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YQJ s(YfH(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye4 s ev 112 msg Ev DM Msg)as M.
pose proof(YTF _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5k _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YQJ st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybg st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb5X s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybg st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb5Z _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5j charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YlJ0 s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QdaD.
Module QdaE.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QT QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QN QG Qqf QFH QGf QJM Qcf QcF Qxj QDr Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QvP QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QBw Qa6p Qa2j QaA3 QfD QacV Qbp QbH QdaD.
Local Opaque evaluate Yi guestAst.
    Definition blue_pair:=Yh guestFn_pre_bls_pairing.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaF pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(YjR pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykl name,s)=(None,t) ->False.
Proof.
unfold Ykl;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykl name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykl name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Ykl in L;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZJ _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YfU _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZJ _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YfU _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaU pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOR s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOR s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as ->by(rewrite(Qcf.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdaE.
Module QdaF.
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
Import QaR Qe7 QU Qaz QbZ Qap QT QN QmX QaO QJ Qbf QdX QhP Qfb Qpu QbQ Qpn QJB QHI Qik QJh QcW Qbt QQ Qov Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QcJH.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with|Cmp asm.Less(Var Local i) (Var Local n)=>if(framed n p&& (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half))then match framed_stride i p,price p with|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YE(While e p)+(YE(While e p)+b)*hi)|_,_=>None end else None|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Yb7 F YE p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)-> (forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less(Var Local i) (Var Local n)in forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e p)s=Some k ->k<=YE(While e p)+(YE(While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-Yva w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with(m:=YE(While e p)+(YE(While e p)+b)*rank s);[|unfold rank;nia].
refine(Yn7 YE e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u(Map&Sn&Iw& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true)by exact Lt.
rewrite(Yhwo w upper(Iw w Wd)ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(YasX _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Yxd w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YI _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybf _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold Ya in Next;rewrite Next in V;injection V as<-;lia|].
unfold rank;rewrite(Yxd w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Yb7 F YE q k) ->count_quote price l e p=Some c ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _(proj2(flat_inside _ _(range_sound s l K(Var Local i)(ValWord w)Wd)))I).
- pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.
  Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkV0 L m T n)n b[]))l e q) (YkV0 L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Yds F(YaN m) ->List.Forall(row_fine F)T ->YkVD(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkV2 F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkV0 L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkV0 L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
  Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a|Some o=>match YaN(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Yds F(YaN(fst a|+ (strlit f,rc o)))).
{ refine(Ylu(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaN(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
End Sound.
End QdaF.
Module QdaG.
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
Import QaR Qe7 Qaz QbZ QT QN QJ QdX Qfb Qpu QJB QHI Qik QJh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1c Qa1d.
Import lemmas.
Import Qa1y Qj4.
Import SourceSemantics.
Import QN Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdQ6.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition YlJ2(n:N) (x:word 64):Prop:=w2n x<=n \/W<=w2n x+n.
Lemma YlJ3(x:word 64):YlJ2 W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma YlJ4 n m x y:YlJ2 n x ->YlJ2 m y ->YlJ2(n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold YlJ2;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with W in*.
destruct(N.lt_ge_cases(w2n x+w2n y)W).
- rewrite N.mod_small by lia;lia.
- replace(w2n x+w2n y)with((w2n x+w2n y-W)+1*W)by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma YlJ5 n m x y:YlJ2 n x ->YlJ2 m y ->YlJ2(n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt(x-y)%w);change(dimword 64)with W in*;pose proof(Ykx3 x y);unfold YlJ2;lia.
Qed.
Lemma YlJ6(x:word 64):YlJ2 B(word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma YlJ7(x:word 64):YlJ2 B(word_asr x 32).
Proof. unfold YlJ2;rewrite Ykx2;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma YlJ8(x:word 64):YlJ2 B(word_and x(n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma YlJ9(x:word 64):YlJ2(32*B)x ->w2n(word_asr x 32)<33 \/W-33<=w2n(word_asr x 32).
Proof.
unfold YlJ2;rewrite Ykx2;destruct(N.leb_spec 9223372036854775808(w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in*;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QdaG.
Module QdaH.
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
Import ast.
Import QdaG.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->YlJ2(L x)w.
Definition pair_bound(b:binop) (y:exp 64)n m:N:=match b with|Add|Sub=>n+m|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end|_=>W end.
Definition YlJA(b:shift) (y:exp 64):N:=match b,y with|Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W|_,_=>W end.
Fixpoint radius(L:lens) (e:exp 64):N:=match e with|Const w=>w2n w|Var Local x=>L x|Op b[x;y]=>pair_bound b y(radius L x) (radius L y) |Op Add[a;b;c]=>radius L a+(radius L b+radius L c) |Op Add[a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e))) |panLang.Shift b _ y=>YlJA b y|_=>W end.
Lemma YlJB(w:word 64)n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros<-;symmetry;apply n2w_w2n. Qed.
Lemma YlJC {F}(s:state 64 F)L(S:sized s L):forall e w,eval s e=Some(ValWord w)->YlJ2(radius L e)w.
Proof.
fix IH 1;intros e w;destruct e as[w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn[radius];try solve[intros;apply YlJ3].
- cbn[eval];intros[= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply YlJ3].
- destruct l as[|x[|y[|z zs]]].
1,2:destruct b;intros;apply YlJ3.
2:{ destruct zs as[|u[|v[|h hs]]];destruct b;try solve[intros;apply YlJ3].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlJ4 _ _ _ _(IH x a X)(YlJ4 _ _ _ _(IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlJ4 _ _ _ _(IH x a X)(YlJ4 _ _ _ _(IH y b Y)(YlJ4 _ _ _ _(IH z c Z)(YlJ4 _ _ _ _(IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[pair_bound];try solve[intros;apply YlJ3].
+intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-;exact(YlJ4 _ _ _ _(IH x a X)(IH y d Y)).
+intros[= <-];exact(YlJ5 _ _ _ _(IH x a X)(IH y d Y)).
+destruct y;try solve[intros;apply YlJ3].
cbn[eval]in Y;injection Y as ->;destruct(w2n d=?4294967295)eqn:D;[|intros;apply YlJ3].
apply YlJB in D;subst d;intros[= <-];exact(YlJ8 a).
- destruct s0;destruct e2 as[w0| | | | | | | | | | | | | | | ];cbn[YlJA];try solve[intros;apply YlJ3].
all:cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply YlJ3];destruct(w2n w0=?32)eqn:D;try solve[intros;apply YlJ3];apply YlJB in D;subst w0;intros[= <-];first[exact(YlJ6 a)|exact(YlJ7 a)].
Qed.
End QdaH.
Module QdaI.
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
Import Qb4 QaR Qe7 Qaz QbZ Qap QT QN QQ QJ Qbf QdX Qfb Qpu QJB QHI Qik QJh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1c Qa1d.
Import lemmas.
Import Qa1y Qj4.
Import SourceSemantics.
Import QN Qa2s Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdaG QdaH Qmv.
Local Abbreviation W64:= (18446744073709551616%N).
Definition update(L:lens)x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma YlJD {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized(set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros[= ->];exact(YlJC s L S e w E)|apply S].
Qed.
Fixpoint sweep depth(L:lens)(p:prog 64):option lens:=match depth with|O=>Some L|S d=>match p with|Dec x _ e q|Seq(Assign Local x e)q=>sweep d(update L x e)q|_=>None end end.
Definition col:=strlit "col".
Definition YlJE d:=match sweep(Nat.pred(YaWd(Yh d)))unknown(Yh d)with|Some L=>L col|None=>W64 end.
Example cols_ok:(YlJE guestFn_p256_fp_mul<=?32*4294967296)&&(YlJE guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJF {F} c: @Yds F c ->forall depth p n L R,prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m, (forall s:state 64 F,mapped s->sized s R->Qb4.Ybr s(suffix_at depth p)m)->forall s:state 64 F,mapped s->sized s L->Qb4.Ybr s p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as<-;injection U as<-;exact(tail st M S0). }
destruct p;cbn[sweep]in U;try discriminate U;cbn[prefix_price]in Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as<-.
intros r t k E ok W.
eapply N.le_trans;[apply(Ypt m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail(set_var m0 v st)M(YlJD st L m0 e v S0 V)o u h).
- destruct(Ydp c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:J;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as<-.
intros r t k E good W.
rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[z|]u]eqn:D;rewrite<-?YaR in W;destruct(YaB YE p1 st)as[j Y];rewrite Y in W.
+injection E as<- <-;pose proof(Yeg c env _ _ A st _ _ _ M D good Y);injection W as<-;change(1+j<=1+(a+b)+m);lia.
+destruct(YaB YE p2 u)as[h H];rewrite H in W.
pose proof(Yeg c env _ _ A st _ _ _ M D ltac:(discriminate)Y)as LJ.
pose proof(YI _ _ _ _ D M)as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_|Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as<-.
pose proof(IH p2 b _ _ J U m tail _ Mu(YlJD st L _ _ _ S0 V)_ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b)+m);lia.
Qed.
End QdaI.
Module QdaJ.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QJ Qbf QdX Qfb Qpu QJB QHI Qik QJh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26.
Import lemmas.
Import Qa1y Qa26 Qj4 Qft QU.
Import SourceSemantics.
Import QN Qa5G Qa5J Qbt Qa2s Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdJc QdaG QdaH QqJ.
Local Abbreviation W64:= (18446744073709551616%N).
Import QdaI.
Definition low_carry(w:word 64):Prop:=w2n w<33.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Yb7 F YE(YHf true)p1 ->@Yb7 F YE(YHf false)p2 ->@Yb7 F YE rest p3 ->mapped s ->Yi0 s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->let L1:=While(YZy true) (YHf true)in let L2:=While(YZy false) (YHf false)in let q:=Seq L1(Seq L2 rest)in forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YE q s=Some k ->k<=2+(YE L1+(YE L1+p1)*carry_rounds)+(YE L2+(YE L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YE L1 s=Some j ->j<=YE L1+(YE L1+p1)*carry_rounds/\ (r1=None ->mapped u/\exists a' b' c' d' w',Yi0 u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(YkXn s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y7A true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y7A true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y7A,carry_rounds,YaQC;destruct(_<? _);lia).
split;[pose proof(YkXm true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(YkXp true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(YkXn u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y7A,debt in Le;change radix with(2^64)in Le;unfold YaQC in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite YaR in W1;cbn[work_layer]in W1;unfold Yan in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite YaR in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?YaR in W;destruct(YaB YE L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaB YE(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite YaR in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YE L2+(YE L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(QqJ.YGr L2 rest(YE L2+(YE L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y7A false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y7A false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y7A,carry_rounds,YaQD;destruct(_<? _);lia).
pose proof(YkXm false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(YE(While(YZy true) (YHf true))+(YE(While(YZy true) (YHf true))+p1)*carry_rounds)
+(YE(While(YZy false) (YHf false))+(YE(While(YZy false) (YHf false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Yb7 F YE(YHf true)p1 ->@Yb7 F YE(YHf false)p2 ->@Yb7 F YE rest p3 ->forall(s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->YlJ2(32*4294967296)w)->Qb4.Ybr s(YkXq es rest) (YkXr es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold YkXq in E,W;set(q:=Seq(While(YZy true) (YHf true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yht(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YE A s=Some x/\x=YE A)by(destruct(YaB YE A s)as[x X];exists x;split;[exact X|];rewrite YaR in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite YaR in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaB YE D u)as[d Hd];assert(Kj:k=1+(YE A+d)).
{ pose proof Hd as Hd';rewrite YaR in Hd';rewrite X' in W;assert(Ww:YiK(YE(Seq A D)) (YnW(Some(YE A)) (work_layer YE(source_work YE)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YE D+loops_cost p1 p2 p3);[|change(YkXr es rest)with(1+YE A+YE D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply Qfb.paid_eq in Hd;change(YE(Dec r_key Yht(panLang.RStruct es)q))with(YE D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yht=shape_of v))eqn:Sv;[|injection E as<- <-;apply Qfb.paid_eq in Hd;change(YE(Dec r_key Yht(panLang.RStruct es)q))with(YE D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(Qh0.YFP v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,Qft.quad a b c d0))u)with(set_var r_key(Qft.quad a b c d0)u)in E,Hd;destruct(evaluate(q,set_var r_key(Qft.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaB YE q(set_var r_key(Qft.quad a b c d0)u))as[h Hh].
assert(Kh:d=YE D+h)by(pose proof Hh as Hh';rewrite YaR in Hh';rewrite Hh' in Hd;apply Qfb.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(YlJ9 w(Cols w Col))o z h Eq Nt Hh).
- exact Mu.
- unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(YiK(YE(Seq A D)) (Some(YE A))=Some k)in W;change(YkXr es rest)with(1+YE A+YE D);assert(Kk:k=1+YE A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWd(Yh d))) (Yh d),Ydp c(YHf true),Ydp c(YHf false),Ydp c(YkXu d)with|Some a,Some p1,Some p2,Some p3=>Some(a+(YkXr(YkXt d) (YkXu d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Yds F c ->YkXs d=YkXq(YkXt d) (YkXu d) ->YlJE d<=32*4294967296->carry_quote c d=Some n ->@Yb7 F YE(Yh d)n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(Ydp c(YHf true))as[p1|]eqn:Q1;[|discriminate];destruct(Ydp c(YHf false))as[p2|]eqn:Q2;[|discriminate];destruct(Ydp c(YkXu d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
unfold YlJE in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(YlJF c Env _ _ _ _ _ A U _ _ s M(fun x w H=>YlJ3 w)r t k).
change(suffix_at(Nat.pred(YaWd(Yh d))) (Yh d))with(YkXs d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3(@Yeg F c Env _ _ Q1) (@Yeg F c Env _ _ Q2) (@Yeg F c Env _ _ Q3)st Ms).
intros w H;pose proof(S col w H);unfold YlJ2 in*;lia.
Qed.
End QdaJ.
Module QdaK.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbQ QdX Qfb QxI Qik Qga Qoe QmW.
Open Scope N_scope.
Import Qa5K QdJc Qlx QdaI QdaJ.
Definition YlJG d:=match QdaJ.carry_quote(YaN Yaqn)d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in YlJG guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in YlJG guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::YkYV.
Lemma YlJH F:List.Forall(@YPX F)repriced.
Proof.
destruct(proj1(andb_true_iff _ _)cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|].
exact(QdaJ.carry_quote_sound F _ _ cmul YkY2 YkXv M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(YkYZ F)].
refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|].
exact(QdaJ.carry_quote_sound F _ _ csqr YkY2 YkXw S ltac:(vm_compute;reflexivity)).
Qed.
Definition YlJI:state2:=List.fold_left(YkWM trial_text) [Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")] (YkW2 repriced,sharp_rows).
Lemma YlJJ F:good F YlJI.
Proof.
unfold YlJI;apply(YkWO F _ _ _(trial_text_ok F));split;[exact(YkW4 _(YlJH F))|exact(YP8 F)].
Qed.
Eval vm_compute in(YaN(fst YlJI) (strlit "p256_verify")).
End QdaK.
Module QdaL.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QPf QPe Qa2Z Qa2d Qa2u QbQ Qap Qbt QqJ Qb4 QU Qa9Z Qa9i Qa3c Qa3W.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QPe QPf QJ Qa3b Qa2u QbQ Qa3d Qa3W Qbt Qaz Qap QQ QaM Qa68.
Import extra.
Import Qa69 Qa3W Qa3b Qa2Z Qa2d Qa6C Qa2Y Qj4 Qa6.
Import lemmas.
Import alignment.
Import Qa6b Qa6Y Qbo Qa6B QbZ Qa9l Qa9c Qa9k Qa6d Qa6e Qa6S QGg QS4.
Import Parameters SourceSemantics.
Import QfA QaJJ Quc QaJL QaJK QaJM.
Import Base Classical.
Import words alignment.
Import list.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QQ Qbt QfA QdX Qs1.
Import QdJG Qs1 QdIj QbQ Qfb.
Import QbQ Qa5U QdJH Qik Qbo Qa69 Qa3d Qa68 Qa6B Qa6d QS4 QdJW Qa3b.
Open Scope N_scope.
Local Opaque evaluate source_work.
  Definition YlJK:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition YlJL:state2:=List.fold_left(take trial_text)YlJK YkXB.
Definition YlJM:N:=586759.
Example rotate_checked:option_map rc(plan_price trial_text YlJL 420 YajK[])=Some YlJM.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJN F:good F YlJL.
Proof. unfold YlJL;apply(plan_good F trial_text(trial_text_ok F));exact(YkXD F). Qed.
Lemma YlJO {F} (st:state2)n p c:good F st ->option_map rc(plan_price trial_text st n p[])=Some c ->@Yb7 F YE p c.
Proof.
intros[Env All]B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p[])as[o|]eqn:B;[|discriminate B0];injection B0 as<-.
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YlJP {F}:@Yb7 F YE YajK YlJM.
Proof. exact(YlJO YlJL 420 YajK YlJM(YlJN F)rotate_checked). Qed.
Local Opaque YlJM.
Definition YlJQ:N:=1+(913789+YlJM).
Definition YlJR:N:=1000+YlJQ.
Theorem YlJS {F} (s:state 64 F)a b qb n lead inv v:n<13 ->YaUF lead inv ->YBw a b ->YBw qb a ->YBw qb b ->YbPL s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->Y1j s a 13 v ->Qb4.Ybr s YL6 YlJQ.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(YajQ s a v Slot Cert)as[fuel Index].
apply(YGr(panLang.While YSI division_iteration)YajK 913789 YlJM s(proj1 Ctx)).
- exact(YbPn s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YlJP F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YlJT:=YE YOt+(YE YOt+(before+YlJR))*14.
Hypothesis Before:@Yb7 F YE(before_mark Yazs YFn)before.
Hypothesis Finish:@Yb7 F YE Yb4C finish.
Hypothesis Start:@Yb7 F YE(before_mark Yb4A Qa6B.inverse_body)start.
Local Opaque YFn YL6 YaN YyT source_work evaluate.
Lemma YlJU(s t:state 64 F)r k:mapped s ->YbPT s ->evaluate(YFn,s)=(r,t) ->r<>Some TimeOut ->source_work YE YFn s=Some k ->k<=before+YlJR.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3w _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YlJR,YlJQ in*;lia.
- destruct(Yb3v _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaB YE YL6 u)as(j&J).
destruct(Yaoc _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbPU _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YlJS u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YlJR,YlJQ in*;lia.
Qed.
Lemma YlJV(s t:state 64 F)r k:mapped s ->YbPv s ->evaluate(YOt,s)=(r,t) ->r<>Some TimeOut ->source_work YE YOt s=Some k ->k<=YlJT.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPv st/\n=1+YYe st).
assert(B:k<=YE YOt+(YE YOt+(before+YlJR))*(1+YYe s)).
{ eapply(Yn7 YE Yazo YFn inv(before+YlJR));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcAZ _ _ _ _ _ _ _ Init)as At.
assert(A:YbPT(dec_clock st))by(apply YbPw;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YlJU(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb0X _ _ _ Run)].
exists(1+YYe u);split.
- pose proof(YbPt(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YYe(dec_clock st)=YYe st).
{ unfold YYe;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply Yaiz;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YI _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPy(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YlJT;pose proof(Yazq s);nia.
Qed.
Local Opaque YOt Yb4C.
Lemma YlJW(s t:state 64 F)r k:mapped s ->YbPv s ->evaluate(Yb4B,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb4B s=Some k ->k<=1+YlJT+finish.
Proof.
intros M I E NT W;rewrite Yb4D in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W.
destruct(evaluate(YOt,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaB YE YOt s)as(j&J).
pose proof(YlJV _ _ _ _ M I Loop NT J);rewrite<-!YaR,J in W;injection W as<-;change(1+j<=1+YlJT+finish);lia.
- destruct(YaB YE YOt s)as(j&J).
pose proof(YlJV _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaB YE Yb4C mid)as(h&H).
pose proof(Finish mid r t h(YI _ _ _ _ Loop M)E NT H).
rewrite<-!YaR,J,H in W;injection W as<-;change(1+(j+h)<=1+YlJT+finish);lia.
Qed.
Theorem YlJX(s t:state 64 F)r k:mapped s ->YcAc s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE Qa6B.inverse_body s=Some k ->k+1<=start+(1+YlJT+finish).
Proof.
intros M Init E NT W;exact(Yb49 _ _ _ _ start(1+YlJT+finish)s r t k Yb4E Start ltac:(lia) (fun u P Mu r' t' j=>YlJW u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YlJY(s t:state 64 F)r k:mapped s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE Qa6B.inverse_body s=Some k ->k+1<=start+(1+YlJT+finish).
Proof.
intros M E NT W;apply(YlJX s t r k M);try assumption.
intros u Path;destruct(YcAk s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YSs List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbQ1 st u hp Map Ptr Init)as Dom.
assert(Space:Yb3Q hp).
{ split;[exact(proj1(YCD _ Dom))|split;[rewrite(YcAm hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YJ6 hp Dom)]]. }
refine(YcAe u hp _ Space(Yb4I st u hp(YcAo st hp ls Dom Loc)Init)).
exact(Qac.path_mapped _ _ _ _ Map(YMS _ _ _ _ _ Init _ _(reached_root Yb3T st))).
Qed.
End Sharp.
Definition YlJZ:N:=Eval vm_compute in start_price+(1+YlJT before_price+finish_price).
Print YlJZ.
Section Sound.
Context {F:Type}.
Local Opaque YK1 YaN YkXB.
Theorem YlJa:@Yb7 F YE(Yh guestFn_fq12_inv)YlJZ.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YlJY before_price finish_price start_price(YkXF _ _ _ A) (YkXF _ _ _ C) (YkXF _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YlJT before_price+finish_price))with YlJZ in L;lia.
Qed.
End Sound.
End QdaL.
Module QdaM.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbf QbQ Qpn QdX Qfb QHI Qzr QdaL.
Open Scope N_scope.
  Definition YRI:=YkW5|+ (strlit "fq12_inv",YlJZ).
Lemma YlJb {F}:@Yds F(YaN YRI).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(Ylu _ _ _ _ _ _ YkW6 D YlJa).
Qed.
Definition YlJc:list row:=Eval vm_compute in List.fold_left(more_rows YRI)YkW7([]:list row).
Lemma few_computed:list_eqb YkWA(List.fold_left(more_rows YRI)YkW7[])YlJc=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlJd:List.fold_left(more_rows YRI)YkW7[]=YlJc.
Proof. exact(YkWC _ row_same _ _ few_computed). Qed.
Theorem YlJe {F}:List.Forall(row_fine F)YlJc.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkWG YRI YkW7 YlJb[] (List.Forall_nil _))_ YlJd). Qed.
End QdaM.
Module QdaN.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaz QbZ Qap QT QN QQ.
Open Scope N_scope.
Import Qb4 Qbf QJ Qrv Qa6g QS4 Qa6h Qa2u QaM QbQ Qa6o Qa6p QU QHI QdX Qfb.
Local Opaque evaluate Yi source_work.
Import QdaD QdaM.
  Definition few_pairs:renv:=[(strlit "n_pairs",(0,YlIr))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price YRI YlJc 6000 Yb4W few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Yds F(YaN m) ->List.Forall(row_fine F)T ->match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->Ybr s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque YRI YlJc body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlIr ->Ybr s Yb4W few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(Ydr x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known YRI YlJc 6000 Yb4W few_pairs few_check_price s YlJb YlJe few_computed M K).
Qed.
Definition few_wrapper_price:N:=YKa+YE Yv4+few_check_price+Yb5f.
Theorem few_wrapper_work {F} root(start s:state 64 F):reached root start Yl1 s ->mapped s ->YlIv s ->Ybr s Yl1 few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YE Yv4+(few_check_price+Yb5f)).
assert(Suffix:forall u,caller_path Y7u Yv4 u Yl1 s ->mapped u ->Ybr u Yv4 suffix).
{ intros u Path Mu.
pose proof(YMS _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb4T YGT) (YE Yv4+(few_check_price+Yb5f))).
apply(Yb5d _ _ _ _ _ few_check_price Yb5f _ Mu).
- intros body ls rt Entry.
destruct(YlIt _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@Yeg F _ YY2 _ _ post_price). }
pose proof(Yb49 _ _ _ _ YKa suffix s r t k checker_cut(@Yeg F _ YY2 _ _ prefix_price)ltac:(unfold suffix,Yb5f;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start Yl1 s ->mapped s ->frame_values s ->Ybr s Yl1 few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(YlJ1 s M V)). Qed.
End QdaN.
Module QdaO.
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
Import QgV Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork.
Import QBS.
Import QiX QdX QC2 Qga QcM.
Import words.
Import QDf Qrk QdM8 Qik QdJH QdMC.
  Import QdaC QdaE QdaF QnZ Qoe QdJS QaM Qa69 Qbo Qa6Y.
Definition fee_rate:N:=450000000000000.
Definition pair_plan:=QdaF.take_cost trial_text(YDl,YEs) (Row 400 "bls_pairing_exec" [top;(0,11184810);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdaF.cost_good F trial_text(trial_text_ok F)).
split;[exact YNo|exact YOl].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,11184810))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YDl YEs 400(before_mark charge_cut blue_pair) [].
Import QdaN.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbt.Yb7 F YE(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YDl YEs 400(before_mark charge_cut blue_pair) []2329 s YNo YOl front_ok M(knows_none F s)r t k).
Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->knows s at_k->Yd8 fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YNo|exact YOl]. }
exact(Y4X fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
Qed.
End QdaO.
Module QdaP.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.
Import Qa6j.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb5D a j r in if v<? d then prefix_division a j q v else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb5E a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb5D;nia).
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
exists(2*hi+1);repeat split;try assumption;unfold v,Yb5D in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QdaP.
Module QdaQ.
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
Import Qje Qa6j QT QU Qa1b QbB Qa0h QFt.
Open Scope N_scope.
Import Qa6k QaZ.
Local Opaque evaluate.
Import QdaP.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<384 ->eval s Yb5H=Some(ValWord(n2w(Yb5D(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb5L _ _ _ A I Small)as Bit.
unfold Yb5H;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLR;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb5J,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya2 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcZ _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya2 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcZ _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb5H=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb5D(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb5D;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb5I,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb5I evaluate_body eval QFt.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya2 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcZ _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QFt.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcZ _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4m=Some val)in V.
rewrite(Yb5N y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4q;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End QdaQ.
Module QdaR.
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
Import Qje Qa6j QT QU QBL QFt.
Open Scope N_scope.
Import Qa6k Qa6l QhR Qa1.
Local Opaque evaluate.
Import Qa6m QdaP QdaQ.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb5K,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb5K evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2O eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb5J,dec_clock s))as[res u]eqn:Body.
destruct(Yb4u Yb5J eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb5P,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb5K Yb5O,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb5K,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YOe(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb5K eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb5O evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb5Q,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5Q Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb5R s)in E.
change Yb5R with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb5P,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb5P,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End QdaR.
Module QdaS.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QaM.
Import extra.
Import Qa3W QcZ Qa2Y Qj4 Qa6.
Import lemmas.
Import Qa6.
Import alignment.
Import Qrl Qbb Qa5B Qa2j.
Import QaM QJ QN.
Import Qa6m QU QT Qaj QcZ.
Import Classical.
Import Base Classical.
Import QbZ QT QN QJ QaM Qa2j Qa5o Qa5B QU Qa5n Qn8.
Import Qao Qmk MessageFields.
Import panSem.
Import QN QT QU Qaj QaM QJ Qn8.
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
Import Qa6m QU QT.
Import extra.
Import QdaR Qfb QdX QcZ.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj QcZ.
Lemma division_preserves_frame {F} (s t:state 64 F)r:code s=Yi ->Ya s(strlit "b")(n2w 384) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb5Q,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5Q Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Ygp no_reads YhH(Seq Yb5R Yb5P)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:code s=Yi ->Ya s(strlit "n")n ->entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=QdaR.quotient_result 384 n/\Yx mid=Yx s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.
Lemma YlJf {F} mark target(u s:state 64 F)e f a q:mark(Seq(If e(Raise f a)panLang.Skip)q)=false ->caller_path mark target u(Seq(If e(Raise f a)panLang.Skip)q)s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run; [destruct(FLOOKUP(eshapes s)f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as<-;assumption]end.
Qed.
End QdaS.
Module QdaT.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaM.
Import extra.
Import Qa3W Qa2Y Qj4 Qa6.
Import lemmas.
Import Qa6.
Import alignment.
Import Qrl Qbb Qa5B Qa2j.
Import QaM QJ Qam QN.
Import Qa6m QU QT QQ Qaj.
Import Classical.
Import Base Classical.
Import QbZ QT QN QQ QJ QaM Qa2j Qa5o Qa5B QU Qa5n Qn8.
Import Qc2 Qao Qmk QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaM QJ Qn8 Qc2 Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdaO QdaE QdaS QdaD Qfb QdX QdaR.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ knows caller at_k.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5k _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YQJ s(YfH(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye4 s ev 112 msg Ev DM Msg)as M.
pose proof(YTF _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5k _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YQJ st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybg st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybg st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YTF _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJf _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb5Y _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdaS.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJf _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YTF _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Ydr x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdaT.
Module QdaU.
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
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ Qc6 QBk QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork.
Import QBS.
Import QiX QdX QC2 Qga QcM.
Import words.
Import QDf Qrk Qik QdJH Qa6p.
  Import QdaC QdaE Qoe QS4 QaM Qbo Qa6Y QdaT QdaO QdaD QbZ Qaz.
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
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yd8 fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3w _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(Yz9 fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaB YE charge_tail u)as(j&J).
destruct(Yaoc _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YMS _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qc6.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdaU.
Module QdaV.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qkw Qmi Qfb FrameIterationWork.
Import QBS.
Import QiX Qlx QdX QC2 Qga QcM.
Import words.
Import QDf Qrk QdM8 QdJS Qik QdJH Qa6g Qa6p QdaB QdMC.
  Import QdaU QdaE QdaO QdaK.
Definition lean_rate:N:=450000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YvU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YBe root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbW Ye6)sharp_rows.
Definition curves:rows_fun:=known YDl YEs.
Definition digits:rows_fun:=least base_rows(known(fst YYi) (snd YYi)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(Y4X lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n) ->Ycf lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycf lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbP:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbP:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YdY(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YdY(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YdY(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlJI)(snd YlJI)).
Lemma check_p256:YdY(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YdY(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YdY(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YdY(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:YdY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Hypothesis Given:List.Forall(Ya0 root start)Ye6.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yh9 root start Ye6 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YDl YEs YNo YOl)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YYi).
{ exact(YlIq F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=forall s,reached root start blue_pair s->mapped s->QdaD.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Ycf lean_rate root start)grown_rows.
Proof.
intro Blue;unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Yel _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Yel _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Yel _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(Yel _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlJJ F))(proj2(YlJJ F))).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Yel _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Yel _ _ check_g2)).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Yel _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycf lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ybv lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start Yl1 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ybv lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (Yel _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yz9 lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdaV.
Module QdaW.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QtB QdaV.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Lemma pre_entry {F} root(start:state 64 F)n:Ybv lean_rate root start run_body n ->Ycf lean_rate root start(Yd2 n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QxI.run_decl)). subst body.
exact(P s R M H).
Qed.
End QdaW.
Module QdaX.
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
Import QgV Qaz QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QaR QbZ.
Import QJ.
Import QkI Qkw Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import Qrk Qik QdJH Qa6g Qa6p QdMC QdaC QdaD QdaN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbP:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body.
Lemma few_computed:YdY(walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body)few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya0 root start)Ye6.
Definition pairs_funded:Prop:=forall s,reached root start Yl1 s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->Ybv lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _(List.Forall_cons _ _(grown_hold root start Given)) (Yel _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yz9 lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdaX.
Module QdaY.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QT QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QN QG Qqf QFH QGf QJM Qcf QcF Qxj QDr Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QvP QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QBw Qa6g Qa6p Qa2j QaA3 QfD QacV Qbp QbH QdaD.
Local Opaque evaluate Yi guestAst.
    Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark Yl1=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaF pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s Yl1 e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(YjR pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykl name,s)=(None,t) ->False.
Proof.
unfold Ykl;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykl name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykl name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Ykl in L;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZJ _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YfU _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZJ _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YfU _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match Yl1 with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached Yl1 s Yl1 e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct Yl1 eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaU pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOR s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOR s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=Yl1)as ->by(rewrite(Qcf.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdaY.
Module QdaZ.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qbc QaU QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QN QG QFH QGf QJM Qag Qcf QcF Qxj QDr Qaf Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT Qav QdC Qaf Qaq QJ QN.
Import QBw Qa2j QaA3 QacV.
Local Opaque evaluate Yi guestAst.
Import QdaY QjX Qjz QaU QacV Qbc QdaD.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example YkhB:forallb(YaF run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkhB as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdD _(@Yb3 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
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
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOR)as ->by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yl in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yh3 entry prologue p ->Yj p=Yj entry ->pairs_ok prologue p) ->pairs_ok Yh3 entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yh3 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcf.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdaZ.
Module Qdaa.
Import byte.
Import QFW Qaj QlN QD5 Qqd Qq5 QpN Qdu QdC Qlf QjE Qau QBp Qcl Qc5 QgM Qju QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QcQ QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qaa Qao Qbj QaG Qah QQ Qac QxL Qai QJ Qab QzS QY QN Qdf QG Qae Qba QFH QGf QJM Qag Qcf QcF Qxj Qb3 QDr Qhh QzQ Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT Qar QbM.
Import QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdC Qaj Qaq QJ QN.
Import QBw Qa2j QacV.
Local Opaque evaluate Yi guestAst.
Import QdaY Qjz QacV Qaj.
Local Opaque evaluate Yi guestAst.
Import QdaZ QYK Qbg6 Qbg7 Q3c Q1c QdA.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yh3 entry ->late_run lower Yh3 entry ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YzI entry child cr msg ->reached Yh3 entry prologue en ->Yj en=Yj entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yh3,entry)))).
{ destruct(evaluate(Yh3,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y2p input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhw en child(cr+n2w 103)%w).
{ apply(Yuy entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhw x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuy en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYX input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfRX input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfj z Yh3 entry/\reached Yh3 entry prologue p/\Yj p=Yj entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w/\ Yl p child 64=Yl z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfj z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfj z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yh3)by(rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
  assert(Gas:Yl x child 64=Yl z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq6 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHC op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybt op m 120)Open)as Length.
destruct(YaxE op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybt op m 120)Length(Ybt op m 40)(Ybt op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl at 1;rewrite Keep.
- change(Yl opened child 64=Yl z m 40);rewrite G64,<-(Ybt op m 40);unfold Yl;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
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
+apply(Yuy x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yl at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yfj z ->late_run lower Yfj z ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Yct bs tx msg fence first z sender ->Yct bs tx msg fence first z recipient ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfj z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yef z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfc z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yda cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YIX cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yef p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Yct bs tx msg fence first z key ->Yct bs tx msg fence first entry key).
{ intros key K0;apply(YgL p entry);[intros Ow;apply YhO;exact(eq_sym Ep)|exact(YgL z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yl;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End Qdaa.
Module Qdab.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qlf QjE Qau QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaf Qaq SiteTracker Qpf Qs5 QzY QCT.
Import Qar QvP QKO QgO Qh6 QJI.
Import QtG QaM MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QIV QD4 QIQ QKZ Qbj Qah QbM Qac QxL Qai QJ Qab QzS QY Qdf QG Qba.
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
Import Qao QQ Qaa QKI Qpm QmO Qk5 QaO Qk9 Qn2 Qkm QjN Quc Qsu QsO QCA QzQ QJL QBw.
Import Quc Qsu QsO QCA QzQ QJL QTT QdNJ QbtK QbtJ Qa59 QBw Qyb QdaY QdaZ Qdaa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=QtG.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybl s c x ->YN c(strlit "start_child")a ->exists v,reached Ybl s message_site v/\lreach message_site v c x/\YCe call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in L;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF7(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(YmH _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmH _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YTn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWZ(snd YyH))u c x)in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N1)|].
destruct(YapY _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybl s(snd YyH)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmH _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YF7=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YF7 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yl x m 40=panSem.Word g0/\Yl x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold QtG.child_msg_site,Ybl in L;rewrite YapW in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSx en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh94 v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YkmM v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh93 en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YapT en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfj(YiP e) ->pairs_ok Yfj(YiP e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yu8 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yapb e K))in Run;injection Run as<-.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybl g Yfj z ->generic_open g z m ev rec ->Yl z m 40=panSem.Word gas ->Yl z m 96=panSem.Word size ->pairs_ok Yfj z) ->pairs_ok Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybl g(proj1 M)ltac:(vm_compute;reflexivity)_).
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
pose proof(reached_trans _ _ _ _ _ _ Rv(YbD _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YiP e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YiP e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YiP e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJ6;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDc g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLn;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl g ->late_run lower Ybl g ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yda cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybl g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgL g z _ _ _ _ _ sender Pass Sender)(YgL g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qdab.
Module Qdac.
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
Import QuQ QE5 QFZ QFy QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qfo QcVu QyJ Qs5 QZO Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM Qyp QFa QI2 QZ QU QcMT Qfs Qpx QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QbW Qa4 Qao Qbq QaR QaH Qac Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QjB QT QvL Qsp.
Import QwV Qv6.
Import QdA Qas FrameIterationWork QQ Qbz Qiv QJ Qab Qwk Qsc QfY Qfp QpV QN QG.
Import Qaf Qaq QzU QcOF QzS Q2E SiteTracker QcF QdMd QdMg QdMp Qlm Qh6.
Import QdMa QdMx QdNH QdNI QUr Qlf QEE QFE QjN QeL Qt3 QyE QNi QBw QacV Qaj Qbsv Qem QrP QCI Qkm Qbsw QaM QbE Qar Qa3 Qf3 Qkp QvP QAY QdNO.
Open Scope N_scope.
Import ListNotations.
Import Qbsw QuQ Qrg QcVa Qly QHV QcYi QcYg QcYk QcYp Qbt8 QSZ QdNQ QdNR.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:Yj h=Yj s ->YaC s ev rec ->Yae s ev ->YZ s ->YdK s ev ->YmP s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YIY s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yj h=Yj s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybn,Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->YdK s ev ->spendable s ev<=30000002 ->YidT h(Yax op)ev rec -> (forall o node a0,YN node(strlit "get_account")a0 ->Y9s(YeI op)h o ev rec node(strlit "get_account")a0) ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Ykmh op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Ykmj op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Ykmf pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path Yb5 tgt v(Yh(Yax op))h).
{ replace Yb5 with(YkmX op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Yidc s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhy i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->mapped s ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->YdK s ev ->spendable s ev<=30000002 ->YidK h(Yax op)ev rec ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Ykmh op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Ykmj op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Ykmf pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path YgC(Y6Q(Yh(Yax op)))x(Yh(Yax op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(Yklh d)as(Cut&N1&Free&_).
destruct(cut_state(Ylk[strlit "generic_call"])YgC ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yax(quiet_op d)))_ h c x Cut Free(Yu8[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(Ygc _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(YfU _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Yun(request_site(YP1(Yh(Yax op))))y(Yh(Yax op))h ->YmP s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YidO s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(YkmT start s h x op ev rec gas Op M At Fr Gap Before Start Fx)as Paid.
exists(Yhy i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End Qdac.
Module Qdad.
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
Import QE5 Qb0 QFZ QFy Qnl Qba Qhv QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qbj Qfo QcVu QyJ Qs5 Qk5 QZO Quz Qkp QaM Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE Qbo QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM QgL Qyp QFa QI2 QU QcMT Qfs Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QnK QbW Qa4 Qao QaG QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QY QjB QT QvL Qsp QfJ.
Import QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QN QG QdS Qar.
Import QzU Qqh QcOF QzS Q2E Qay SiteTracker QcF QdMd QdMg QdMp Qlm QgO Qh6.
Import QbK QdMa QdMx QdNH QdNI Qdf QUr Qlf QEE Qkm QjN QeL Qs6 Qt3 QyE QNi.
Open Scope N_scope.
Import ListNotations.
Import QWC QcYs QcYk Qem Qf3 QAY QdaY Qdac.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yae s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YBS s tx ->YdK s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybl g ->(forall r t,evaluate(Ybl,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybl g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YIJ cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yidf input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiVI o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybl en)by exact(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb5(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaI;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeB s h1 ev rec MG1 Ex)Before After(Yee s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y0W s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YkmH input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yklp cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YkmI input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YUw h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Yct bs tx msg fence first pre addr ->Yct bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeB pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaI;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YuB cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdad.
Module Qdae.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Import Qem Qf3 QQB QdaY Qdab Qdad.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->pairs_ok(Yh(Yax op))h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnZ s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykln s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnZ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaL _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdae.
Module Qdaf.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu QdC Qlf QjE Qau QG7 QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QbK QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QKz QJM QcF Qxj QDr.
Import SiteTracker Qpf Qs5 QzY QCT.
Import Qar QKO Qh6.
Import QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QIV QD4 QIQ QKZ QbM QxL QJ Qab QzS Qba.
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
Import Qao QQ Qaa Qk5 Qkm QjN QzQ Qhh Qqp Qjr QBw.
Import QzQ Qhh Qqp Qjr QTT QdNV Qdab QBw Qyb QdaY QdaZ Qdaa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiQ en msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YhrT en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Ykmm en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiQ z m ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yfzh p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymv g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdaf.
Module Qdag.
Import byte.
Import QFW QD5 QpN Qdu QBp QwY Qbs QHh QHj QEk QH6 QzU Qmq QKr QKs QKj QKt QFH QGf QJM Qxj QDr Qaq Qpf Qs5 QzY.
Import QCT QKO MessageFields.
Import Qa6 QFV Qyp QKp QGM Qy3 QIV QD4 QIQ QKZ QxL QzS QKI QjN Qqp QTT QiP QLT QaM Qgn Qss QE5 QEE Qfo Qpx QFZ QyJ QFy Qk5.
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
Import Qqd Qq5 QlN Qsl Qsk Qr2 Qsm QvL Qsp QwV Qse QoM QlH QoJ Qrr QoV Qq8 QoQ Qaj QqQ Qok Qlr Qnt QhQ Qha QoF Qrb Qp1 QjB Qqn QpH Qq3 Qou QnY QoI Qo1 Qrz Qjw Qao.
Import SiteTracker QdL Qcu QaX.
Import Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn QT Qag Qcf QiS Qjf Qn3 QmG Qol QbJ QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qtf Qfa Qmx QcF Qlm.
Import QvD QwK QwF IRBackCapBuilderShift.
Import QgO Qh6 Qv6 QdA Qas.
Import QaF FrameIterationWork Qah QQ Qbz Qiv Qai.
Import QJ Qab Qwk Qsc QfY Qfp QpV QN QG Qlf Qau Qvv QjE Qt3 QPc QEZ Qly Qck Qkl QbW Qkm.
Import QBw Qyb.
Open Scope N_scope.
Import ListNotations.
Import QSZ QdaY Qdaf Qdac.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeB x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfq h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yklh b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybl)as ->.
{ rewrite(Qcf.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybl g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybl,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywc input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydw(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymv g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdE4(quiet_op b)y vs Ybl ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeV input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdag.
Module Qdah.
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
Import Qqd QdA Qh2 QbW QdU Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qh2 Qhn.
Import QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr QY Qnw Qaw QbW QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Import Qem Qf3 QQB QdaY Qdab Qdad QaF QcYh QSZ Qdac Qdag.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yj h=Yj s ->pairs_ok(Yh(Yax(quiet_op b)))h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(YeB x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(YidN input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdah.
Module Qdai.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qlf QjE Qau QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaq SiteTracker Qpf Qs5 QzY QCT.
Import Qar QvP QKO Qh6.
Import QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ Qky QIV QD4 QIQ QKZ QbM Qac QxL Qai QJ Qab QzS QY QG.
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
Import Qao QQ QKI Qn2 Qkm QjN QBw.
Import QTT QBw Qyb QdaY QdaZ Qdaa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ QiP QfT QlJ Qbo Qav Qci Qky Qyp QKp QvP QdMa Qdab QdNZ.
  Local Abbreviation creation_calls:=(Ylk[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]Yc4=Some Y7F/\ excludes_site(Ylk[strlit "start_child"])(fun _=>true)(before_mark message_mark Yc4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaF message_mark YmW)(functions guestAst)=true/\ forallb(YaF message_mark YjX)(functions guestAst)=true/\excludes_site message_mark YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbU g c x ->YN c(strlit "start_child")args ->exists m,reached YbU g Yc4 m/\lreach Yc4 m c x.
Proof.
intros L Here.
pose proof(Yu8[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yu8[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbU gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeE _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YZJ _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhs gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeE _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YZJ _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YggC=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YggC extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YbU g0 ->lower<=clock x ->lreach YbU g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yl x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Ylk[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ g c x Cut Free(Yu8[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y7F in Lv.
destruct(Ygc _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:YZ v).
{ refine(Yli message_mark start v Y7F lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Ykmp en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YWV in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdai.
Module Qdaj.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qbc QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QY QN QFH QGf QJM QcF Qxj QDr Qaf QjN Qkm Qam.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QvP QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT QU Qav QdC Qaf QJ QN.
Import QBw Qa2j QacV.
Local Opaque evaluate Yi guestAst.
Import QdaY Qjz QacV Qbc.
Local Opaque evaluate Yi guestAst.
Import QdaZ QU Qam QvP QgO QdNO QaM Qbo.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YvB Yk8.
Definition ca_body:=match Yk8 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Ylk[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)after_msg) /\ Yk8=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yk8/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaF dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdD _(@Yb3 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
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
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YfU _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YmH _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdJ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yu8[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yk8 s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YkmS _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yk8(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YmH _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybg v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YE4 _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YfU _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YfU _ _ _ _ _ _ In Here No).
Qed.
End Qdaj.
Module Qdak.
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
Import QbfP QlV QcOP QCA QxG QcN0.
Import QCT QHh QHj QEk QdA Qb3 QT Qag Qcf QiS QbK Qbj QbM Qmq QKr QKs QKj QKt Qfp Qs5 Qae.
Import Qss QgL QwQ Qbff Qez Qas QZ Qhh QU QD4 QcLZ Qxy QaF Qaa Qao Qah QaE Qte Qsr QQ QcOQ Qac Qai QJ QbX Qab QH6 QcR6 QcR7 QzU Q4h QcVr QcOR QzS QY QN Qkl QG Qay Qar Qlf QjE Qau QcVs.
Import QbfB QbfC SiteTracker QjN Qkm QvP QdMa QKI QdMq QdMr QKO QdMs QdMt QdMu QdMv QdMw QgO Qh6 QDr QcF QzY Qpf QJM.
Open Scope N_scope.
Import ListNotations.
Import Qbg6 QdMx QdaY QdaZ Qdaa Qdaj.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywv w msg ->QJ.entry_call w(strlit "start_child")Yfxg p ls rt -> (exists m,Ya w(strlit "cm")m/\Yl w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yit w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6l w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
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
set(s:=YiP en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:Yi9j s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoH w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yci w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDj w s msg Frame Seed Launch)as Start.
destruct(YXa s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yu8 _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YfU _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgM s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9Q en0 z).
{ apply YggI;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgM,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgM Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiW z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4m s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykld input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhJ e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykle bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yklg bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfq s ev rec(proj1(proj1(YhJ e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yklf cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZA input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoH z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Yct bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yci s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(Yfc z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Yda cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YIX cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yl entry m 104=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya8 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yo by lia;lia.
Qed.
End TrackCache.
End Qdak.
Module Qdal.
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
Import Qss QXM QgL Qyp QFa QI2 QZ QcMT Qfs Qte Qsr Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p QjE Qau Qqd QnK Qan Qa4 Qao QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QY QjB QT QvL Qsp QfJ QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QeC QN QG Qp7 Qar.
Import QdJ Qaf QIP QzU Qc0 Qlf Qkh Qa0 QkJ QcOF Qky Qxy QzS Q2E Qay SiteTracker QcF QdMd QdMg QdMo QdMp QdMx Qlm QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Import QbM Qt3 QdaY Qdai Qdak Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->Yky a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb8 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->Yda cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfG d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfG d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbU)as ->.
{ rewrite(Qcf.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbD _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZO d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YklQ root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklZ input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YklM cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd5 a pre en bs tx Eq Spre))].
refine(conj(YhJ e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiV a pre en _ _ _ _ _ _ Pass(Ypp pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbU en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Yaa _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=Yfxg)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End Qdal.
Module Qdam.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QZ QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QkQ QaQ QN QG Qla Qp7.
Import Qlf Qau Qvv QkJ QqA QdD QjE Qt3.
Open Scope N_scope.
Import QdaY Qdal.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfG d)h ->Yj h=Yj s ->pairs_ok(YfG d)h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yky s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyR s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnZ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdam.
Module Qdan.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qbc QaU QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QN QG QFH QGf QJM Qag Qcf QcF Qxj QDr Qaf Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT Qav QdC Qaf Qaq QJ QN.
Import QBw Qa2j QaA3 QacV.
Local Opaque evaluate Yi guestAst.
Import QdaE QjX Qjz QaU QacV Qbc QdaD.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example YkhB:forallb(YaF run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkhB as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdD _(@Yb3 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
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
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOR)as ->by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yl in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yh3 entry prologue p ->Yj p=Yj entry ->pairs_ok prologue p) ->pairs_ok Yh3 entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yh3 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcf.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qdan.
Module Qdao.
Import byte.
Import QFW Qaj QlN QD5 Qqd Qq5 QpN Qdu QdC Qlf QjE Qau QBp Qcl Qc5 QgM Qju QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QcQ QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qaa Qao Qbj QaG Qah QQ Qac QxL Qai QJ Qab QzS QY QN Qdf QG Qae Qba QFH QGf QJM Qag Qcf QcF Qxj Qb3 QDr Qhh QzQ Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT Qar QbM.
Import QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdC Qaj Qaq QJ QN.
Import QBw Qa2j QacV.
Local Opaque evaluate Yi guestAst.
Import QdaE Qjz QacV Qaj.
Local Opaque evaluate Yi guestAst.
Import Qdan QYK Qbg6 Qbg7 Q3c Q1c QdA.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yh3 entry ->late_run lower Yh3 entry ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YzI entry child cr msg ->reached Yh3 entry prologue en ->Yj en=Yj entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yh3,entry)))).
{ destruct(evaluate(Yh3,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y2p input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhw en child(cr+n2w 103)%w).
{ apply(Yuy entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhw x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuy en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYX input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfRX input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfj z Yh3 entry/\reached Yh3 entry prologue p/\Yj p=Yj entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w/\ Yl p child 64=Yl z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfj z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfj z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yh3)by(rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
  assert(Gas:Yl x child 64=Yl z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq6 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHC op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybt op m 120)Open)as Length.
destruct(YaxE op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybt op m 120)Length(Ybt op m 40)(Ybt op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl at 1;rewrite Keep.
- change(Yl opened child 64=Yl z m 40);rewrite G64,<-(Ybt op m 40);unfold Yl;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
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
+apply(Yuy x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yl at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yfj z ->late_run lower Yfj z ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Yct bs tx msg fence first z sender ->Yct bs tx msg fence first z recipient ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfj z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yef z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfc z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yda cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YIX cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yef p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Yct bs tx msg fence first z key ->Yct bs tx msg fence first entry key).
{ intros key K0;apply(YgL p entry);[intros Ow;apply YhO;exact(eq_sym Ep)|exact(YgL z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yl;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End Qdao.
Module Qdap.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qlf QjE Qau QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaf Qaq SiteTracker Qpf Qs5 QzY QCT.
Import Qar QvP QKO QgO Qh6 QJI.
Import QtG QaM MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QIV QD4 QIQ QKZ Qbj Qah QbM Qac QxL Qai QJ Qab QzS QY Qdf QG Qba.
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
Import Qao QQ Qaa QKI Qpm QmO Qk5 QaO Qk9 Qn2 Qkm QjN Quc Qsu QsO QCA QzQ QJL QBw.
Import Quc Qsu QsO QCA QzQ QJL QTT QdNJ QbtK QbtJ Qa59 QBw Qyb QdaE Qdan Qdao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=QtG.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybl s c x ->YN c(strlit "start_child")a ->exists v,reached Ybl s message_site v/\lreach message_site v c x/\YCe call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in L;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF7(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(YmH _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmH _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YTn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWZ(snd YyH))u c x)in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N1)|].
destruct(YapY _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybl s(snd YyH)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmH _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YF7=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YF7 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yl x m 40=panSem.Word g0/\Yl x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold QtG.child_msg_site,Ybl in L;rewrite YapW in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSx en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh94 v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YkmM v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh93 en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YapT en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfj(YiP e) ->pairs_ok Yfj(YiP e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yu8 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yapb e K))in Run;injection Run as<-.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybl g Yfj z ->generic_open g z m ev rec ->Yl z m 40=panSem.Word gas ->Yl z m 96=panSem.Word size ->pairs_ok Yfj z) ->pairs_ok Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybl g(proj1 M)ltac:(vm_compute;reflexivity)_).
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
pose proof(reached_trans _ _ _ _ _ _ Rv(YbD _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YiP e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YiP e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YiP e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJ6;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDc g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLn;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl g ->late_run lower Ybl g ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yda cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybl g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgL g z _ _ _ _ _ sender Pass Sender)(YgL g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qdap.
Module Qdaq.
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
Import QE5 Qb0 QFZ QFy Qnl Qba Qhv QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qbj Qfo QcVu QyJ Qs5 Qk5 QZO Quz Qkp QaM Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE Qbo QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM QgL Qyp QFa QI2 QU QcMT Qfs Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QnK QbW Qa4 Qao QaG QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QY QjB QT QvL Qsp QfJ.
Import QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QN QG QdS Qar.
Import QzU Qqh QcOF QzS Q2E Qay SiteTracker QcF QdMd QdMg QdMp Qlm QgO Qh6.
Import QbK QdMa QdMx QdNH QdNI Qdf QUr Qlf QEE Qkm QjN QeL Qs6 Qt3 QyE QNi.
Open Scope N_scope.
Import ListNotations.
Import QWC QcYs QcYk Qem Qf3 QAY QdaE Qdac.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yae s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YBS s tx ->YdK s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybl g ->(forall r t,evaluate(Ybl,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybl g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YIJ cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yidf input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiVI o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybl en)by exact(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb5(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaI;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeB s h1 ev rec MG1 Ex)Before After(Yee s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y0W s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YkmH input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yklp cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YkmI input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YUw h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Yct bs tx msg fence first pre addr ->Yct bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeB pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaI;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YuB cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdaq.
Module Qdar.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Import Qem Qf3 QQB QdaE Qdap Qdaq.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->pairs_ok(Yh(Yax op))h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnZ s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykln s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnZ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaL _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdar.
Module Qdas.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu QdC Qlf QjE Qau QG7 QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QbK QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QKz QJM QcF Qxj QDr.
Import SiteTracker Qpf Qs5 QzY QCT.
Import Qar QKO Qh6.
Import QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QIV QD4 QIQ QKZ QbM QxL QJ Qab QzS Qba.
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
Import Qao QQ Qaa Qk5 Qkm QjN QzQ Qhh Qqp Qjr QBw.
Import QzQ Qhh Qqp Qjr QTT QdNV Qdap QBw Qyb QdaE Qdan Qdao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiQ en msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YhrT en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Ykmm en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiQ z m ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yfzh p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymv g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdas.
Module Qdat.
Import byte.
Import QFW QD5 QpN Qdu QBp QwY Qbs QHh QHj QEk QH6 QzU Qmq QKr QKs QKj QKt QFH QGf QJM Qxj QDr Qaq Qpf Qs5 QzY.
Import QCT QKO MessageFields.
Import Qa6 QFV Qyp QKp QGM Qy3 QIV QD4 QIQ QKZ QxL QzS QKI QjN Qqp QTT QiP QLT QaM Qgn Qss QE5 QEE Qfo Qpx QFZ QyJ QFy Qk5.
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
Import Qqd Qq5 QlN Qsl Qsk Qr2 Qsm QvL Qsp QwV Qse QoM QlH QoJ Qrr QoV Qq8 QoQ Qaj QqQ Qok Qlr Qnt QhQ Qha QoF Qrb Qp1 QjB Qqn QpH Qq3 Qou QnY QoI Qo1 Qrz Qjw Qao.
Import SiteTracker QdL Qcu QaX.
Import Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn QT Qag Qcf QiS Qjf Qn3 QmG Qol QbJ QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qtf Qfa Qmx QcF Qlm.
Import QvD QwK QwF IRBackCapBuilderShift.
Import QgO Qh6 Qv6 QdA Qas.
Import QaF FrameIterationWork Qah QQ Qbz Qiv Qai.
Import QJ Qab Qwk Qsc QfY Qfp QpV QN QG Qlf Qau Qvv QjE Qt3 QPc QEZ Qly Qck Qkl QbW Qkm.
Import QBw Qyb.
Open Scope N_scope.
Import ListNotations.
Import QSZ QdaE Qdas Qdac.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeB x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfq h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yklh b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybl)as ->.
{ rewrite(Qcf.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybl g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybl,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywc input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydw(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymv g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdE4(quiet_op b)y vs Ybl ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeV input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdat.
Module Qdau.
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
Import Qqd QdA Qh2 QbW QdU Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qh2 Qhn.
Import QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr QY Qnw Qaw QbW QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Import Qem Qf3 QQB QdaE Qdap Qdaq QaF QcYh QSZ Qdac Qdat.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yj h=Yj s ->pairs_ok(Yh(Yax(quiet_op b)))h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(YeB x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(YidN input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdau.
Module Qdav.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qlf QjE Qau QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaq SiteTracker Qpf Qs5 QzY QCT.
Import Qar QvP QKO Qh6.
Import QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ Qky QIV QD4 QIQ QKZ QbM Qac QxL Qai QJ Qab QzS QY QG.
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
Import Qao QQ QKI Qn2 Qkm QjN QBw.
Import QTT QBw Qyb QdaE Qdan Qdao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ QiP QfT QlJ Qbo Qav Qci Qky Qyp QKp QvP QdMa Qdap QdNZ.
  Local Abbreviation creation_calls:=(Ylk[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]Yc4=Some Y7F/\ excludes_site(Ylk[strlit "start_child"])(fun _=>true)(before_mark message_mark Yc4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaF message_mark YmW)(functions guestAst)=true/\ forallb(YaF message_mark YjX)(functions guestAst)=true/\excludes_site message_mark YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbU g c x ->YN c(strlit "start_child")args ->exists m,reached YbU g Yc4 m/\lreach Yc4 m c x.
Proof.
intros L Here.
pose proof(Yu8[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yu8[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbU gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeE _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YZJ _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhs gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeE _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YZJ _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YggC=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YggC extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YbU g0 ->lower<=clock x ->lreach YbU g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yl x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Ylk[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ g c x Cut Free(Yu8[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y7F in Lv.
destruct(Ygc _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:YZ v).
{ refine(Yli message_mark start v Y7F lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Ykmp en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YWV in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdav.
Module Qdaw.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qbc QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QY QN QFH QGf QJM QcF Qxj QDr Qaf QjN Qkm Qam.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QvP QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT QU Qav QdC Qaf QJ QN.
Import QBw Qa2j QacV.
Local Opaque evaluate Yi guestAst.
Import QdaE Qjz QacV Qbc.
Local Opaque evaluate Yi guestAst.
Import Qdan QU Qam QvP QgO QdNO QaM Qbo.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YvB Yk8.
Definition ca_body:=match Yk8 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Ylk[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)after_msg) /\ Yk8=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yk8/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaF dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdD _(@Yb3 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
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
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YfU _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YmH _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdJ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yu8[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yk8 s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YkmS _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yk8(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YmH _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybg v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YE4 _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YfU _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YfU _ _ _ _ _ _ In Here No).
Qed.
End Qdaw.
Module Qdax.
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
Import QbfP QlV QcOP QCA QxG QcN0.
Import QCT QHh QHj QEk QdA Qb3 QT Qag Qcf QiS QbK Qbj QbM Qmq QKr QKs QKj QKt Qfp Qs5 Qae.
Import Qss QgL QwQ Qbff Qez Qas QZ Qhh QU QD4 QcLZ Qxy QaF Qaa Qao Qah QaE Qte Qsr QQ QcOQ Qac Qai QJ QbX Qab QH6 QcR6 QcR7 QzU Q4h QcVr QcOR QzS QY QN Qkl QG Qay Qar Qlf QjE Qau QcVs.
Import QbfB QbfC SiteTracker QjN Qkm QvP QdMa QKI QdMq QdMr QKO QdMs QdMt QdMu QdMv QdMw QgO Qh6 QDr QcF QzY Qpf QJM.
Open Scope N_scope.
Import ListNotations.
Import Qbg6 QdMx QdaE Qdan Qdao Qdaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywv w msg ->QJ.entry_call w(strlit "start_child")Yfxg p ls rt -> (exists m,Ya w(strlit "cm")m/\Yl w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yit w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6l w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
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
set(s:=YiP en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:Yi9j s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoH w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yci w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDj w s msg Frame Seed Launch)as Start.
destruct(YXa s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yu8 _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YfU _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgM s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9Q en0 z).
{ apply YggI;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgM,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgM Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiW z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4m s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykld input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhJ e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykle bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yklg bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfq s ev rec(proj1(proj1(YhJ e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yklf cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZA input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoH z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Yct bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yci s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(Yfc z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Yda cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YIX cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yl entry m 104=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya8 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yo by lia;lia.
Qed.
End TrackCache.
End Qdax.
Module Qday.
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
Import Qss QXM QgL Qyp QFa QI2 QZ QcMT Qfs Qte Qsr Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p QjE Qau Qqd QnK Qan Qa4 Qao QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QY QjB QT QvL Qsp QfJ QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QeC QN QG Qp7 Qar.
Import QdJ Qaf QIP QzU Qc0 Qlf Qkh Qa0 QkJ QcOF Qky Qxy QzS Q2E Qay SiteTracker QcF QdMd QdMg QdMo QdMp QdMx Qlm QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Import QbM Qt3 QdaE Qdav Qdax Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->Yky a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb8 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->Yda cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfG d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfG d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbU)as ->.
{ rewrite(Qcf.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbD _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZO d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YklQ root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklZ input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YklM cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd5 a pre en bs tx Eq Spre))].
refine(conj(YhJ e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiV a pre en _ _ _ _ _ _ Pass(Ypp pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbU en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Yaa _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=Yfxg)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End Qday.
Module Qdaz.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QZ QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QkQ QaQ QN QG Qla Qp7.
Import Qlf Qau Qvv QkJ QqA QdD QjE Qt3.
Open Scope N_scope.
Import QdaE Qday.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfG d)h ->Yj h=Yj s ->pairs_ok(YfG d)h.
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
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yky s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyR s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnZ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdaz.
Module Qdb0.
Import Qse QoM QlH QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3.
Import Qqn QpH QcO QfY Qq3 Qou Qhn Qep Qbq QT QnY QoI Qo1 Qrz Qjw Qig.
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
Import Qf2 Qbz QdL Qcu QaX Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qkj QaF Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn Qep.
Import QZ QT Qcf QiS Qjf QaG Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr QJ Qab QY Qnw QpO QQ QN QgU QG.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs.
Import panSem.
Import QuA Qtf Qfa Qmx Qav QcF Qlm QcK QcL QQ QgY.
Import QaF FrameIterationWork Qny.
Import QvD QwK QvM Qvm.
Open Scope N_scope.
Import QwF Qh6.
Import Qep Qem Qf3 Qa3 Qfo Qvm QvM Qny SiteTracker QBw QgO QSZ Quk IRBackCapBuilderShift Qp7.
Import QdaC QdaE QdMz QdN0 Qdar Qdau Qdaz QdaD.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yj s=Yj x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Yklk x ev credit Act Pot)as Low.
split;[apply(YsK x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybn,Yl in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ Ynt Ykll))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ Ynt Ykll))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfG d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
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
Example round_closed:forallb(Yth(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(Ysz start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(YgR start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YnS(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(YgR h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Yklj f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->forall e,reached YR s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YWT 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YxA 3 _ _ _ _ At)(YDG 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YxA 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qdb0.
Module Qdb1.
Import Qse QoM QlH QoJ.
Import BBCopy.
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
Import Qas FrameIterationWork Qa4 QaR QaH QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3.
Import Qqn QpH QcO QfY Qq3 Qou Qhn Qbq QT QnY QoI Qo1 Qrz Qjw Qig.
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
Import Qbz QdL Qcu QaX Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import QT QiS Qjf Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr QJ Qab Qnw QpO QN QgU QG.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs.
Import panSem.
Import QuA Qtf Qfa Qmx QcF Qlm QcK QcL.
Import FrameIterationWork.
Import QvD QwK.
Open Scope N_scope.
Import QwF Qh6.
Import Qem Qa3 SiteTracker QBw QSZ IRBackCapBuilderShift.
Import QdaC QdaX QdaY Qdae Qdah Qdam.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->QdaV.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ybk _ _ _(Yad _ _ Qdb0.done_pairs_hold QdNf.done_pairs_hold)).
intros input ctxt s0 k[B P]s t At Run;split;[exact(B s t At Run)|exact(P s t At Run)].
Qed.
End Qdb1.
Module Qdb2.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qa6 QuX QbZ QcR Qab.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL QDf Qvf QFd Qtg QMr QMo Qtk QMs QMt QdaV.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq witness_rate root start(QfH.Ybp hot_layers) ->List.Forall(Ycf lean_rate root start)hot_rows.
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
Import QdaW QGs QtB.
Definition split_rows price m:=YeL lean_rate(known m sharp_rows)Yez 200 YCW(hot_rows++Ykkm lean_rate m[Yd2 price]).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YvU root start f args out) ->List.Forall(Ycf lean_rate root start)R ->YwB lean_rate m R split_all=Some n ->Ybv lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Ykib s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YC2(YGS lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YGS in Q.
destruct(walk_ok lean_rate _ Yez R root start A(YiU root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=YbW Ykz in YwB lean_rate m(split_rows price m)split_all.
  Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaN(YbW Ykz)) [(dispatch_name,done_flat)]YeC with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaN(YbW Ykz)) [(dispatch_name,done_flat)]YeC=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Ycf lean_rate root start(Yd2 price) -> (let m:=YbW gs in YwB lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(Ya0 root start)gs ->Ycq witness_rate root start(QfH.Ybp hot_layers) ->Ybv lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Yh9 _ _ _ G)_ Check).
unfold split_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Ykkm;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YIt[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yez(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
Lemma revert_exit_checked:YdY(exit_cost(YbW lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yez.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)lower_given ->Ybv lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yez _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNf.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 lean_rate s YR price).
Theorem finished_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Given Qdb1.done_pairs_hold) (Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq witness_rate YR s(QfH.Ybp hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycq lean_rate YR s(QfH.Ybp[(dispatch_name,done_flat)])).
{ apply YzH.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YSG in D;injection D as _<- _;exact(marked_dispatch _ _ Ykz pre_new done_flat(QdaW.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YEk _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya0 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdM _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya0 YR s)new_given).
{ constructor;[|exact G].
refine(YdM _ _ "incorporate_child_on_success" YJq scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya0 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdM _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya0 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq YeC Ybo) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YeC Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+(28+revert_exit_flat))eq_refl _).
refine(YRG _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qdb2.
Module Qdb3.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qa6 QuX QbZ QcR Qab.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL Qvf QFd Qtg QMr QMo Qtk QIb QMs QMt QdaV.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq witness_rate root start(QfH.Ybp hot_layers) ->List.Forall(Ycf lean_rate root start)hot_rows.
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
Import QdaW QtB Qdb2 QBO QB2.
Definition restore_given:=List.app QBO.new_given[(strlit "state_restore",YIj)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbW lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YdY(exit_cost(YbW lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yez.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)lower_given ->Ybv lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yez _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNf.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 lean_rate s YR price).
Theorem finished_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Given Qdb1.done_pairs_hold) (Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq witness_rate YR s(QfH.Ybp hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycq lean_rate YR s(QfH.Ybp[(dispatch_name,done_flat)])).
{ apply YzH.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YSG in D;injection D as _<- _;exact(marked_dispatch _ _ Ykz pre_new done_flat(QdaW.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YEk _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya0 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdM _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya0 YR s)new_given).
{ constructor;[|exact G].
refine(YdM _ _ "incorporate_child_on_success" YJq scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya0 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdM _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya0 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq YeC Ybo) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YeC Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(YRG _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qdb3.
Module Qyv.
Import Qse QoM QlH QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QaH QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3.
Import Qqn QpH QcO QfY Qq3 Qou Qhn Qep Qbq QT QnY QoI Qo1 Qrz Qjw Qig.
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
Import Qf2 Qbz QdL Qcu QaX Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qkj QaF Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn Qep.
Import QZ QT Qcf QiS Qjf QaG Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr QJ Qab QY Qnw QpO QN QgU QG.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs.
Import panSem.
Import QuA Qtf Qfa Qmx Qav QcF Qlm QcK QcL QgY.
Import QaF FrameIterationWork Qny.
Import QvD QwK QvM Qvm.
Open Scope N_scope.
Import QwF Qh6.
Import Qep Qem Qf3 Qa3 Qfo Qvm QvM Qny SiteTracker QBw QgO QSZ Quk IRBackCapBuilderShift Qp7.
Import Qa6g QdaC QdaX QdaY QdMz QdN0 Qdae Qdah Qdam.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yj s=Yj x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Yklk x ev credit Act Pot)as Low.
split;[apply(YsK x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybn,Yl in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ Ynt Ykll))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ Ynt Ykll))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfG d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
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
Example round_closed:forallb(Yth(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(Ysz start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(YgR start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YnS(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h Yl1 e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(YgR h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Yklj f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YWT 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YxA 3 _ _ _ _ At)(YDG 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YxA 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qyv.
Module Qdb4.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QxM QJ.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QdX Qga QcM.
Import words.
Import QGs QIH Qtk QdaV.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk.
  Import QMY.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykek trie_given(YDW trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaN leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaN leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app Ykz[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(YbW extras)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=YeL lean_rate(known(YbW extras)sharp_rows)Yez 200 names[(strlit "ws_get_account_optional",([top],66322741437990));Yd2 pre_new].
End Qdb4.
Module Qdb5.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qa6 QuX QbZ QcR Qab.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL QDf Qvf QFd Qtg QMr QMo Qtk QMs QMt QdaV.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq witness_rate root start(QfH.Ybp hot_layers) ->List.Forall(Ycf lean_rate root start)hot_rows.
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
Definition split_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YCW(hot_rows++Y2B lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YvU root start f args out) ->List.Forall(Ycf lean_rate root start)R ->YwB lean_rate m R split_all=Some n ->Ybv lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Ykib s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YC2(YGS lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YGS in Q.
destruct(walk_ok lean_rate _ Yez R root start A(YiU root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=YbW Ykz in YwB lean_rate m(split_rows m)split_all.
  Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=YbW gs in YwB lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya0 root start)gs ->Ycq witness_rate root start(QfH.Ybp hot_layers) ->Ybv lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yh9 _ _ _ G)_ Check).
unfold split_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkfQ _ _ _ _ G)].
Qed.
Definition exit_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YIt[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yez(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
Lemma revert_exit_checked:YdY(exit_cost(YbW lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yez.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)lower_given ->Ybv lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yez _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaN(YbW Ykz)) [(dispatch_name,mark_flat)]YeC=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->Yx9 lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _ Given(Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq witness_rate YR s(QfH.Ybp hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycq lean_rate YR s(QfH.Ybp[(dispatch_name,mark_flat)])).
{ apply YzH.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YSG in D;injection D as _<- _;exact(marked_dispatch _ _ Ykz mark_flat mark_checked Gm B). }
pose proof(YEk _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya0 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdM _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya0 YR s)new_given).
{ constructor;[|exact G].
refine(YdM _ _ "incorporate_child_on_success" YJq scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya0 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdM _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya0 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq YeC Ybo) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YeC Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+(mark_select+5))eq_refl _).
refine(YRG _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qdb5.
Module Qdb6.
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
Import QG QgV QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK Qgf QaR QbZ.
Import Qc6 QJ.
Import QkI Qfb FrameIterationWork.
Import QiX QcM.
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
Import Qbb QT Qao QQ Qa6 QuX QbZ Qab.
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
Import QG QgV QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK Qgf QaR QbZ.
Import Qc6 QJ.
Import QkI Qfb FrameIterationWork.
Import QiX QcM Qga QdaV.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Import Qcp Qc6.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbH s t j ->j+rate*room t<=price+rate*room s).
End Qdb6.
Module Qdb7.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab.
Import QjJ SiteTracker.
Import Basic.
Import Qak Qe4 Qfy.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qex Qa4 QaP QAU Qos QQ QdL QHs QBb Qgk Qzt Qem.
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
Import QG QgV Qfa QcO QY QN QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf QcK QcL Qdk QeT Qa3 Qdu Qc6 QcM QfH Qua QtU.
Import QtU.
Open Scope N_scope.
Import ListNotations.
Import QoG Qj6 QJc QNI Qfa Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLM QfH QMR QdUF QdUO Qdb6 QdUJ QdUQ QN8.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)rate cheap) ->Yx9 rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 rate s YR high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->Ybv rate Yaf sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal Yx3(Yx3+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd(Yad _ _ Split(Yad _ _ Med Cl)))(Yad _ _(Yad _ _(Yad _ _ Dear Done)Yl2Z) (Yad _ _ Ycw(Ykfs _ 3(Yad _ _ Ycw YeF)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold YeT in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykfr input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YWI cheap dear terminal rate _ _(YhI rate _ _ Yaf sys YR terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdUQ.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(reached_trans _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(reached_trans _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(Yl5j s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YFr _ _ _ P L)_)));lia.
Qed.
End Qdb7.
Module Qdb8.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qkw Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QdaV.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk Qdb4.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdb8.
Module Qdb9.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QpY QdX Qga QcM.
Import words.
Import QGs QIH QcK QcL QtB QdNf Quf QdaV.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import QdaW.
Import Qrk Qdb4.
Local Opaque grow YhZ YbW known YeL.
Import QMY.
Lemma leaf_given {F} root(start:state 64 F):Ya0 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya0 root start)trie_given).
{ constructor;[refine(YdM _ _ "trie_lookup" _ _ _(Ydy _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y0Y root start trie_given(YDW trie_given)(strlit "ws_account_leaf") (YMD root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya0 root start)extras ->Ycf lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yh9 root start extras G) (YiU root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Qdb8 QdUO.
Theorem quick_given quick_price(checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YjS Ye6 ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybk _ _ _(Yad _ _ G(Yad _ _ YvO Qdb1.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya0 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykkn YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price Gm _(Yel _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ymm;[exact(Yh9 _ _ _ Gm)|apply YiU|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdb9.
Module QdbA.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QdaV.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk Qdb4.
Definition quick_price:N:=Eval vm_compute in match YhZ account_rates lean_rate extras[84;85;240;245]paid_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdbA.
Module QdbB.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QpY QdX Qga QcM.
Import words.
Import QGs QIH QoG QcK QcL QtB QdNf Quf QdaV.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import QdaW.
Import Qrk Qdb4.
Local Opaque grow YhZ YbW known YeL.
Import QMY.
Lemma leaf_given {F} root(start:state 64 F):Ya0 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya0 root start)trie_given).
{ constructor;[refine(YdM _ _ "trie_lookup" _ _ _(Ydy _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y0Y root start trie_given(YDW trie_given)(strlit "ws_account_leaf") (YMD root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya0 root start)extras ->Ycf lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yh9 root start extras G) (YiU root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true):YjS Ye6 ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybk _ _ _(Yad _ _ G(Yad _ _ YvO Qdb1.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya0 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykkn YR s account_rates lean_rate extras[84;85;240;245]paid_ranges quick_price Gm _(Yel _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ymm;[exact(Yh9 _ _ _ Gm)|apply YiU|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdbB.
Module QdbC.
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
Import QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QxM QJ.
Import QkI Qmi Qfb FrameIterationWork Qbf QbR.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT QN Qaz Qa6 QuX QbZ.
Import QdX Qga QcM QIH QdaV Qrk Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import QbR Qe4 Qfy QbQ.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QAU QdL QHs QBb QBE Qgk Qzt Qem.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qfa QcO QN QaH Qbf Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qdu QcM Qmi.
Import QJc Qfa QOH QdaV.
Import QO4 Qvr Qn1 QmW Qik Qoe QnZ.
Import QPY.
Import Base.
Import list.
Import QN QT Qbf QbQ QdX Qfb QxI Qik Qga QnZ Qoe QmW Qlx Qn1 QbR Qpi QsA QrO.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QaR Qe7 Qaz QbZ QbR QT QN QdX Qbf QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition quick_low:YoJ:=YoV|+(strlit"u256_divmod",Yl4v)|+(strlit"u256_div",Yl4x)|+(strlit"u256_mod",Yl51)|+(strlit"u256_mulmod",YOS)|+(strlit"u256_addmod",YOS)|+(strlit"fn_mul",Yl57)|+(strlit"trie_lookup",QMY.trie_lookup_price).
Lemma quick_low_env F:@Yds F(YaN quick_low).
Proof.
unfold quick_low.
refine(YwX _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(QMY.trie_lookup_work F)]].
refine(YwX _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl58 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Yl56 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Yl55 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl52 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl4y F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl4w F)]].
exact(@YGd F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(YkWM trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply YkWO;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YP8 F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known YbW all_loops Yl5F.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(YbW P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in Yl5F(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(Ya0 root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Yh9 root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YBe root start op_loops.
Proof.
exact(YkVE root start _(Yl5G F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End QdbC.
Module QdbD.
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
Import QU QT Qap QQ QN QbQ Qbt QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import panSem panProps.
Import QaR Qe7 QU Qaz QbZ Qap QT QN QdX Qfb Qpu QbQ QJB QHI Qik QJh Qbt QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QzV QaR QbZ.
Import QJ.
Import Qfb FrameIterationWork.
Import QiX.
Import Qbb QT QN QQ Qap Qaz Qa6 QuX QbZ.
Import QU.
Import Qc6 QdX Qga QcM QIH QoG QdNf QdaV Qrk Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy QvS Qy4 QwR QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt QU Qex Qa4 QaP QAU Qos QQ QdL QHs QHx QJS QJT QI6 QHk QHt QEo QJU QJG QIl QHu QBb QBE Qgk Qzt QgU Qem.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAK QCn QgV Qic Qfa QcO Qpy QsT QAm QkT QN QFX QGr QIh QaH Qap Qaz.
Import QJ FrameIterationWork.
Import QI8 QaR QzC Qgf Qa3 QHv QIX QKx Qdu Qc6 QcM QKu QLA QsU QtU.
Import QsU QtU QoG QJc QNI Qfa QOH QdaV.
Import QO4 Qvr Qn1 Qik Qoe.
Import Base.
Import Qbt Qap QN QT QU QQ QbQ QdX Qfb Qik Qga Qoe Qn1 Qpi QsA QrO.
Import Lia List.
Import QdX Qbt QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr QEp Qkz Qnf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=Yd0 f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=Yd0 f(strlit "alloc")||Yd0 f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAE.YDq evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAE.Yzr evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YDq evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(Ydr f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YDq evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(Ydr f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAE.Yzr evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(Ydr f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAE.Yzr evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAE.YDq evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAE.Yzr evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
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
Lemma eats_seq p q b:still p=true ->QcM.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(Yl5M p s u _ St L S)as X;discriminate X.
- destruct(Yew p s u None Fl M H L eq_refl)as(X&Y).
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
match type of B with evaluate(_,?en)=_=>destruct(Y5c en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YI _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:QcM.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(Yew p s t r Ok M H E(YOZ r S));split;[lia|assumption]. Qed.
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
Definition grow_flat:N:=Eval vm_compute in match YaN YoV(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yb7 F YE(Yh guestFn_htab_grow)grow_flat.
Proof. refine(Ykeb YoV "htab_grow" _ _ YGd _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Yby lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(Ydr m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End QdbD.
Module Q2y.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz.
Import QZR Q0C.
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
Lemma called_spec s f(vs:list(panSem.v 64))body ls rt r t k:mapped s ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YE body(set_locals ls(dec_clock s))=Some k -> (exists ps,FLOOKUP Yi f=Some(ps,(body,rt))) /\(forall n,fst(G f)=Some n ->k<=n) /\(forall z v,snd(G f)=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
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
Hypothesis Ws:forall l c out s r t k,W l c=Some out ->mapped s ->holds l s ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YE q s=Some k ->concl B c out r t k.
Hypothesis St:stable J W e=true.
Lemma while_split s r t k:evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e q)s=Some k -> (exists v,eval s e=Some v/\forall w,v<>ValWord w) \/eval s e=None \/exists w,eval s e=Some(ValWord w) /\ ((w=n2w 0/\r=None/\t=s/\k=YE(While e q)) \/ (w<>n2w 0/\clock s<>0/\exists o u j,evaluate(q,dec_clock s)=(o,u) /\source_work YE q(dec_clock s)=Some j/\o<>Some TimeOut/\ ((Ykp o=true/\exists h,evaluate(While e q,u)=(r,t) /\source_work YE(While e q)u=Some h/\k=YE(While e q)+(j+h) /\clock u<clock s) \/ (Ykp o=false/\(o=Some panSem.Break \/r=o) /\t=u/\k=YE(While e q)+j)))).
Proof.
intros E Nt Wk;rewrite YaR in Wk;cbn[work_layer]in Wk;unfold Yan in Wk.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|right;left;reflexivity].
destruct v as[[w]| |];[|left;eexists;split;[reflexivity|intros w X;discriminate X]..].
right;right;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in*.
- left;apply bool_decide_spec in Z;injection Wk as<-;injection E as<- <-;split;[exact Z|split;[reflexivity|split;[reflexivity|lia]]].
- right;split;[intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence|].
destruct(N.eqb_spec(clock s)0)as[C0|C0];cbn[negb]in*;[injection E as<- _;contradiction|split;[exact C0|]].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(q,dec_clock s))as[o u]eqn:Q.
rewrite<-?YaR in Wk.
destruct(YaB YE q(dec_clock s))as[j Jq];rewrite Jq in Wk.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
exists o,u,j;split;[reflexivity|split;[exact Jq|split;[exact Good|]]].
assert(Ck:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Q)as Lk;cbn in Lk;lia).
destruct o as[[]|];cbn[Ykp]in*;first[left;split;[reflexivity|];destruct(YaB YE(While e q)u)as[h Hh];exists h;split;[exact E|split;[exact Hh|split;[|exact Ck]]];change(source_work YE(While e q)u)with(source_work YE(While e q)u)in Wk;rewrite Hh in Wk;injection Wk as<-;lia|right;split;[reflexivity|];injection E as<- <-;split;[first[left;reflexivity|right;reflexivity]|split;[reflexivity|injection Wk as<-;lia]]].
Qed.
Lemma steady n:forall s r t,clock s<n ->mapped s ->(exists j,List.In j J/\holds j s) ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->concl B None(jexits J e)r t 0.
Proof.
induction n as[|n IH]using N.peano_ind;[intros;lia|];intros s r t Ck M(j&Ij&H)E Nt.
destruct(YaB YE(While e q)s)as[k Wk].
pose proof(proj1(List.forallb_forall _ _)St j Ij)as Sj;cbv beta in Sj.
destruct(while_split s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> &_)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false j,None);split;[|split;[exact(rf_ok j s e _ H Ev)|exact I]].
unfold jexits;apply List.in_map_iff;exists j;split;[reflexivity|apply List.filter_In;split;[exact Ij|]].
destruct(gk e j)as[[]|]eqn:Gk;try reflexivity;pose proof(gk_ok j s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
- pose proof(rf_ok j s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true j) (dec_clock s))by(exact(YkcY _ s(dec_clock s)eq_refl Hr)).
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
Lemma unroll_ok n:forall l c out s r t k,unroll J W e(YE(While e q))n l c=Some out ->mapped s ->holds l s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e q)s=Some k ->concl B c out r t k.
Proof.
induction n as[|n IH];intros l c out s r t k U M H E Nt Wk;[discriminate U|cbn[unroll]in U].
destruct(while_split s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> & ->)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false l,addc c(YE(While e q)));split;[|split;[exact(rf_ok l s e _ H Ev)|apply le_cost_base]].
destruct(gk e l)as[[]|]eqn:Gk.
+pose proof(gk_ok l s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
+injection U as<-;left;reflexivity.
+destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|];[|discriminate U];injection U as<-;left;reflexivity.
- pose proof(rf_ok l s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true l) (dec_clock s))by(exact(YkcY _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps xs,W(rf e true l) (addc c(YE(While e q)))=Some ps/\every(fun b=>if inJ J(fst b)then Some(jexits J e)else unroll J W e(YE(While e q))n(fst b) (snd b))ps=Some xs/\forall a,List.In a xs ->List.In a out).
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
Theorem zw_ok fuel:forall p l c out s r t k,zw G J B fuel l c p=Some out ->mapped s ->holds l s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->concl B c out r t k.
Proof.
induction fuel as[|fuel IH];intros p l c out s r t k Q M H E Nt Wk;[discriminate Q|cbn[zw]in Q].
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- injection Q as<-;rewrite YaR in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;injection Wk as<-.
exists(l,addc c(YE panLang.Skip));split;[left;reflexivity|split;[exact H|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p)as[ps|]eqn:Qp;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
rewrite YaR in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;exact I].
rewrite<-?YaR in Wk.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in*.
destruct(evaluate(p,set_var y v s))as[o z]eqn:Bd;injection E as<- <-.
destruct(YaB YE p(set_var y v s))as[j Jq];rewrite Jq in Wk;injection Wk as<-.
apply concl_add.
assert(H2:holds(killx y l) (set_var y v s)).
{ apply(YkcX l s);[exact H|intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]. }
assert(H3:holds(match ef l e with Some f=>((y,None),f)::killx y l|None=>killx y l end) (set_var y v s)).
{ destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;cbn[kexp eval set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;destruct(decide _);[|congruence];injection U as<-;exact(ef_ok l s e f v H Fe Ev)]. }
pose proof(IH p _ _ _(set_var y v s)o z j Qp M H3 Bd Nt Jq)as C.
destruct o as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(a&Ia&Ha&La);exists(killx y(fst a),snd a);split;[apply List.in_map_iff;exists a;split;[reflexivity|exact Ia]|split;[|exact La]].
apply(YkcX(fst a)z);[exact Ha|intros x Dx;exact(res_other _ y _ x Dx)].
- destruct vk;injection Q as<-;rewrite YaR in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E; (destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I]);(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;exact I]);injection E as<- <-;injection Wk as<-; (eexists;split;[left;reflexivity|split;[|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]]);cbn[fst].
+assert(H2:holds(killx y l) (set_kvar Local y v s)).
{ apply(YkcX l s);[exact H|intros x Dx;exact(set_other s y v x Dx)]. }
destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;change(FLOOKUP(locals(set_kvar Local y v s))y=Some u)in U;rewrite set_same in U;injection U as<-;exact(ef_ok l s e f v H Fe Ev)].
+apply(YkcY _ s);[reflexivity|exact H].
- injection Q as<-;rewrite YaR in Wk;cbn[work_layer]in Wk;injection Wk as<-.
assert(R:r=None \/r=Some panSem.Error).
{ clear -E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto. }
destruct R as[->| ->];[|exact I].
destruct(Ykca l s t d e M H E)as(_&Hs);eexists;split;[left;reflexivity|split;[exact Hs|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p1)as[ps|]eqn:Q1;[|discriminate Q].
rewrite YaR in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:L1;rewrite<-?YaR in Wk;destruct(YaB YE p1 s)as[j Jq];rewrite Jq in Wk.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p1 _ _ _ s o u j Q1 M H L1 No Jq)as C.
destruct o as[o|].
+injection E as<- <-;injection Wk as Kk;assert(Xk:YE(Seq p1 p2)+(j)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply concl_add;destruct o;cbn[concl]in C|-*;try exact C;destruct C.
+destruct(YaB YE p2 u)as[h Hw];rewrite Hw in Wk;injection Wk as Kk;assert(Xk:YE(Seq p1 p2)+(j+h)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply concl_add.
destruct C as(a&Ia&Ha&La);destruct(every_in _ _ _ Q a Ia)as(oo&Go&Sb).
refine(concl_sub B _ oo out r t _ Sb(concl_after B _(snd a)j h oo r t La _)).
exact(IH p2 _ _ _ u r t h Go(YI _ _ _ _ L1 M)Ha E Nt Hw).
- rewrite YaR in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:Ev;try solve[injection E as<- <-;exact I].
rewrite<-?YaR in Wk.
pose proof(rf_ok l s e w H Ev)as Hr;pose proof(gk_ok l s e w)as Gk.
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
+destruct(YaB YE p2 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply concl_add.
destruct(gk e l)as[[]|];[pose proof(Gk true H Ev eq_refl)as X;discriminate X|exact(IH p2 _ _ _ s r t j Q M Hr E Nt Jq)|].
destruct(zw _ _ _ _ _ _ p1)as[x|];[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|]eqn:Q2;[|discriminate Q];injection Q as<-.
exact(concl_sub B _ z _ r t j(fun a Ia=>List.in_or_app _ _ _(or_intror Ia)) (IH p2 _ _ _ s r t j Q2 M Hr E Nt Jq)).
+destruct(YaB YE p1 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply concl_add.
destruct(gk e l)as[[]|];[exact(IH p1 _ _ _ s r t j Q M Hr E Nt Jq)|pose proof(Gk false H Ev eq_refl)as X;discriminate X|].
destruct(zw _ _ _ _ _ _ p1)as[x|]eqn:Q1;[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|];[|discriminate Q];injection Q as<-.
exact(concl_sub B _ x _ r t j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia)) (IH p1 _ _ _ s r t j Q1 M Hr E Nt Jq)).
- destruct(stable _ _ _)eqn:Sb;[|discriminate Q].
exact(unroll_ok p e(fun l0 c0=>zw G J B fuel l0 c0 p) (fun l0 c0 out0 s0 r0 t0 k0 Q0=>IH p l0 c0 out0 s0 r0 t0 k0 Q0)Sb 5%nat l c out s r t k Q M H E Nt Wk).
- assert(Kd:exists tgt,kind=Some tgt)by(destruct kind;[eauto|discriminate Q]);destruct Kd as([dst hd] & ->).
rewrite YaR in Wk;cbn[work_layer]in Wk;unfold YgT in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(called_spec s f vs body ls rt o z j M L Bd Good Jq)as((ps&D) &Fl&Ze).
pose proof(YI _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
+assert(Wk':k=YE(panLang.Call(Some(dst,hd))f args)+j)by(destruct hd as[[? [? ?]]|];injection Wk as<-;lia);subst k;clear Wk.
destruct(negb _)eqn:Rt in E;[injection E as<- <-;exact I|].
apply negb_false_iff in Rt;apply bool_decide_spec in Rt.
destruct dst as[[[]key]|].
*destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|exact I].
rewrite D in Q.
assert(P:concl B(addc c(YE(panLang.Call(Some(Some(Local,key),hd))f args))) (posts(G f)rt key l(addc c(YE(panLang.Call(Some(Some(Local,key),hd))f args))))None(set_kvar Local key v(set_locals(locals s)z))j).
{ cbn[concl];refine(posts_ok G f rt key l _ s _ v j H Rt _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;exact(set_other(set_locals(locals s)z)key v x Dx).
- exact(set_same(set_locals(locals s)z)key v). }
apply concl_add;destruct hd as[[tag[err hh]]|].
-- destruct(zw _ _ _ _ _ _ hh)as[xs|];[|discriminate Q];injection Q as<-;exact(concl_sub B _ _ _ None _ j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia))P).
-- injection Q as<-;exact P.
*discriminate Q.
*destruct hd as[|];[discriminate Q|];injection Q as<-;injection E as<- <-;apply concl_add;eexists;split;[left;reflexivity|split;[apply(YkcY _ s);[reflexivity|exact H]|]];cbn[snd].
destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
+destruct hd as[[tag[err hh]]|];[|injection E as<- <-;exact I].
destruct dst as[[[|]key]|];[|discriminate Q|discriminate Q];rewrite D in Q.
destruct(zw _ _ _ _ _ _ hh)as[xs|]eqn:Qh;[|discriminate Q];injection Q as<-.
destruct(bool_decide(eid=tag))eqn:Tg;[|injection E as<- <-;exact I].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection E as<- <-;exact I].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in Wk;[|injection E as<- <-;exact I].
rewrite<-?YaR in Wk.
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YaB YE hh en)as[h Hw];change(source_work YE hh en)with(source_work YE hh en)in Wk;rewrite Hw in Wk;injection Wk as<-;apply concl_add.
refine(concl_sub B _ xs _ r t _(fun a Ia=>List.in_or_app _ _ _(or_intror Ia))_).
refine(concl_after B _(addo(addc c(YE(panLang.Call(Some(Some(Local,key),Some(tag,(err,hh))))f args))) (fst(G f)))j h xs r t _ _).
*destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
*refine(IH hh _ _ _ en r t h Qh Mz _ E Nt Hw).
apply(YkcX l s);[exact H|intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- destruct(every _ _)as[ps|]eqn:Ex;[|discriminate Q];injection Q as<-.
rewrite YaR in Wk;cbn[work_layer]in Wk;unfold YgT in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(called_spec s f vs body ls rt o z j M L Bd Good Jq)as(_&Fl&Ze).
pose proof(YI _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;exact I].
apply Bool.andb_true_iff in Sh as[S1 _];apply bool_decide_spec in S1.
lazymatch type of Wk with context[source_work _ p ?entry]=>set(en:=entry)in*end.
destruct(YaB YE p en)as[h Hw];rewrite Hw in Wk;injection Wk as<-;apply concl_add.
destruct(evaluate(p,en))as[o2 yy]eqn:Qe;injection E as<- <-.
assert(P:exists a,List.In a(posts(G f)sh y l(addc c(YE(DecCall y sh f args p)))) /\holds(fst a)en/\le_cost(addc c(YE(DecCall y sh f args p)))j(snd a)).
{ refine(posts_ok G f sh y l _ s en v j H S1 _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct P as(a&Ia&Ha&La);destruct(every_in _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(concl_after B _(snd a)j h oo o2 yy La(IH p _ _ _ en o2 yy h Go Mz Ha Qe Nt Hw))as C.
destruct o2 as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(b&Ib&Hb&Lb);exists(killx y(fst b),snd b);split;[apply List.in_map_iff;exists b;split;[reflexivity|exact(Sb b Ib)]|split;[|exact Lb]].
apply(YkcX(fst b)yy);[exact Hb|intros x Dx;exact(res_other _ y _ x Dx)].
- injection Q as<-;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;exact I.
- destruct(orb _ _)eqn:Ok;[|discriminate Q];injection Q as<-;rewrite YaR in Wk;cbn[work_layer]in Wk;injection Wk as<-;try rewrite N.add_0_r.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(_<=? _)in E;injection E as<- <-;[|exact I];cbn[concl];intro Z;apply orb_true_iff in Ok as[Ok|Ok];[destruct(rnz_ok l s e v H Ok Ev Z)|].
destruct c as[x|];[|discriminate Ok];cbn in Ok;apply N.leb_le in Ok;exists x;split;[reflexivity|exact Ok].
Qed.
End Sound.
End Q2y.
Module Q2N.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qfb Qpu QbQ QJB QHI Qik QJh Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz.
Import QZR Q0C.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import Qc6 QJ.
Import Qfb FrameIterationWork.
Import QiX QcM.
Import words.
Import Qbb QT QN Qaz Qa6 QuX QbZ.
Import Qc6 QdX Qga QcM QIH QdMD Qrk Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qex Qa4 QaP QAU Qos QdL QHs QBb Qgk Qzt Qem.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qic Qfa QcO QkT QN QaH Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 Qdu Qc6 QcM.
Import QJc Qfa QOH QdMD.
Import QO4 Qvr QmW Qik Qoe.
Import Base.
Import QN QT QbQ QdX Qfb Qik Qga Qoe QmW QhP Qpi QsA QrO.
Import Lia List.
Import QdX QhP QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr QdUh QZR Q0C Q2y.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition entry_facts(ps:list(varname*shape)):zenv:=List.map(fun p=>((fst p,None),Wd))ps.
Definition all_words(ps:list(varname*shape)):bool:=List.forallb(fun p=>match snd p with One=>true|_=>false end)ps.
Definition fully_new:N:=Eval vm_compute in QdYS.decode_cost.
Definition flat_spec:mlstring ->spec:=let m:=fst fixed in fun f=>(if Yd0 f(strlit "rlp_decode_fully")then Some fully_new else YaN m f,None).
Definition put_spec f z(G:mlstring ->spec):mlstring ->spec:=fun g=>if Yd0 g f then(None,Some z)else G g.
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
Eval vm_compute in(YaN(fst fixed) (strlit "rlp_decode_fully"),YaN(fst fixed) (strlit "scratch_release"),YaN(fst fixed) (strlit "mpt_fail"),YaN(fst fixed) (strlit "scratch_mark")).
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
intros n Q;unfold flat_spec in Q;cbn[fst]in Q;destruct(Ydr f(strlit "rlp_decode_fully"))as[->|_].
- injection Q as<-.
assert(Dc:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Dc in D;injection D as _<- _;exact(QdYS.decode_price F s r t k M E Nt W).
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
Proof. intros Gs S0 g;unfold put_spec;destruct(Ydr g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g(G1 g).
Proof. exact(put_ok _ _ _ flat_ok(walked_ok _ _ _ _ flat_ok step_checked)). Qed.
Lemma G2_ok:forall g,@spec_ok F g(G2 g).
Proof. exact(put_ok _ _ _ G1_ok(walked_ok _ _ _ _ G1_ok body_checked)). Qed.
Lemma G3_ok:forall g,@spec_ok F g(G3 g).
Proof. exact(put_ok _ _ _ G2_ok(walked_ok _ _ _ _ G2_ok mpt_checked)). Qed.
Theorem node_zero:@spec_ok F(strlit "_decode_witness_node") (None,Some znode).
Proof. exact(walked_ok _ _ _ _ G3_ok node_checked). Qed.
End Specs.
End Q2N.
Module QdbE.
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
Import QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QBS QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN Qaz Qa6 QuX Qbd QbZ Qab.
Import QuG QLX Qvc Qvf QtK QMo QMt.
Import Qdb2 QBO Qdb3 QdX QC2 Qga QcM QcR QDf QGs QIH QdaV Qrk Qdb4.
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
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QAU QdL QHs QBb QBE Qgk Qzt Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qic Qfa QcO QkT QN QaH Qaz.
Import QJ Qbd FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qkw Qdu QcM QfH Qmi.
Import QtK QG8 QJc Qfa QuG QfH Qvc Qvf QOH QPF QdaV Qdb5 Qdb2 Qdb9 Qdb3.
Import Qdb4 Qdb2 QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdbC.
Import QdbD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match QfH.Ybp hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YdY(grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbP:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:YbP:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=YeL lean_rate T X 200 late_names(ws_row::YeL lean_rate T X 200 tab_names[Yd2 pre_new;decode_row]).
Definition op_base T X P:=Ygn lean_rate T X P 200 late_names(ws_row::Ygn lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=Ygn lean_rate T X P 200 YL3(op_base T X P).
Definition op_high T X P:=Ygn lean_rate T X P 200 YCW(op_mid T X P).
Definition op_exit T X P:=Ygn lean_rate T X P 200 YIt(op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_mid T X P))paid_ranges.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:YdY mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_high T X P))split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.
Definition op_select R:=awalk lean_rate(op_rows extras)op_loops[]R 200[]YeC.
Definition select_flat_of:=match op_select[(dispatch_name,([top],high_flat))]with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.
Definition exit_given:=List.app extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid(op_rows extras)X in awalk lean_rate T X P(op_exit T X P)200[]Ybo.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.
Lemma exit_checked:YdY exit_quote exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbW walk awalk op_rows op_loops YeL Ygn grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya0 root start)extras.
Hypothesis Pre:Ycf lean_rate root start(Yd2 pre_new).
Hypothesis Hot:Ycq witness_rate root start(QfH.Ybp hot_layers).
Lemma decode_holds:Ycf lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QfH.Ybp hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QcM.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(Qdb2.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:Ycf lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start)100%nat _[]_ s(Yel _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma paid_hold:List.Forall(Ycf lean_rate root start) (op_paid(op_rows extras)op_loops).
Proof.
unfold op_paid;apply Ymm;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply Ymm;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall(Ya0 root start)P ->List.Forall(Yby lean_rate root start) (op_base(op_rows P)op_loops(op_paid(op_rows extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply YOv;[exact T|apply op_loops_hold|exact Q|constructor;[exact(YFF _ _ _ _ ws_holds)|]].
apply YOv;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YFF _ _ _)Q).
Qed.
Lemma mid_hold:List.Forall(Yby lean_rate root start) (op_mid(op_rows extras)op_loops(op_paid(op_rows extras)op_loops)).
Proof. unfold op_mid;apply YOv;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.
End Alive.
End QdbE.
